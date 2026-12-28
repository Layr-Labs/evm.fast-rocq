From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0004 ProofBatch0022 ProofBatch0009 ProofBatch0025 ProofBatch0038 ProofBatch0015 ProofBatch0026 ProofBatch0014 ProofBatch0013 ProofBatch0005 ProofBatch0003 ProofBatch0001 ProofBatch0012 ProofBatch0117 ProofBatch0030 ProofBatch0165 ProofBatch0039 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0035 ProofBatch0075 ProofBatch0059 ProofBatch0076 ProofBatch0049 ProofBatch0018 ProofBatch0073 ProofBatch0024 ProofBatch0042 ProofBatch0069 ProofBatch0068 ProofBatch0056 ProofBatch0053 ProofBatch0047 ProofBatch0051 ProofBatch0054 ProofBatch0067 ProofBatch0043 ProofBatch0044 ProofBatch0046 ProofBatch0055 ProofBatch0037 ProofBatch0072 ProofBatch0060 ProofBatch0065 ProofBatch0095 ProofBatch0078 ProofBatch0016 ProofBatch0087 ProofBatch0045 ProofBatch0118 ProofBatch0036 ProofBatch0029 ProofBatch0125 ProofBatch0120 ProofBatch0116 ProofBatch0111 ProofBatch0131 ProofBatch0119 ProofBatch0040 ProofBatch0061 ProofBatch0132 ProofBatch0090 ProofBatch0079 ProofBatch0112 ProofBatch0091 ProofBatch0137 ProofBatch0138 ProofBatch0141 ProofBatch0106 ProofBatch0154 ProofBatch0077 ProofBatch0027 ProofBatch0057 ProofBatch0034 ProofBatch0050 ProofBatch0007 ProofBatch0021 ProofBatch0136 ProofBatch0114 ProofBatch0126 ProofBatch0124 ProofBatch0084 ProofBatch0133 ProofBatch0062 ProofBatch0129 ProofBatch0139 ProofBatch0140 ProofBatch0128 ProofBatch0142 ProofBatch0144 ProofBatch0148 ProofBatch0146 ProofBatch0149 ProofBatch0150 ProofBatch0151 ProofBatch0081 ProofBatch0008 ProofBatch0017 ProofBatch0019 ProofBatch0155 ProofBatch0028 ProofBatch0033 ProofBatch0082 ProofBatch0159 ProofBatch0063 ProofBatch0089 ProofBatch0093 ProofBatch0097 ProofBatch0080 ProofBatch0102 ProofBatch0094 ProofBatch0103 ProofBatch0088 ProofBatch0071 ProofBatch0104 ProofBatch0041 ProofBatch0020 ProofBatch0156 ProofBatch0152 ProofBatch0064 ProofBatch0157 ProofBatch0147 ProofBatch0160 ProofBatch0096 ProofBatch0099 ProofBatch0121 ProofBatch0145 ProofBatch0127 ProofBatch0123 ProofBatch0101 ProofBatch0130 ProofBatch0100 ProofBatch0086 ProofBatch0011 ProofBatch0083 ProofBatch0010 ProofBatch0031 ProofBatch0032 ProofBatch0161 ProofBatch0162 ProofBatch0158 ProofBatch0066 ProofBatch0092 ProofBatch0105 ProofBatch0058 ProofBatch0122 ProofBatch0134 ProofBatch0163 ProofBatch0074 ProofBatch0164.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia FunctionalExtensionality Classical_Prop.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.

Module QdOj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qaj Qgr Qci QY Ql1 QaC QaM Qn8 QrF QuY Qaa QN QkT Qau QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import QYN QZ Qqc Qa8 QaI Qat QsC.
Import QXK QaB QaZ QbQ Qfn Qba QaL QdV QcM Qao Qcp.
Import panProps.
Import QUo QPn Qa0 QJ Qba.
Import QTX QcYN Qk7 QTA QZo.
Import QaWH Qcir.

Import QTY QaCY Qay Qae Qad.
Theorem funded_key_count {F}(s t:state 64 F) tx records array n be key:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->(n+1)*8<dimword 64 ->
has_word s(strlit "tx")tx ->has_word s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->
decoded_address_inputs s tx records array array n ->
(priced_rows s tx /\gas_cell s tx 0<>panSem.Word(n2w 0) /\located_widths s tx /\gas_cell s tx 216=panSem.Word(n2w n)) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
exists k,has_word t(strlit "nkeys")(n2w k) /\k<=8186.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source (q & u & [= <-] & Edge & Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n /\slots ws<=8186 /\stored_widths(memory s)records 0 ws /\
forall i,i<n ->w2n(row_field records(n2w i))+8<=w2n array).
{ destruct Source as((p & count & ws & P & Q & Len & Stored & Fund) & Tag & (p2 & c2 & ws2 & P2 & Q2 & _ & _ & _ & (h & fp & sp & (Heap & _) & _ & _ & Range) & _) & Slot).
rewrite P in P2;injection P2 as <-;rewrite Q in Q2;injection Q2 as <-.
specialize(Fund Tag);assert(Bound:slots ws<=8186)by lia.
unfold gas_cell in P;rewrite(proj1 Rows) in P;injection P as <-.
rewrite Slot in Q;injection Q as <-;unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
assert(Cast:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws & Len & Max & Widths & Region).
destruct(address_array_reserved s u array n C Hp Fit Nl Small Edge) as(A & Room & Limit & Mem & G & L).
exists(slots ws);split;[|exact Max].
assert(Max0:slots ws<=92274688)by lia.
apply(count_before_key_allocation u t tx records array (heap_next array(n2w((n+1)*8))) n be key ws);try assumption.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold decoded_address_inputs in *;rewrite Mem;destruct Rows as(H & R & All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I) as(B & k & Cell & K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End QdOj.

Module QdOk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Ql9 QN QT Qab Qaa Qak Qav QU QVL Qao Qqh QWT Q0O QMp Qb6 Q0y Qbu QH9 QaL QVM QwV QlG QLa QaO Qai Qae Qad QXR Qat Qag QcW Qap Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcKT Qk7 QTA QY Q58 QXa.
Import QcKU QZ QaCY QZo.
Import Qcir.
Lemma price_forward {F}(en p:state 64 F) tx hp:
located_widths en tx ->heap_ptr_at en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->
priced_rows en tx ->priced_rows p tx.
Proof.
intros(b & m & ws & B & M & L & K & S & (h & fp & sp & Ph & _ & Above & Region) & Low) H Words
(a & n & widths & Base & Num & Len & Rows & Fund).
rewrite Base in B;injection B as <-;rewrite Num in M;injection M as <-.
unfold heap_ptr_at in H;rewrite (proj1 Ph) in H;injection H as <-.
assert(Header:forall i,i<=216 ->gas_cell p tx i=gas_cell en tx i).
{ intros i Bound;unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[|exact Fund]]]].
apply(transport_widths (memory en));[exact Rows|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End QdOk.

Module QdOl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.
Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qcl.
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QbG.
Import Q5h Qzr.
Import Q2O QpH.

Import QalD Qann Q7y QagM.
Import Qan7 Qagf Qau.
Import Qano Qanp QamN Qah2 Qal5.
Import QfO QRL QJv QKu.
Import QbV.
Import QYG QamZ QaaC Qn0 Qka QKv QGW.
Import QiX Q8P Q9b.
Import Qdx.
Import QaaS.
Import Q5z QfZ Qbr QaV Qkz QTJ.
Import Q8O Qaiz Q26 QLS Qah QfE Qbb QH9 Q7c QGp.
Import QaeY Qahi QdJ QjX Qlf Qcb Q8u.
Import QMp.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaO Qao QcR Qb3 QpU QlE QcB QbX QtE QEN Qms QY Qad Qae QdX Qax.
Import QkJ Qac QIj QRd QG3.
Import Ql9 QhZ QM5 QbN Qas QdK QaL QeC Qa5 Qjr Qbx Qat Q0K Qcy Qbi QaA QaY QbB.
Import Parameters.
Import QH5 QdK QbN Qas QG QN QT QJ Qaf QQ Qab Qaa QaY QbQ Qad.

Import Qahl QGp.
Import Qao Ql9 QbX QcB QaA Qau QcA Qai.
Import Q7y QaeL Qaf6 Qdx.
Import Qamy QamO.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Import QcKU Qcir QaQX.
Theorem paid_environment_floor input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->
evaluate(QcB.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_receipt_gap e bs pl rows n bo arr /\block_receipt_rows e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory en a) /\
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
(located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts) /\2701132496<=w2n decoded /\ priced_rows en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path (proj1 environment_path_slots))as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia) Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached QG.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Q8O.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia) Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=receipt_region_size bo arr) ->
sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:active_receipt_gap e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout) hh Ph b0 len (Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout) hh old fresh Ph Bl Tr Gr item I b0 len x l (Range _ _ Own) Sg). }
split;[exact(environment_receipt_gap_intro e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(active_gap_block_rows e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo (receipt_region_size bo arr) a (Range _ _ (conj eq_refl eq_refl))
ltac:(unfold contained_word,receipt_region_size;lia) Lo After).
apply PriceWords;lia. }
unfold heap_ptr_at in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:has_word e(strlit "tx")decoded).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path (proj2 environment_path_slots)).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded (w2n hp-w2n decoded) a (or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold contained_word;lia) ltac:(lia) ltac:(lia))(PriceWords a ltac:(lia) ltac:(right;lia) Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold gas_cell;rewrite Keep;[exact Rc| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(environment_allocation_arenas start e lower M B U P (reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Path)) Time)
as(next & ef & esp & Ep & Eo).
unfold heap_ptr_at in H;rewrite(proj1 Ep)in H;injection H as <-.
split;[|split;[change(2701132496<=w2n bs)in Sponge;lia|]].
2:{ assert(TpName:has_word p(strlit "tx")decoded).
{ unfold has_word in Et|-*;rewrite (spine_slot_sound _ _ _ _ _ (strlit "tx") Tail eq_refl) in Et;exact Et. }
destruct(process_decoder_boundary_range start en lower decoded M At Te Input Named)as(_ & Pre & _).
refine(price_before p en decoded hp Pre (proj1 Ap) _ (price_funded start m p decoded M Rm Head TpName)).
intros a Lo Hi;apply PriceWords;[lia|right;lia|exact Hi]. }
exact(relocated_decoder_keys en e decoded hp next ef esp _ (process_access_row_keys start en lower decoded M At Te Input Named)
(proj1 Ap) Ep Eo ltac:(lia) Keep).
Qed.
End QdOl.

Module QdOm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu QcI QbiJ QH9 QaL QlG Qbs3 QeX QqZ Qah QfZ Qaa QZ Qbgw Qzr QTY QaB Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qba QY QJD Qaj Qa0 Qbq Qci Qdb QbQ QDx QaCY QczT.
Import QaQQ.

Lemma flag_run {F}(s z:state 64 F) val tx:
has_word s(strlit "tx")tx ->
evaluate(function_body guestFn_tx_has_access_list,s)=(Some(panSem.Return val),z) ->
gas_cell z tx 0=panSem.Word(n2w 0) ->val=ValWord(n2w 0).
Proof.
intros Name E;unfold guestFn_tx_has_access_list,function_body in E.
rewrite evaluate_eqn in E;cbn [body evaluate_body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;remember (panLang.Load One (Op Add [Var Local(strlit "tx");panLang.Const(n2w 0)]):exp 64) as arg in E;cbn [eval ValWord] in E.
destruct(eval s arg) as [[[w]| |]|]eqn:R;try discriminate E.
subst arg;destruct(local_field_pointer s (strlit "tx") 0 w R)as(t & T & Cell).
unfold has_word in Name,T;rewrite Name in T;injection T as <-.
unfold ValWord in E;match type of E with context[negb ?x]=>destruct(negb x)eqn:D end;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;unfold fix_clock in E;cbn beta iota in E.
- injection E as <- <-;intro G;change(gas_cell s tx 0=panSem.Word(n2w 0))in G;rewrite Cell in G;injection G as ->;vm_compute in D;discriminate D.
- rewrite evaluate_eqn in E;cbn [evaluate_body eval]in E;injection E as <- <-;intros;reflexivity.
Qed.

Theorem reached_access_tag {F}(start s:state 64 F):
code start=guest_table ->reached QG.entry_call start address_array_allocation s ->
has_word s(strlit "nal")(n2w 0) \/ exists tx n,has_word s(strlit "tx")tx /\has_word s(strlit "nal")n /\gas_cell s tx 216=panSem.Word n /\ gas_cell s tx 0<>panSem.Word(n2w 0).
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ access_count_route C At)as(en & Seen & b & a & [= <-] & D & f & u & [= <-] & Call & q & last & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ C _ _ Seen)as Ce.
pose proof(zero_decl_edge _ _ _ _ D)as ->.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ (proj2 access_count_route) (Ce:code(set_var (strlit "nal") (ValWord(n2w 0)) en)=guest_table) Call)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Eval & ->).
assert(Ne:access_count_test<>address_array_allocation)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(second_statement_edge access_count_test address_array_allocation _ _ Ne Edge)as Run.
unfold access_count_test in Run;destruct(if_or_skip _ _ _ _ Run)as[(w & Test & Non & SetRun)| ->].
- destruct(assignment_state _ _ _ _ SetRun)as(v & Read & ->);destruct(scalar_load_word _ _ _ Read)as(n & ->).
destruct(local_field_pointer _ _ _ _ Read)as(tx & Tx & Cell).
right;exists tx,n;split;[unfold has_word in Tx|-*;cbn [set_var set_locals locals] in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply bind_same|split;[exact Cell|]]].
intro G;change(gas_cell z tx 0=panSem.Word(n2w 0))in G.
unfold has_word in Tx;cbn [set_var set_locals locals] in Tx;repeat rewrite FLOOKUP_UPDATE in Tx;change(FLOOKUP(locals en)(strlit "tx")=Some(ValWord tx))in Tx.
change(OPT_MMAP(eval(set_var(strlit "nal")(ValWord(n2w 0))en))[Var Local(strlit "tx")]=Some vs)in Args.
assert(Arg:eval(set_var(strlit "nal")(ValWord(n2w 0))en)(Var Local(strlit "tx"))=Some(ValWord tx))by exact Tx.
cbn [OPT_MMAP] in Args;rewrite Arg in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "tx_has_access_list")=Some([(strlit "tx",One)],(function_body guestFn_tx_has_access_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite (Ce:code(set_var (strlit "nal") (ValWord(n2w 0)) en)=guest_table),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(V:val=ValWord(n2w 0)).
{ eapply flag_run;[|exact Eval|exact G]. unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
subst val.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as Eq;apply Non;exact(eq_sym Eq).
- left;unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdOm.

Module QdOn.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaA QasY QasB Qasg Qarl Qc4 QQV Qb0 Q9a Qb3 QT Qah QU QabC QbX QcR Qav QGq QFy QnM Qru Qap QFj Qak QaO QsV QdN Qbb Qcb Qash QQ QXv QHt Qn0 Qab Qai Qaf QJ Qni Qac Qoo QTJ Qaa QN QG Qaz Qbv Qaca Q7z QMU Qao Qkm.
Import Q37 QPE Q5i QKq Qagp.
Import QZL QDv Qai2 Qdx Qm7 Qajh QY QhZ QIb Qa5.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import QvC QPv QalR QamB Qew.
Import QTo Qdx.
Import Qzp.
Import Q1z QaML QaMK QamO Q8d QSz Q8N.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import Qc8S QaW4.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QaO QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM QMp Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq Qdx QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QaV QbH Qni Quh Qkm QS6 QH9 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qcir QdOk QdOl QdOm QaL3 QaQX.
Definition funded_count {F}(u:state 64 F) := exists m,
has_word u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64 /\
(0<m ->exists tx,has_word u(strlit "tx")tx /\priced_rows u tx /\gas_cell u tx 0<>panSem.Word(n2w 0) /\gas_cell u tx 216=panSem.Word(n2w m)).
Theorem funded_count_at input ctxt s0 k cut u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
later_system_returns start(cut+1) ->later_transaction_returns start(cut+1) ->timed_package_residuals64 start(cut+1) ->
reached QG.entry_call start address_array_allocation u ->cut+1<=clock u ->heap_ptr_at u array ->funded_count u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(array_site_origin start u M Ru)as(en & mid & e & Ren & Fresh & Way & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(transaction_entry_state input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))
as(b & bo & arr & pl & rows & n & bs & ws & Rb & Pl & _ & _ & Places & Sponge & Cat & St).
pose proof Places as(b2 & _ & _ & _ & _ & Sw & Low & _ & _ & _).
assert(Tb:cut+1<=clock b).
{ destruct(reached_transaction_history_path start en M Ren)as(init0 & _ & _ & _ & _ & _ & Seen & ToEn & _).
destruct(systems_before_loop start init0 M Seen)as(b3 & At & ToLoop).
pose proof(unique_beacon_call_state start b b3(proj1 M)Rb At)as <-.
pose proof(path_clock_bound _ _ _ _ ToEn).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist & Gap & Span).
pose proof St as(((Cat2 & _) & _) & _).
destruct(guarded_transaction_loop input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)
ltac:(pose proof(proj2 Cat2)as((idx & hx & k0 & lg & ow & tb & _ & _ & _ & _ & _ & _ & _ & _ & (N & _) & _) & _);exact N) Hist Gap)
as(Init & Body & Mb & Seed & Sp & BsBo & BoArr & KeyEnd & (KW & RetAt) & Bs88 & BeforeKey & KeyBound & Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(proj1(Span iter T R))).
destruct(paid_environment_floor input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init
(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia)) Input Ren Fresh Way ltac:(lia) Mb Seed Low Sp BsBo BoArr KeyEnd)
as(_ & _ & _ & _ & tx & ts & Name & Ne & H & _ & Keep & (Keys & Band) & Floor & Price).
assert(Re:reached QG.entry_call start environment_allocation e).
{ eapply reached_trans;[exact Ren|rewrite tx_body_split;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(allocation_listed_rows start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia) Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)
as(Nu & Ku & m & Nal & Size & Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx;split;[exact Nu|split].
- destruct(process_decoder_boundary_range start en (cut+1) tx M Ren ltac:(lia) Input Name)as(_ & Pre & _).
pose proof(price_forward en e tx ts Pre H Keep Price)as Pe.
pose proof(proj1 Keys)as(q & count & widths & _ & _ & _ & _ & _ & (old & f & stack & Ptr & OrdE & Fit & _) & _).
exact(price_forward e u tx old (proj1 Keys)(proj1 Ptr)
(fun a _ End=>environment_to_array_cell start e u a old M Re Tail (proj1 Ptr) End (proj1(proj2 OrdE))) Pe).
- split;[|exact Field].
destruct(reached_access_tag start u (proj1 M) Ru)as[Zero|(t & w & Tx & _ & _ & Tag)].
+ unfold has_word in Zero,Nal;rewrite Nal in Zero;injection Zero as Eq;rewrite N.mod_small in Eq by lia;change(m=0)in Eq;lia.
+ unfold has_word in Tx,Nu;rewrite Nu in Tx;injection Tx as <-;exact Tag.
Qed.
End QdOn.

Module Qb8S.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QXj QaM Qbc Qa1b QboV Qa1c QYt QaV QbY QOY.
Import QaUk.
Open Scope N_scope.
 
Import QZH QcKQ.
Import QcKR QcKS.
Import QdOj QdOn Qcir.
Definition decoded_at_allocations (start:state 64 HostMemory.HostMemory):=forall u array,
reached QG.entry_call start address_array_allocation u ->0+1+1<=clock u ->heap_ptr_at u array ->funded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations (set_clock (k+2) s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
set(start:=set_clock (k+2) s0) in *.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U0 & P0).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U P)as((_ & Facts) & _).
destruct(Facts (N.le_0_l _))as((Seeds & (_ & _ & Rest & _) & _) & _).
destruct(Runs 0 (N.le_0_l _) U P)as(Txs & _).
pose proof(system_returns_hold input ctxt s0 (k+2) (0+1) D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(funded_count_at input ctxt s0 (k+2) (0+1) u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.

Definition slot_room:N:=8186.
Definition address_limit:N:=13097.
Definition row_counts (start:state 64 HostMemory.HostMemory):=
(forall m goal x,seq_anchored m goal array_mark address_array_allocation ->spine_slot m (strlit "nal") address_output_builder=true ->
m address_array_allocation=false ->
reached QG.entry_call start goal x ->exists n,has_word x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,seq_anchored m goal (binding_name "al_keys") after_listed_rows ->spine_slot m (strlit "nkeys") after_listed_rows=true ->goal<>after_listed_rows ->
reached QG.entry_call start goal x ->exists n,has_word x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts (set_clock k s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts (covered_both _ _ covered_rows covered_decoded)))).
intros input ctxt s0 k (D & Facts & Rows0 & Decoded).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(declaration_base _ _ _ D)as B.
set(start:=set_clock k s0) in *.
assert(Rows:forall u array,reached QG.entry_call start address_array_allocation u ->heap_ptr_at u array ->allocation_inputs u array).
{ intros u array Ru Hp;apply(more_states 2 start u array);refine(Rows0 (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) _ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(seq_anchor_path start x m goal _ _ Route M R)as(u & Ru & Path).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & Bottom & Fit).
assert(Ct:funded_count u)by exact(Decoded (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) ltac:(change(0+1+1<=clock u+2);lia) H).
destruct Ct as(n & Nal & Small & Data).
pose proof(path_code _ _ (proj1 M) _ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold address_array_allocation in P0.
inversion P0;subst;[exfalso;unfold address_array_allocation in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ address_output_builder _|-_=>
assert(Edge:child_run address_array_allocation u address_output_builder (set_var (strlit "al_addrs") v (set_locals (locals u) mid)))
by(unfold address_array_allocation;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(address_array_reserved u _ array n Cu H Fit Nal Small Edge)as(_ & Room & Lim & _ & _ & Lu).
exists n;split.
+ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+ change(w2n heap_limit)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx & _ & (p & c & ws & _ & Q & _ & _ & Fund) & Tag & Field).
rewrite Field in Q;injection Q as <-;specialize(Fund Tag);rewrite w2n_n2w,N.mod_small in Fund by lia;lia.
- intros m goal x Route Slot Off R;destruct(seq_anchor_path start x m goal _ _ Route M R)as(t & At & Path).
destruct(recover_route _ _ _ _ _ _ address_array_route (proj1 M) At)as(u & Ru & Way).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & _ & Fit).
pose proof(path_code _ _ (proj1 M) _ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n & be & key & Nal & Small & Be & Key & Hi & _ & Data).
assert(Count:exists c,has_word t(strlit "nkeys")(n2w c) /\c<=slot_room).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(empty_reservation_count u t array Cu H Fit Nal Way)|unfold slot_room;lia].
- destruct(Data ltac:(lia))as(tx & records & Tx & In & Slot216 & Wide).
assert(Ct:funded_count u)by exact(Decoded (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) ltac:(change(0+1+1<=clock u+2);lia) H).
destruct Ct as(n' & Nal' & Fit' & Rows').
unfold has_word in Nal';rewrite Nal in Nal';injection Nal' as Eq;rewrite !N.mod_small in Eq by lia;subst n'.
destruct(Rows' ltac:(lia))as(t0 & Tx' & Price & Tag & _).
unfold has_word in Tx';rewrite Tx in Tx';injection Tx' as <-.
exact(funded_key_count u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In (conj Price(conj Tag(conj Wide Slot216))) Way). }
destruct Count as(c & Kc & Lc);exists c;split.
+ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path Slot);exact Kc.
+ exact Lc.
Qed.
 
Section Loops.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of warm_mark warm_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q warm_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of copy_mark copy_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q copy_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u slots_loop s ->q<>slots_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of slots_mark slots_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q slots_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start (entry_of warm_mark warm_loop) x ->exists n,has_word x (strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct warm_anchor as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start (entry_of copy_mark copy_loop) x ->exists n,has_word x (strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct copy_anchor as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start (entry_of slots_mark slots_loop) x ->exists n,has_word x (strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct slots_anchor as(A & B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:reached_budget QG.entry_call start warm_body row ->
reached_budget QG.entry_call start warm_loop (scan_cost (below (strlit "i") nal_next) warm_body row (address_limit+1)).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_warm)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold nal_next in *;cbn [eval OPT_MMAP] in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(local_after (strlit "nal") warm_body st u r w (proj1 loop_shapes) Way X Run)as K;cbn [eval] in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n & H & Le).
exists(n2w (n+1));split;[unfold nal_next;cbn [eval OPT_MMAP];pose proof(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)as K;cbn [eval] in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem copy_loop_work row:reached_budget QG.entry_call start key_outer_body row ->
reached_budget QG.entry_call start copy_loop (scan_cost (below (strlit "i") nal_exp) key_outer_body row address_limit).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_copy)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nal") key_outer_body st u r pos (proj1(proj2 loop_shapes)) Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem slots_loop_work row:reached_budget QG.entry_call start slots_body row ->
reached_budget QG.entry_call start slots_loop (scan_cost (below (strlit "i") nkeys_exp) slots_body row slot_room).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_slots)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nkeys") slots_body st u r pos (proj1(proj2(proj2 loop_shapes))) Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nkeys") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
End Loops.
End Qb8S.

Module Qc8U.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QacI QaUi Q4E QaM1.
Import QbjJ Qao Q19 QaKV QKe.
 
Definition log_loop:prog 64:=While (Cmp Less (Var Local (strlit "i")) (Var Local (strlit "nl")))
(DecCall (strlit "slot") One (strlit "lst_push") [panLang.Load One (Op asm.Add [Var Global (strlit "bo");panLang.Const (n2w 40)]);panLang.Const (n2w 8)]
(Seq (panLang.Store (Var Local (strlit "slot")) (panLang.Load One (Op asm.Add [Var Local (strlit "lp");Panop Mul [Var Local (strlit "i");panLang.Const (n2w 8)]])))
(panLang.Assign Local (strlit "i") (Op asm.Add [Var Local (strlit "i");panLang.Const (n2w 1)])))).
Definition push_price:N:=622099160000.
Definition log_loop_price:N:=2421*10^18.
Definition push_specs:specs:=[(strlit "lst_push",cost_only push_price)].
Lemma lp_decl:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma short_memcpy F:@spec_ok F (strlit "memcpy") (cost_only 622099159000).
Proof.
intros ps body sh D s w vs kx kr M W L S [Hx Hr].
refine(QacI.memcpy_spec F _ _ _ D _ _ _ kx kr M W L S _).
assert(A:match vs with [_;_;panSem.Val(Word n)]=>copy_steps(w2n n)|_=>0 end<=622099159000).
{ destruct vs as[|a[|b[|[[n]|?|? ?][|? ?]]]];unfold copy_steps,domain_size;lia. }
split;[intros;apply Hx;lia|intros;apply Hr;[lia|exact I]].
Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
eapply(body_ok F [(strlit "alloc",_);(strlit "memcpy",_)] 20 _ _ _ (function_body guestFn_lst_push));[tables;[exact(alloc_spec F)|exact(short_memcpy F)]|exact lp_decl|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[l]|?|? ?] [|[[sz]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
all:unfold guestFn_lst_push;walk;try solve[apply Hx;unfold push_price,after in *;lia|apply Hr;[unfold push_price,after in *;lia|exact I]].
Qed.
Ltac nums:=repeat match goal with H:context[w2n (n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in (w2n (n2w c:word 64)) in change (w2n (n2w c:word 64)) with v in H end;
unfold after,copy_steps,domain_size in *;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in (N.min a b) in change (N.min a b) with v in H end;lia.
Theorem log_loop_work F:@fine_budget F statement_steps log_loop log_loop_price.
Proof.
refine(goes_budget F push_specs 30 _ [strlit "i";strlit "nl";strlit "lp"] _ (push_specs_ok F) _).
intros vs w L;destruct vs as [|i [|nl [|lp [|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change (2421*10^18) with 2421000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as [[i]|?|? ?],nl as [[nl]|?|? ?],lp as [[lp]|?|? ?].
1:{ apply(open_loop (fun l _ a=>exists m,l=[(strlit "i",ValWord (i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain (lp+i*n2w 8)%w 8 m /\a<=2000+622099161000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a (m & -> & Ch & Co);pose proof(chain_top _ 8 m eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[cbv beta;unfold after in *;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in *;lia].
exists(m+1);split;[rewrite <-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in *;lia]].
match goal with S:ordinaryDomain (lp+(i+n2w m)*n2w 8)%w |- _=>pose proof(cell_place _ S) as P end.
replace(lp+(i+n2w m)*n2w 8)%w with (lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite <-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(chain_next _ 8 m eq_refl Ch P);change(2^63) with 9223372036854775808;lia. }
all:try(match goal with |- goes _ _ (While _ _) ?E ?W ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>l=E /\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]] end).
Qed.
End Qc8U.

Module QcKV.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfq QIv QHN Qof QaG Qad Qae QQ QZ QaI QaC QY QT QN Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition cost_vector {F}(s:state 64 F)l(P:footprint) n cap:=exists hp data,
heap_ptr_at s hp /\vector_words s l data n cap /\0<cap /\n<=cap /\w2n l+24<=w2n data /\
w2n data+8*cap<=w2n hp<=w2n heap_limit /\forall a,P a ->
w2n a+8<=w2n hp /\(w2n a+8<=w2n l \/ w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).

Theorem pushed_cost_vector {F}(s z t:state 64 F)l P n cap key e rv value:
mapped s ->cost_vector s l P n cap ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
cost_vector t l P (n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M (hp & data & Heap & Words & Pos & Size & Header & (End & Limit) & Sep) Run.
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
assert(Protected:returning_log_slot s l P).
{ apply(log_slot_from_layout s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 rv M Heap Limit ltac:(lia) Size ltac:(lia) eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(pushed_log_header s z l data hp n cap rv M Heap Limit Fit Size (conj B(conj Len K)) Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
injection Value as <-.
intros writer Val Write.
destruct(stored_word writer t (Var Local key)e _ value (bind_same _ _ _) Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n(if n<?cap then hp else heap_next hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' & Size' & Head' & End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt(if n<?cap then hp else heap_next hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists (if n<?cap then hp else heap_next hp(n2w(8*cap*2))),base;split.
+ unfold heap_ptr_at;rewrite(proj2(store_keeps_bindings _ _ _ _ Write));exact Frontier.
+ split.
* destruct New as(B' & N' & K');unfold vector_words,gas_cell in *.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,frame_slot_offset in Clash by(pose proof(w2n_lt base);lia);lia.
* split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & HD & DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End QcKV.

Module Qc8V.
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
Import QaN QaF QgH.
Local Opaque source_work.
Theorem spare_cost {F}(s t:state 64 F) l data n cap esz rv:
has_word s(strlit "l")l ->has_word s(strlit "esz")esz ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word n ->gas_cell s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
forall k,source_work statement_steps (function_body guestFn_lst_push) s=Some k ->k<=1000.
Proof.
intros List Size Data N Cap Room Run k W.
rewrite source_work_unfold in W.

destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")cap /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
unfold function_body,guestFn_lst_push in W;cbn [work_layer panLang.body] in W;rewrite Read in W.
unfold one in ReadCap;unfold set_var in ReadCap;rewrite ReadCap in W.
lazymatch type of W with context[evaluate(If ?g ?a ?b,?u)]=>change u with entry in W end.
rewrite evaluate_eqn in W;cbn [evaluate_body eval]in W;rewrite Ne,Ce in W;cbn [ValWord word_cmp]in W;rewrite Low in W.
rewrite (evaluate_eqn panLang.Skip) in W;cbn [evaluate_body] in W.
rewrite Ne in W;cbn [ValWord] in W;rewrite Low in W;cbn [negb ValWord] in W.
repeat rewrite (proj2(bool_decide_spec _ )eq_refl)in W.
cbn [negb]in W.
lazymatch type of W with context[evaluate(?p,?u)]=>destruct(evaluate(p,u))as[[rr|]tt]end;injection W as <-;vm_compute;discriminate.
Qed.
End Qc8V.

Module QdOo.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import QRo QOS QJG Qo4 QHN Qfq QJO Qof QNL.

Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ Qci QbQ.
Import QJk QFb.
Import QcKV.
Import Qc8V QaN QaF QgH.
Local Opaque source_work.
Lemma spare_row_work {F}(s t:state 64 F)bo l (P:footprint) n cap k:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 40 l ->cost_vector s l P n cap ->evaluate(raw_log_row,s)=(None,t) ->
source_work statement_steps raw_log_row s=Some k -> n<cap ->k<=1200.
Proof.
intros M Bo (Dom & Ptr) Live Run W Small.
pose proof(normal_bind_clock _ _ _ _ _ _ _ Run)as Tick.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite source_work_unfold in W;unfold raw_log_row in W;cbn [work_layer]in W;unfold call_work in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),Call in W.
rewrite Eq in Call,W.
destruct Live as(hp & data & H & (B & Len & K) & Pos & Size & Head & (End & Lim) & _).
assert(Fit:cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
destruct(source_work_total statement_steps (function_body guestFn_lst_push)(log_push_entry s l))as(j & J).
pose proof(spare_cost (log_push_entry s l) z l data (n2w n)(n2w cap)(n2w 8) rv eq_refl eq_refl B Len K
ltac:(rewrite !w2n_n2w;repeat rewrite N.mod_small by lia;lia) Call j J)as Cost.
rewrite J in W.
assert(same:forall a m,Some(a:N)=Some m ->a=m)by congruence.
destruct(andb _ _)eqn:G;[|unfold prefix_grade,sum_grades,Qg3.both_cost in W;cbn [option_map]in W;apply same in W;rewrite <-W;match goal with |- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end].
lazymatch type of W with context[source_work _ ?p ?st]=>destruct(source_work_total statement_steps p st)as[h A];rewrite A in W;rewrite source_work_unfold in A;cbn [work_layer] in A;
lazymatch type of A with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]last]eqn:Ex end;unfold prefix_grade,sum_grades,Qg3.both_cost in A;cbn [option_map]in A;apply same in A;rewrite <-A in W;unfold prefix_grade,sum_grades,Qg3.both_cost in W;cbn [option_map]in W;apply same in W;rewrite <-W;match goal with |- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end end.
Qed.
End QdOo.

Module QdOp.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import QRo QOS QJG Qo4 QHN Qfq QJO Qof QNL.

Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ Qci QbQ.
Import QJk QFb.
Import QcKV.
Theorem raw_log_row_count {F}(s t:state 64 F)bo l (P:footprint) n cap:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 40 l ->cost_vector s l P n cap ->evaluate(raw_log_row,s)=(None,t) ->
cost_vector t l P (n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo (Dom & Ptr) Live Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(pushed_cost_vector s z mid l P n cap (list_slot_name false)(push_store_payload false) rv w M Live Call Val Store)as After.
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
End QdOp.

Module QdOq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QacI QaUi Q4E QaM1.
Import QbjJ Qao Q19 QaKV QKe.
Import Qc8U QJk.
Import QdD.
Definition max_push:N:=Eval vm_compute in match normal_quote sharp_lookup raw_log_row with Some k=>k|None=>0 end.
Print max_push.
Lemma log_row_rough F:@fine_budget F statement_steps raw_log_row max_push.
Proof. exact(normal_quote_sound _ (sharp_sound F) raw_log_row max_push ltac:(vm_compute;reflexivity)). Qed.
End QdOq.

Module QcKW.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import QRo QOS QJG Qo4 QHN Qfq QJO Qof QNL.

Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ Qci QbQ.
Import QJk QFb.
Import QcKV.
Import Qc8V QaN QaF QgH.
Local Opaque source_work.
Import QdOo QdOp QdOq Qbu3 Qhi.
Definition vector_credit n cap:=1300*(400000000-n)+3825909825802*(64-N.log2 cap).
Definition append_limit:N:=250000000000000.
Lemma vector_cap {F}(s:state 64 F)l P n c:cost_vector s l P n c ->
0<c /\n<=c /\c<400000000 /\N.log2 c<64.
Proof.
intros(h & data & _ & _ & Pos & Size & _ & End & _).
change(w2n heap_limit)with 2952790016 in End.
repeat split;try lia;apply N.log2_lt_pow2;[lia|change(2^64)with 18446744073709551616;lia].
Qed.
Theorem priced_raw_loop {F}(s t:state 64 F)bo l (P:footprint)r k:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->evaluate(raw_log_loop,s)=(r,t) ->
r<>Some TimeOut -> source_work statement_steps raw_log_loop s=Some k -> k<=append_limit.
Proof.
intros M Bo Cell Slot (hp & data & n & c & V) Run NT W.
set(I:=fun (u:state 64 F)(v:N)=>exists i d,mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
leaf_table_slot u bo 40 l /\cost_vector u l P i d /\v=vector_credit i d).
assert(Init:I s (vector_credit n c)).
{ exists n,c;refine(conj M(conj Bo(conj Slot _)));split;[exists hp,data;exact V|reflexivity]. }
unfold raw_log_loop in Run,W.
enough(B:k<=4+max_push+vector_credit n c)by(unfold append_limit,max_push,vector_credit in *;lia).
refine(spent_loop_work statement_steps _ raw_log_row I max_push _ (vector_credit n c) s r t Init Run NT k W).
intros x m v out z (i & d & Mx & Bx & S & Live & ->) G NZ Tick E Good j J.
pose proof(log_row_rough F (dec_clock x) _ _ _ Mx E Good J)as Cost.
destruct out as[res|];[destruct res;try lia;exfalso;exact(no_continue_checked raw_log_row eq_refl _ _ E)|].
destruct(raw_log_row_count (dec_clock x) z bo l P i d Mx Bx S Live E)as(New & Kept).
exists(vector_credit (i+1) (if i<?d then d else 2*d)).
assert(Next:I z(vector_credit (i+1) (if i<?d then d else 2*d))).
{ exists(i+1),(if i<?d then d else 2*d).
split;[exact(mapped_preserved _ _ _ _ E Mx)|split].
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock x) (proj1 Mx) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ E);exact Bx.
- split;[split|split].
+ rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
+ unfold gas_cell;rewrite Kept by exact Cell;exact(proj2 S).
+ exact New.
+ reflexivity. }
change(statement_steps (While (panLang.Cmp asm.Less (Var Local (strlit "i")) (Var Local (strlit "nl"))) raw_log_row))with 4.
destruct(vector_cap _ _ _ _ _ Live)as(Pos & Le & Top & Bits).
split;[|split;[exact Next|]].
all:unfold vector_credit,max_push in *;
destruct(i<?d)eqn:Cmp;[apply N.ltb_lt in Cmp;pose proof(spare_row_work (dec_clock x) z bo l P i d j Mx Bx S Live E J Cmp);lia|rewrite N.log2_double by lia;lia].
Qed.
End QcKW.

Module QdOr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QXj QaM Qbc Qa1b QboV Qa1c QYt QaV QbY QOY.
Import QaUk.
Open Scope N_scope.
Import Qb8S QXK QUo QaYu.
Definition listed_mark (p:prog 64):bool:=match p with While (Cmp asm.Less _ (Var Local n)) (Dec x _ _ _)=>bool_decide(x=strlit "acc") && bool_decide(n=strlit "nal")|_=>false end.
Definition listed_seq:=Seq listed_address_loop after_listed_rows.
Definition listed_init:=Dec(strlit "i") One(panLang.Const(n2w 0))listed_seq.
Lemma listed_origin:
(forallb(declaration_origin listed_mark no_origin)(functions guestAst)=true /\guest_sites(immediate_mark listed_mark)QG.entry_call=[listed_seq;listed_address_loop]) /\
sole_parent (heads listed_mark) listed_init /\listed_mark listed_address_loop=true /\guest_sites listed_mark QG.entry_call=[listed_address_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma listed_anchor:seq_anchored (heads listed_mark) listed_seq array_mark address_array_allocation /\
spine_slot (heads listed_mark) (strlit "nal") address_output_builder=true /\heads listed_mark address_array_allocation=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma listed_entry q u s:reached QG.entry_call start q u ->child_run q u listed_address_loop s ->q<>listed_address_loop ->
has_word s (strlit "i") (n2w 0) /\exists n,has_word s (strlit "nal")(n2w n) /\n<=address_limit.
Proof.
intros Ru Edge No.
destruct listed_origin as((D & Only) & Par & Hit & _).
pose proof(incoming_edge listed_mark u s q _ D (path_code _ _ (proj1 M) _ _ Ru) Edge Hit)as Mk.
pose proof(reached_selected _ _ _ _ _ (proj1 M) Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold listed_seq in Edge;inversion Edge;subst;reflexivity).
destruct listed_anchor as(A & B & C);split;[|exact(proj1 Counts _ _ u A B C Ru)].
destruct(recover_sole_parent _ _ _ _ _ Par (proj1 M) Ru Hit)as(x & Rx & Step).
unfold listed_init in Step;inversion Step;subst.
match goal with H:eval _ _=_ |- _=>injection H as <- end;apply bind_same.
Qed.
Theorem listed_work row:reached_budget QG.entry_call start address_row_body row ->
reached_budget QG.entry_call start listed_address_loop (scan_cost (below (strlit "i") nal_exp) address_row_body row address_limit).
Proof.
change listed_address_loop with (While (below (strlit "i") nal_exp) address_row_body).
apply counted_sites;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nal") address_row_body st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(listed_entry q u s R E No)as(Z & n & H & Le);split;[exact Z|].
exists(n2w n);split;[exact H|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|exact Le].
Qed.
End Loops.
End QdOr.

Module QdOs.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import QNL Qaj Qci QaZ QbQ Qg8 QhD Qkv.
Import QKH QcE QaF Qgw QdD.
Definition dst := log_index_address(strlit "stable_lp").
Lemma destination {F} (s t:state 64 F):
evaluate(stable_element_store,s)=(None,t) ->
exists data i,has_word s(strlit "stable_lp")data /\ has_word s(strlit "i")(n2w i).
Proof.
unfold stable_element_store;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(log_index_address(strlit "stable_lp")))as[[[a]| |]|]eqn:A;try discriminate.
intro E;clear E;unfold log_index_address in A;cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "stable_lp"))as[[[d]| |]|]eqn:D;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);rewrite n2w_w2n;split;assumption.
Qed.
Import Qhi QaV QG.
Definition remaining {F}(s:state 64 F):N:=
match eval s dst with Some (Val (panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):
mapped s ->evaluate(stable_copy_body,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(seq_done _ _ _ _ Run)as(u & Put & Step).
destruct(destination _ _ Put)as(data & i & D & I).
destruct(stored_value _ _ _ _ Put)as(v & V);destruct(scalar_load_word _ _ _ V)as[w ->].
destruct(stored_word _ _ _ _ _ _ (log_index_value s _ data i D I) V Put)as(Domain & _).
rewrite(proj2 M)in Domain;apply ordinary_cell in Domain as(_ & Limit).
destruct(assignment_state _ _ _ _ Step)as(v & A & ->).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Iu:has_word u(strlit "i")(n2w i))by(unfold has_word;rewrite Loc;exact I).
rewrite(increment_eval _ _ _ _ Iu)in A;injection A as <-.
unfold remaining,dst;rewrite(log_index_value s _ data i D I).
erewrite(log_index_value _ _ data (i+1)).
- replace ((i+1)*8) with (i*8+8) by lia.
rewrite <-word_add_n2w,WORD_ADD_ASSOC.
change heapEnd with 33806089704 in Limit.
cbn [ValWord]. rewrite frame_slot_offset by (change(dimword 64)with 18446744073709551616;lia). lia.
- apply bind_other;[discriminate|unfold has_word;rewrite Loc;exact D].
- rewrite <-word_add_n2w;apply bind_same.
Qed.
Definition row_fee:=Eval vm_compute in match normal_quote (fun _=>None) stable_copy_body with Some n=>n|None=>0 end.
Lemma stable_row {F}:@fine_budget F statement_steps stable_copy_body row_fee.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition stable_limit:N:= statement_steps stable_copy_loop+(statement_steps stable_copy_loop+row_fee)*33806089705.
Lemma stable_budget {F}:@fine_budget F statement_steps stable_copy_loop stable_limit.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s dst)as[[[a]| |]|];lia).
unfold stable_copy_loop in Run,W.
refine(N.le_trans _ _ _ (ranked_fine_work statement_steps _ stable_copy_body
(fun x n=>mapped x /\ n=remaining x) row_fee _ _ s r t (conj M eq_refl) Run NT k W) _).
- intros x n v o y (Mx & ->) G NZ Tick E Good.
split;[intros j J;exact(stable_row (dec_clock x) o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x dst)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(no_continue_checked stable_copy_body eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances (dec_clock x) y Mx E)|].
exact(conj(mapped_preserved _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l; apply N.mul_le_mono_l; exact B.
Qed.
Definition stable_mark (p:prog 64):bool:=match p with While (Cmp asm.Less _ (Var Local n)) (Seq (Store _ _) _)=>bool_decide(n=strlit "nl")|_=>false end.
Lemma stable_origin:guest_sites stable_mark QG.entry_call=[stable_copy_loop].
Proof. vm_compute;reflexivity. Qed.
Print stable_limit.
End QdOs.

Module QcKX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QbjL.
Import QaV Qaa QOY Qa1b QaUk QaYr Qa1c Qbcf QbhN Qaqq QYt QXj QaM.
Import Qvr QKe QaKV QaRc QRA QUS Q19 Qvt QBM Qar0 QaR8 Qa6s Qao Qb3 QdD.
Import QaYu Qb8S Qc8U.
Import ListNotations. Open Scope N_scope.
Definition copy_price:N:=Eval vm_compute in scan_cost (below (strlit "i") nal_exp) key_outer_body copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in scan_cost (below (strlit "i") nal_next) warm_body warm_row (address_limit+1).
Definition slots_price:N:=Eval vm_compute in scan_cost (below (strlit "i") nkeys_exp) slots_body slots_row slot_room.
Import QcKW QJk.
Import QcE QaF QJ QdOr QXK QUo.
Definition listed_row:=Eval vm_compute in match normal_quote (fun _=>None) address_row_body with Some n=>n|None=>0 end.
Lemma listed_quote:normal_quote (fun _=>None) address_row_body=Some listed_row.
Proof. vm_compute;reflexivity. Qed.
Lemma listed_budget {F}:@fine_budget F statement_steps address_row_body listed_row.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact listed_quote]. Qed.
Definition listed_price:=Eval vm_compute in scan_cost (below (strlit "i") nal_exp) address_row_body listed_row address_limit.
Import QdOs.
Definition tx_loops:=[(stable_mark,stable_limit);(listed_mark,listed_price);(copy_mark,copy_price);(inner_mark,key_inner_price);(fixed_mark,fixed_price);(warm_mark,warm_price);(slots_mark,slots_price);(log_mark,append_limit);(del_mark,del_price)].
Section Transaction.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque full_over message_list message_rows row_table row_price marked_quote guest_sites tx_loops copy_price warm_price slots_price fixed_price del_price.
Theorem tx_loops_ok:row_counts start ->deletion_bound start deletion_cap ->List.Forall (given_on QG.entry_call start) message_list ->
reached_budget QG.entry_call start raw_log_loop append_limit ->loops_priced QG.entry_call start tx_loops.
Proof.
intros Counts Dels G Log;pose proof(full_over_ok QG.entry_call start message_list G)as E.
destruct rows_computed as(R1 & R2 & R3 & R4 & R5);destruct single_sites as(S1 & S2 & S3 & S4 & S5 & S6 & S7).
assert(Inner:loops_priced QG.entry_call start inner_loops).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(mark_priced start _ _ _ (proj1 M) S1 (everywhere_reached _ _ _ _ (key_inner_work _))). }
assert(Empty:loops_priced QG.entry_call start []) by apply List.Forall_nil.
pose proof(marked_quote_ok QG.entry_call start inner_loops _ E Inner _ _ (some_value _ _ R1))as B1.
pose proof(marked_quote_ok QG.entry_call start [] _ E Empty _ _ (some_value _ _ R2))as B2.
pose proof(marked_quote_ok QG.entry_call start [] _ E Empty _ _ (some_value _ _ R3))as B3.
pose proof(marked_quote_ok QG.entry_call start [] _ E Empty _ _ (some_value _ _ R4))as B4.
pose proof(marked_quote_ok QG.entry_call start [] _ E Empty _ _ (some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) stable_origin (everywhere_reached _ _ _ _ stable_budget))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) (proj2(proj2(proj2 listed_origin))) (listed_work start M Counts _ (everywhere_reached _ _ _ _ listed_budget)))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S3 (copy_loop_work start M Counts _ B1))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S1 (everywhere_reached _ _ _ _ (key_inner_work _)))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S6 (fixed_loop_work start M _ B4))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S4 (warm_loop_work start M Counts _ B2))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S5 (slots_loop_work start M Counts _ B3))|].
apply List.Forall_cons;[exact(mark_priced start _ _ _ (proj1 M) S2 Log)|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(mark_priced start _ _ _ (proj1 M) S7 (del_loop_work start M deletion_cap _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End QcKX.

Module QdOt.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QEw QaN QaF QfZ Qay Qdv Qcd QaiS QU5 QXv QbA QGW QS6 Qa0 Qbm QaiH Q9X Qcj QcR Qb3 QpU QtE QEN Qms QdX QkJ QIj QRd QG3 QM5 QbN QdK Qbx Q0K Qcy QGp QS5 QTB Qfd Qcs QcH Qie QcA Qwo QqZ Qkr QaR Qcz QuQ QeX Qaq QU6 QmM QAr Qpb Qh5 Qdd QeO QyM QUW QrQ QbX QrY QlE QpC QcB Qs1 Qdi QiX QqT QLq Qka Qa2 QaD QaX QXn Qo0 QeC Qjr Qs9 QhZ QTu QJ9 Qzp QaA QtU Q7a QtY Qey QoR Qkc Q7I QlO QsH Qby Q2G QF9 QOv Qmf QoX Qj1 Qlg QnH QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qgn Qh4 Qr9 QrA QlR Qn0 Q7A QQL QOW QbG Quh Qkm QCB QbH Q8H Qb0 Qfe QBm Qzm Qxn QvQ QpF QQw Q8N QJT Qni QRk QM4 QOd QaAX Qa1C Q1T QaVt Qa0h Qqw QmA Qa1B QaHW Qat Qce QaG QbP QaC QfS QeY Qdj QcD Qba QaI Qbs Qch Qjd Qf3 QbJ Qga QfH QbZ Qem QHe QafX QaM QjM QiO Qio QeZ Qb6 Qbu Qbl Qt5 QeR QbC Qbo QbK Qao QhW QakP QtA QES Qo4 QaG7 QaX5 QK4 QkD Qaqu Qoo Qv9 Qa1K QJG QaMx Qfq Qaj QH8 QavN QaQP QaN9 Qaj2 QarC QdL QpL QbS ProtectedGlobal QaAo QvS Qbt Qx1 Qa2Q QaGT Qo9 QWS QyF QUa QjG Qh2 QjF QTS Qaks QaXu QaR4 QkL QbL QbV Qdh Q2g Qcx QkM QhU Q3O Qvb Q3D Qb7 QY Qah QZM Qap QaT QcP Qtl Qp3 QNF Qab QjS Qc9 QFH QFw Qam Qad QsN QcJ Qcc QYd QT1 Qew Qcb Qbb Qbr QjU QkX QZU Qhc QhX QjK QdW Qau Q5P Q5F Qdo QmB QhL QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qg0 Qae Qpa Q3P Qag Qik QE7 Qac QVV Qbj Qbq Qbc QHD Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70 Q4U Q1Q QbT QaY Qak8 QlG QadR Qim Qhq QVD QaQ Qh1 Qpm QqS QhY Qjm QapQ Qkf Qha Qgo QkF QZI Qagu Qars QabT QasG Qaq4.
Import QfO.

Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai QaL Qan QbY QaV Qax QaB QvP Qa5 QbB QiT QcI QcZ Qbi QcK Qck QyS Qbb7 QaH QaO Qdx QBb QMc Q2H.
Import Qaf Qda Qd8 QabE QcN QMG.
Import Basic HostMemory.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QOX QVO Qt4 QC1 QatH.
Import QbaB Qbcg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QapD.
Import QkL.
Import QvP QbL Qar QbV Qdh.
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
Import Q2g Qik QkF Qcx QkM QhU Q3O Qvb Q3D Qb7 QY QT Qah QU QZM Qap QaT Qak QQ QcP Qtl Qp3 QNF Qab Qai QjS Qaf QJ Qc9 Qpa Qaa QFH QaH QaQ QFw QN Qam QG Qad QsN.
Import QcJ Qcc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYd QT1 Qew Qa5 Qcb Qbb Qbr QaV QbY QjU QiT QkX QZU Qhc QhX QjK QdW Qau QaL.
Import Q5P Q5F Qdo QmB QhY QhL Qha QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qgo Qg0 Qae Qpa Qhq Q3P Qag Qik QE7 Qac.
Import QVV.
Import Qbj.
Import Qax Qbq Qbc QHD.
Import Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabE QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70 Q4U Qaos QarY Q1Q.
Import QaZ QJk.
Import QbT QaY Qak8 QaL QlG.

Import Qbg QTV Qaex Q4U QadR QPf Qq6 Qrg QC1 Qt4.
Import QkL.
Import QvP QbL Qar QbV Qdh.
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
Import Q2g Qik QkF Qcx QkM QhU Q3O Qvb Q3D Qb7 QY QT Qah QU QZM Qap QaT Qak QQ QcP Qtl Qp3 QNF Qab Qai QjS Qaf QJ Qc9 Qpa Qaa QFH QaH QaQ QFw QN Qam QG Qad QsN.
Import QcJ Qcc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYd QT1 Qew Qa5 Qcb Qbb Qbr QaV QbY QjU QiT QkX QZU Qhc QhX QjK QdW Qau.
Import Q5P Q5F Qdo QmB QhY QhL Qha QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qgo Qg0 Qae Qpa Qhq Q3P Qag Qik QE7.
Import QVV.
Import Qbj.
Import Qan QnR QaG Qbc QeN Qmd QaD Qf2 QgR Qcv QbR.
Import Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU.

Import Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabE QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70.
Import QcK QaC Qac QaI Qax QvS QQK QHD QJk QJO QES QaAo QQ1 QPf QQH.
Import QdS QbT Qaj QSL Qv9 QaL QlG Qck QSx QFb QJG Qof Qfq QaB QaZ QbxM Qcd QS1 QQT.
Import QbfC Qaos QbOl.

Import QbUB QbKi QiT Qwr.
Import Qbmp Qbcg.

Import Qbrn QbOk QapD Qbud Qb7c.

 

Import QcKW QUN Q4U QSo QJk QFb.
Import QaN QaF QgH.
Import QSx Qhi.
Local Opaque source_work.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Vectors.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables (rcs:word 64)(j:N).
Variables (raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(before_writes bo rcs j).
Local Abbreviation Inv0:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation prefix_writes:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Hypothesis Free:free_regions O item bs arr tx msg prefix_writes.
Hypothesis Facts:rows_facts O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words (hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\(outside prefix_writes a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words (hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\outside prefix_writes a.
Lemma raw_push_vector (s u:S) q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->reached raw_log_loop s q u ->raw_push_mark q=true ->
FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot u bo 40 l /\vector_storage_frame u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(reach_first _ _ _ _ Next)as[(_ & <-)|(q1 & v1 & E1 & N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site raw_push_mark outside_transaction q1=true).
{ unfold raw_log_row in E1;inversion E1;subst;[eapply excluded_body;[exact Closed|exact(proj1 M:code(dec_clock s)=guest_table)|eassumption|reflexivity]|reflexivity]. }
pose proof(excluded_reach _ _ Closed _ _ _ _(child_code _ _ _ _(proj1 M:code(dec_clock s)=guest_table)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ lazymatch goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
destruct(raw_log_row_separated(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New & Kept);
refine(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M)_ _ New Next eq_refl);
[rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ Run);exact Bo0
|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold gas_cell in *;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+ exfalso;lazymatch goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(no_continue_checked raw_log_row eq_refl _ _ H)end.
Qed.
Lemma get_raw z hp u:Inv0 z ->reached receipt_prefix caller receipt_rows z ->heap_ptr_at z hp ->
reached receipt_rows z raw_log_row u ->
exists Q:footprint,Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ leaf_table_slot u bo 40 raw /\ vector_storage_frame u raw Q.
Proof.
intros Inv At H Inside.
pose proof(path_mapped _ _ _ _ Mc At)as Mz.
destruct raw_loop_receipt_path as(_ & No).
destruct(reach_first _ _ _ _ Inside)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
unfold receipt_rows in Edge;inversion Edge;subst;try rename v into z.
2:{ exfalso;pose proof(excluded_reach _ _ (proj1 raw_push_closed) _ _ _ _(child_code _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off. }

pose proof Inv as((Pz & Kz & Sz) & Lz);destruct Facts as(Raw & Stb & Hdr & Data).
pose proof Pz as((RM & _) & _);destruct RM as(hq & old & fresh & warm & Hq & Al & Lim & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached receipt_prefix caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(fixed_name receipt_prefix p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_ & _ & _ & _ & _ & Hd & _);rewrite frame_slot_offset;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,prefix_writes b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_ & (hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B & L & Own & B1 & B2) & _);destruct(Fit B L Own)as(_ & _ & End);lia. }
assert(Rraw:prefix_writes raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:prefix_writes rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:prefix_writes stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:prefix_writes sd(8*sc))by(right;right;right;split;reflexivity).
destruct(list_at O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1 & Live1).
{ intros a(Hi & [Free1|(o & Io & ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold segment_apart in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(steady_span O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(steady_weaken O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
exists P1;split;[exact Slot40|].
exact(raw_push_vector z u _ raw P1 Mz Bz Slot40 Slot1 Live1 Next eq_refl).
Qed.
End Vectors.
Section Exit.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis Pairs:saved_pair_words QG.entry_call start lower.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(QbaB.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QbaB.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).

Lemma row_at u:reached receipt_prefix caller raw_log_row u ->
exists Q:footprint,Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ leaf_table_slot u bo 40 raw /\ vector_storage_frame u raw Q.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(enclosing_on_spine_sound raw_loop_parent raw_push_mark outside_transaction (proj1 raw_push_closed) _ _ (proj1 raw_loop_receipt_path) caller u raw_log_row(proj1 Mc)At eq_refl)as(z & Path & Inside).
pose proof Storage as St.
pose proof(early_free O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr & _ & Early0 & _).
assert(B:Before z).
{ refine(spine_path before_locals before_leaf raw_loop_parent before_effect receipt_prefix caller Before(proj1 Mc)
(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)
(before_leaves O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0)
(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)
receipt_prefix receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }

destruct St as(_ & Fre & _ & Rows & _).
destruct(carry_heap O ws item bs pl rows n bo arr tx log buf msg fence first _ caller z(proj1 B))as(hp & H & _).
exact(get_raw O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Fre Rows z hp u B (cut_path_reaches _ _ _ _ _ Path)H Inside).
Qed.
End Exit.
End QdOt.

Module QcKY.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QEw QaN QaF QfZ Qay Qdv Qcd QaiS QU5 QXv QbA QGW QS6 Qa0 Qbm QaiH Q9X Qcj QcR Qb3 QpU QtE QEN Qms QdX QkJ QIj QRd QG3 QM5 QbN QdK Qbx Q0K Qcy QGp QS5 QTB Qfd Qcs QcH Qie QcA Qwo QqZ Qkr QaR Qcz QuQ QeX Qaq QU6 QmM QAr Qpb Qh5 Qdd QeO QyM QUW QrQ QbX QrY QlE QpC QcB Qs1 Qdi QiX QqT QLq Qka Qa2 QaD QaX QXn Qo0 QeC Qjr Qs9 QhZ QTu QJ9 Qzp QaA QtU Q7a QtY Qey QoR Qkc Q7I QlO QsH Qby Q2G QF9 QOv Qmf QoX Qj1 Qlg QnH QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qgn Qh4 Qr9 QrA QlR Qn0 Q7A QQL QOW QbG Quh Qkm QCB QbH Q8H Qb0 Qfe QBm Qzm Qxn QvQ QpF QQw Q8N QJT Qni QRk QM4 QOd QaAX Qa1C Q1T QaVt Qa0h Qqw QmA Qa1B QaHW Qat Qce QaG QbP QaC QfS QeY Qdj QcD Qba QaI Qbs Qch Qjd Qf3 QbJ Qga QfH QbZ Qem QHe QafX QaM QjM QiO Qio QeZ Qb6 Qbu Qbl Qt5 QeR QbC Qbo QbK Qao QhW QakP QtA QES Qo4 QaG7 QaX5 QK4 QkD Qaqu Qoo Qv9 Qa1K QJG QaMx Qfq Qaj QH8 QavN QaQP QaN9 Qaj2 QarC QdL QpL QbS ProtectedGlobal QaAo QvS Qbt Qx1 Qa2Q QaGT Qo9 QWS QyF QUa QjG Qh2 QjF QTS Qaks QaXu QaR4 QkL QbL QbV Qdh Q2g Qcx QkM QhU Q3O Qvb Q3D Qb7 QY Qah QZM Qap QaT QcP Qtl Qp3 QNF Qab QjS Qc9 QFH QFw Qam Qad QsN QcJ Qcc QYd QT1 Qew Qcb Qbb Qbr QjU QkX QZU Qhc QhX QjK QdW Qau Q5P Q5F Qdo QmB QhL QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qg0 Qae Qpa Q3P Qag Qik QE7 Qac QVV Qbj Qbq Qbc QHD Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70 Q4U Q1Q QbT QaY Qak8 QlG QadR Qim Qhq QVD QaQ Qh1 Qpm QqS QhY Qjm QapQ Qkf Qha Qgo QkF QZI Qagu Qars QabT QasG Qaq4.
Import QfO.

Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai QaL Qan QbY QaV Qax QaB QvP Qa5 QbB QiT QcI QcZ Qbi QcK Qck QyS Qbb7 QaH QaO Qdx QBb QMc Q2H.
Import Qaf Qda Qd8 QabE QcN QMG.
Import Basic HostMemory.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QOX QVO Qt4 QC1 QatH.
Import QbaB Qbcg.
Import Qc5U.
Import Qbmp Qwr Q1Q QbUB QbKi Qchp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdOt QcKW QJk QSo QaYu QiT.
Import QaN QaF QgH.
Import QPf QJO Qbu QvP QlG.
Import QHD Qax QaG QaD QFb.
Definition full_logs:=match enclosing_on_spine raw_loop_parent raw_push_mark not_transaction message_continuation with Some p=>p|None=>panLang.Skip end.
Definition log_rest:=match full_logs with Seq _ q=>q|_=>panLang.Skip end.
Example log_sites:enclosing_on_spine raw_loop_parent raw_push_mark not_transaction message_continuation=Some full_logs /\
spine_clear tx_merge_marker raw_loop_parent message_continuation=true /\
full_logs=Seq raw_log_loop log_rest /\excludes_site raw_push_mark not_transaction log_rest=true /\
forallb(excluded_entry raw_push_mark not_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example region_owned:forallb(fun item=>owned after_message raw_push_mark(fst(snd(snd item))))(functions guestAst)=true /\
owned after_message raw_push_mark QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:guest_sites after_message QG.entry_call=[message_continuation].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start raw_log_row u ->
exists caller,reached QG.entry_call start message_continuation caller /\reached message_continuation caller raw_log_row u.
Proof.
intros M At;destruct(owner_between after_message raw_push_mark(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At (eq_refl:raw_push_mark raw_log_row=true))as(o & x & O & Ro & Inside).
pose proof(reached_selected after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.

Lemma row_before(caller u:S):mapped caller ->reached message_continuation caller raw_log_row u ->reached receipt_prefix caller raw_log_row u.
Proof.
intros M A;destruct log_sites as(L & Clear & B & Off & Cl).
destruct(enclosing_on_spine_sound raw_loop_parent raw_push_mark not_transaction Cl _ _ L caller u raw_log_row(proj1 M)A eq_refl)as(w & Path & Inside).
pose proof(path_before tx_merge_marker raw_loop_parent _ w _ caller Path Clear eq_refl)as P1.
apply (reached_trans _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ P1)).
rewrite B in Inside|-*. cbn[before_mark tx_merge_marker].
destruct(reach_first _ _ _ _ Inside)as[(X&_)|(p&x&Edge&Rest)];[discriminate X|].
inversion Edge;subst.
- eapply reached_trans;[eapply reached_child;[apply reached_root|constructor]|exact Rest].
- exfalso;pose proof(excluded_reach _ _ Cl log_rest x raw_log_row u (child_code _ _ _ _ (path_code _ _ (proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path)) Edge) Off Rest)as Bad;change(true=false)in Bad;discriminate.
Qed.
Theorem raw_vector_at input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->
unpaired_releases_from QG.entry_call start (lower+1) ->saved_pair_words QG.entry_call start (lower+1) ->
message_packets start lower ->
forall u,reached QG.entry_call start raw_log_row u ->exists bo raw (Q:footprint),
Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ leaf_table_slot u bo 40 raw /\ vector_storage_frame u raw Q.
Proof.
intros D start Ends U P Packets u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qav.declaration_base _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller & At & Inside).
destruct(continuation_origin start caller M At)as(site & ls & ret & out & Rs & Enter & Run & Eq).
assert(In0:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:has_word caller(strlit "out")out)by(rewrite Eq;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first &
(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & o & del &
World & Layout & Storage & Pk & _ & _) & _ & _).
rewrite <-Eq in Storage,Pk.
exists bo,raw.
refine(row_at O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k (lower+1)caller
D M Base At U P World Layout Storage Pk _ u (row_before caller u (path_mapped _ _ _ _ M At)Inside)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem raw_vector_budget:covered_budget raw_log_loop append_limit.
Proof.
refine(covered_budget_late 14 _ _ _).
- refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts covered_histories))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) Late.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(raw_vector_at input ctxt s0 k 0 D (fun p s r t A E=>late_exit 14 s0 k p s r t Late A E)
U1 P1(message_packets_hold input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1))as V.
intros s r t j At Ms Run NT W.
pose proof W as J. unfold raw_log_loop in J;rewrite source_work_unfold in J;cbn [work_layer]in J;unfold enters_loop in J.
match type of J with context[eval s ?g]=>destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G end;
try solve[injection J as <-;vm_compute;discriminate].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in J;[injection J as <-;vm_compute;discriminate|].
destruct(clock s=?0)eqn:C;[injection J as <-;vm_compute;discriminate|].
apply N.eqb_neq in C.
assert(NZ:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(V (dec_clock s)(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G NZ C)))as(bo&raw&Q&Slot&Bo&L&Vec).
exact(priced_raw_loop s t bo raw Q r j Ms Bo Slot L Vec Run NT W).
Qed.
End Facts.
End QcKY.

Module Qb8T.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx QbZ QbB.
Import QaGb.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qax Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q8p Qc8 Qa2v.
Import QNK QU QaSe QbPa QaR Qd2 Qoj Qbrx QaRX.
Import QbKm Qc6b Qb0O Qc6c QcsR Qa7G Qc6g QaL.
Import QbfO QbPl QaxA Qaws.
Definition marked_writer p f:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call (set_clock k s0)p s ->
forall q x args b ls rt,lreach p s q x ->calls_here q f args ->QJ.entry_call x f args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x))).
Theorem marked_sender_edit flag:marked_writer tx_body (edit_f flag).
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k ((D & M0 & Sites0 & _) & Facts & Meter & _) en Root q e args b ls rt L H E t R.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as(((Res & _) & _) & _).
destruct(sender_guard_at input ctxt s0 (k+1) 0 (more_clock 1 en) D U1 P1 Res (more_reached 1 _ _ _ _ Root) ltac:(change(1<=clock en+1);lia))
as(first & bo & arr & pl & rows & n & bs & ws & Init & Body & Input & Mf & Output & Low & Sponge & Bo & Arr & Code & _).
destruct(sender_spine flag en e q args L H)as(mid & tail & Fresh & -> & Way).
pose proof(QdM.entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L) H E)as Call.
intros rr tt w Run NT Work;eapply N.le_trans;[refine(zero_work _ _ M0 (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Call R)) _ rr tt w Run NT Work)|vm_compute;discriminate].
pose proof(more_reached 1 _ _ _ _ R)as Raised.
assert(Ne:clock e<>0)by(destruct E as(? & _ & _ & T);exact T).
assert(Above:reached b(set_locals ls(dec_clock(more_clock 1 e)))clear_storage(more_clock 1 t))by(rewrite more_dec by exact Ne;exact Raised).
exact(guarded_sender_empty flag tail b ls rt (more_clock 1 t) input ctxt s0 (k+1) first (more_clock 1 en) (more_clock 1 mid) (more_clock 1 e) 1 bs pl rows n bo arr ws
D U1 P1 Init (fun u v r Ru Run Tv G=>Body u v r Ru Run ltac:(lia) G) Input
(more_reached 1 _ _ _ _ Root) (more_evaluate 1 _ _ _ _ Fresh ltac:(discriminate))
(spare_path _ _ _ _ _ Way) ltac:(change(1<=clock e+1);lia) Mf Output Low Sponge Bo Arr Code (more_entry 1 _ _ _ _ _ _ E) Above ltac:(change(1<=clock t+1);lia)).
Qed.
End Qb8T.

Module QdOu.
Import QaoU QaGE QQ3 Qgk Qak5.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QkH Qjw Qasf QatB QUj QacD Qavz Qavy Qvb QRO QiY QxP Qc1 QT4 QE7 QfE Qas QT Qyj QU Qal6 Qap QaT Qak QHp QQ QcP Qtl Qp3 Qab Qai QJ Qc9 Qac Qag Qaqk QarX QuX Qrl QEF Qpa Qaa QN Qam Qha QG Qaz.
Import QaEx Qik Qah Qbb QjK QcJ Qcc QhX Qhc Qvw Qbr QaV Qaf.
Open Scope N_scope.
Import QFN QxE Qar.
Import QJ QFA QF4 QeM QdM Qaou Q3E Qarx QKy.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL QajH QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbK Qae.
Import QN.

Import QLr QaM.
Import QU QZ Qeg Qav3 Qar1 QaPL Qata.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Q49 Qbmu QbaF QbjO Q0d Q3b Qa5 Qc9 QiT.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbKo QaRd Qbo1 Qbo0 Qa6v Q5G.
Local Abbreviation credit:=(function_body guestFn_create_ether).
Local Abbreviation erase:=(function_body guestFn_clear_account_preserving_balance).
Import Q70 Q7P Qb74 QbPc QbKq QbKp QWi QV2 Qa7 QadR Qaao QaaF QbFP Qbmv Q2H.
Import lemmas.

Import Qan Q9e QbT Qap QJK Qag.
Import Qav.

Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx.
Import QaGb.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Import words.
Import Qhb Qa2v.
Import Qbms Qbmt QaSe QbfO Qa7G Qcn.
Import finite_map.
Import Q2H QaQ Qbcg Qbmp Qa5 QU.
Import QbUH Qa3y QaHC Qqz QY Qac.
Import words.

Import Qchx Qaqq Qb0Q Qa6.
Import QcsX Qb0R.
Import QcKN Qbmv Qchw QbFP QcsU QauI QatH.
Import QcKO Qb8T.
Import QcKM Qaws.
Section Charges.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list (stcname * struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis P:saved_pair_words QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start message_continuation caller.
Hypothesis Work:witness_cache_after_workspaces start ws.
Variables (be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv (u:S):=Before u /\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:
reached receipt_prefix caller q x ->lreach message_continuation caller q x ->CreditInv x ->
calls_here q(strlit "create_ether")args ->sender_args args=true ->
QJ.entry_call x(strlit "create_ether")args b ls rt ->
let en:=set_locals ls(dec_clock x)in
b=credit /\at_prefix start caller credit en /\mapped en /\amount_shaped en /\
exists key,has_word en(strlit "addr")key /\Pay key en.
Proof.
intros A Lex (Inv & Live) Here Good En u.
destruct(Q70.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x (strlit "create_ether") args b ls rt eq_refl Good A Inv En)as(Q & key & K & Addr).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex))Here En)as At.
pose proof(path_code _ _ (proj1 mapped0) _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex)))as C.
destruct(settlement_shape input ctxt s0 k false x args b ls rt D C En At)as(-> & Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Lemma credit_first (x y:S):reached receipt_prefix caller sender_credit x ->lreach message_continuation caller sender_credit x ->
CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QJK.sender_operand;credit_amount "gra"]).
destruct(plain_call_exit (strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
assert(Here:calls_here sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> & At & M & Sh & key & Addr & Live).
split.
- exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout (proj1 Work) start caller mapped0 (declaration_base _ _ _ D) Rc Scratch
(fun u a rv w R Qu Au Ku E=>packet_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E (N.le_0_l _) Work Qu Au Ku)
be0 rcs skey fee j Free Facts sender_credit x (strlit "create_ether") args credit ls rt v t eq_refl Here A (proj1 Inv) En Ev).
- pose proof(paid_return create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High credit_returns_commit input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t (set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem marked_credit_body q x args b ls rt:Pk caller ->L caller ->lreach message_continuation caller q x ->
calls_here q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc (I & J);split.
- exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args (path_code _ _ (proj1 mapped0) _ _ Rc)
(conj(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live) Lex Here)as(A & Inv & Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_ & <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> & At & M & Sh & key & Addr & Pay0).
exact(QcKM.paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Theorem credit_ready_work:ready_work false.
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_setup covered_facts)).
intros input ctxt s0 k (D & Facts) caller Rc
(out & bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & outer & src & Addr &
(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & out0 & del &
Work & Layout & Storage & Q & _) & Top & Own & Live) q x args b ls rt Lex Here En.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
pose proof(proj2(proj1 Layout))as High.
refine(marked_credit_body O ws item bs pl rows n bo arr tx log buf msg fence first Layout (w2n out+96) outer src
ltac:(lia) ltac:(lia) input ctxt s0 k caller D U P Rc Work be0 rcs skey fee j (proj1(proj2(proj2 Storage))) _ (proj1 Storage)
q x args b ls rt Q Live Lex Here En).
intros a len I;exact(proj1(proj2 Storage)a len(or_introl I)).
Qed.
Theorem marked_credit:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call (set_clock k s0) tx_body en ->
forall q e args b ls rt,lreach tx_body en q e ->calls_here q(settlement_name false)args ->
QJ.entry_call e(settlement_name false)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock e))).
Proof.
refine(covered_map _ _ _ (covered_both _ _ joint_returns(covered_more 13 _ credit_ready_work))).
intros input ctxt s0 k (Joint & W) en R q e args b ls rt L H E.
destruct(settlement_origin false en e q args L H)as(site & body & ps & sh & val & u & Path & Call & Run & Sh & Shape & Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)message_continuation caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
intros y Ry.
pose proof(W (more_clock 13 caller)(more_reached 13 _ _ _ _ Rc)(raise_ready _ _ (Joint caller Rc))
q (raised 13 e)args b ls rt(lreach_more 13 _ _ _ _ Tail)H(raised_call 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs & _ & _ & Tick);rewrite(raised_entry 13 ls e Tick)in Step.
intros r t n Ev N Cost.
refine(Step (raised 13 y)(raised_reached 13 _ _ _ _ Ry)r(raised 13 t)n(raised_run 13 _ _ _ _ Ev N)N _).
rewrite raised_work;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)].
Qed.
End QdOu.

Module QdOv.
 
Import Qcx QhY.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8Q QbP Qjw QaDa Qas QY QT QU QaaD Qd5 QIt Qay7 Qaku Qhx Qap Qak QaE QaL QQ Qcz QcZ Qbi Qab Qai QacU QlH QJ QaRY QaZu QuX QLx QaFZ QarC Qrl QUO Qyk QgP Qaa QN Qha QG Qaz Qdp.
Import QMW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QFN QxE.
Import Qbhq Qqe.
Import QbKn Q49 QaRd QKy Qa6v Qa7 Qbb Qan.
Lemma nonce_locals ls rt (key:word 64):
lookup_code guest_table (strlit "increment_nonce") [ValWord key]=Some(function_body guestFn_increment_nonce,(ls,rt)) ->
FLOOKUP ls (strlit "amount")=None /\ FLOOKUP ls (strlit "h")=None.
Proof.
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Decl;destruct(_ && _)%bool;[|discriminate].
intros [= <- <-];split;vm_compute;reflexivity.
Qed.
Import Qaws Qac1.
Theorem priced_creation_nonce stamp input ctxt initial k (entry marked:S) q args b ll rt msg bs pl rows n bo arr tx log buf fence first owns world kb X st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st creation_body entry ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
lreach creation_body entry q marked ->calls_here q(strlit "increment_nonce")args ->
QJ.entry_call marked(strlit "increment_nonce")args b ll rt ->
pinned_bundle stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
cheap_destroys b(set_locals ll(dec_clock marked)).
Proof.
intros D start U P Init Route Msg
(((Storage & _) & Key) & Names & _ & _ & Place & _) Links BL LX Gap Sponge Path Here Enter Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Init) Route)as M.
destruct(nonce_prefix _ _ _ _ _ _ _ M Msg Storage Path Here)as(z & AtZ & Execute & AtMark & -> & Data & Dom & Byte & Named).
clear Path Here.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(creation_key_data entry z bs tx msg fence first owns Data Dom Byte Key)as(key & extra & Field & Gr & Operand).
assert(Target:gas_cell entry msg 32=Word key)by(unfold gas_cell in *;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al & Low).
pose proof(owned_created_key z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:pinned_bundle stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(pinned_operand stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_ & item & address & L & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(caller_table_links_data entry z Data Dom Byte Links)as W.
pose proof(receipt_lookup_indexes z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(W bs tx B T)as(Order & Fields & _).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(plain_call_none z marked _ _ Execute)as(pc & ls & sh & rv & fin & (argv & Actual & Lookup & Tick) & Body & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock z))in *.
destruct(prelude_frame_tables z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te & Ke).
pose proof(creation_mark_bundle stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(resident_mark_created en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf & Keep & _).
pose proof(created_key_keep en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in *.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
pose proof Enter as(vs & Act & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(w & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as <-.
set(u:=set_locals ll(dec_clock m))in *.
assert(V:reached creation_body entry (function_body guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(prelude_frame_tables fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu & Ku).
pose proof(proj1(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) V Names))as J.
assert(Amount:amount_shaped u).
{ split;[|split].
- intros v L;change(FLOOKUP ll(strlit "amount")=Some v)in L;rewrite(proj1(nonce_locals _ _ _ Look))in L;discriminate.
- intros v L;change(FLOOKUP ll(strlit "h")=Some v)in L;rewrite(proj2(nonce_locals _ _ _ Look))in L;discriminate.
- exact(code_hash_word input ctxt initial k _ u D (reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ Route V))). }
exact(MarkBuilderWalkWriter.attempt_writer_destroys stamp nonce_rest account_reach (fun _=>false) MarkBuilderWalkAccounts.nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through)))
X world kb input ctxt initial k st u key 0 bs pl rows n bo arr tx log buf msg fence first
D Init (reached_trans _ _ _ _ _ _ Route V) U P Mm Amount Tu Arg (or_intror Ku) J Sponge (fun _ _ _=>N.le_0_l _)
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
End QdOv.

Module QdOw.
 
Import Qcx QhY.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8Q QbP Qjw QaDa Qas QY QT QU QaaD Qd5 QIt Qay7 Qaku Qhx Qap Qak QaE QaL QQ Qcz QcZ Qbi Qab Qai QacU QlH QJ QaRY QaZu QuX QLx QaFZ QarC Qrl QUO Qyk QgP Qaa QN Qha QG Qaz Qdp.
Import QMW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QFN QxE.
Import Qbhq Qqe.
Import QbKn Q49 QaRd QKy Qa6v Qa7.
Import QbUF QaSe QbFO QbPb QaoM Qq6 Qrg Qt4 QC1 QOX QeP QBb Qdg Qai Qdx Qav Qa0 QbH Qbb Qan.
Import Qb8T QdOv.
Theorem covered_creation_nonce:marked_writer creation_body (strlit "increment_nonce").
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ (covered_more 3 _ covered_facts)(covered_more 3 _ covered_histories)))).
intros input ctxt s0 k ((D & M0 & Sites0 & _) & Facts & Meter & _) c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+3) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _).
destruct(Inside (N.le_0_l _))as((_ & (Sys & Tx & Res & _) & _) & _).
destruct(creation_entry_reached input ctxt s0 (k+3) 1 (more_clock 3 c) D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (more_reached 3 _ _ _ _ Root))
as(sc & bo & arr & pl & rows & n & bs & ws & msg & tx & log & buf & dir & floor & fence & first & packet & stop & base & Entry).
destruct Entry as(_ & Sp & Pl & _ & (BL & Lb & Ba & Atx & _) & _ & Key & _ & _ & _ & Msg & Seed & Links & _ & (ws0 & kb & X & Old) & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws0 kb X (more_clock 3 c) Old)as(stamp & Pin).
destruct(checked_pair_order (set_clock k s0) M0 B(live_saved_pairs_sound _ (proj1 M0) Sites0))as(U0 & P0).
destruct(precreate_back _ _ M0 Root)as(m & site & sc0 & els & en & u & ls & sh & val & mid & _ & _ & Rsc & _ & _ & _ & CE & _ & Steps & Pick & _ & _ & _ & _ & _ & DC & _).
destruct(wrapper_after_attempt_init _ _ (proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Pick) DC)))as Route.
assert(LX:w2n log+journal_bytes<=w2n tx)by lia.
exact(priced_creation_nonce stamp input ctxt s0 k c x q args b ll rt msg bs pl rows n bo arr tx log buf fence first base ws0 kb X st
D U0 P0 Init Route Msg (creation_journal_seed_frame (more_clock 3 c) c _ _ _ _ _ _ _ eq_refl Seed) (caller_table_links_data (more_clock 3 c) c eq_refl eq_refl eq_refl Links) BL ltac:(lia) ltac:(lia) ltac:(lia) L H E (pinned_frame stamp (more_clock 3 c) c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Pin) e R).
Qed.
End QdOw.

Module QdOx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx QbZ QbB.
Import QaGb.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qax Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q8p Qc8 Qa2v.
Import QNK QU QaSe QbPa QaR Qd2 Qoj Qbrx QaRX.
Import QbKm QbFO Qcz QavG QlH Q3E Qag QaD Qcg QY.
Local Abbreviation creation:=(function_body guestFn_process_create_message).
Lemma creation_direct_memory (c x:S) q args:mapped c ->
lreach creation c q x ->calls_here q(strlit "destroy_storage")args ->
memory_globals x=memory_globals c.
Proof.
intros M L H.
cbv [function_body guestFn_process_create_message body] in L.
destruct(QlH.lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & u & E & Run & _ & _ & Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(QaqH.named_body c _ _ b ls rt snapshot_body M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(QavG.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v & _ & _ & Tail).
destruct(QavG.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z & _ & Later)].
- destruct(QavG.lreach_plain _ _ _ _ _ First)as(_ & ->).
exact(depth_snapshot_memory _ _ _ Run).
- pose proof(QavG.mentions_site _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Import Qb8T QbPl.
Theorem direct_creation_destroy:marked_writer creation (strlit "destroy_storage").
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts covered_creation_empty)).
intros input ctxt s0 k ((M & _) & Empty) c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(lreach_reached _ _ _ _ L)as Lex.
pose proof(path_code _ _ (proj1 Mc) _ _ Lex)as Cx.
destruct(destroy_binds x args b ls rt Cx E)as(-> & _).
destruct(destroy_entry_only(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_ & ->).
pose proof(reached_trans _ _ _ _ _ _ R(QdM.entry_reached _ _ _ _ _ _ _ _ _ Lex H E))as Site.
intros rr tt w Run NT Work;eapply N.le_trans;[refine(zero_work _ _ M Site _ rr tt w Run NT Work)|vm_compute;discriminate].
destruct(Empty c R)as(tx & tab & Ts & (Access & Slot) & Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ leaf_table_slot x tx 32 tab /\root_known_empty x tab).
unfold leaf_table_slot,root_known_empty,gas_cell;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End QdOx.

Module QdOy.
Import QQ3 Qgk.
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
Import extra.
Import alist.
Import Qaw Qit QbI QFM QagL Qc1 QmL Q8v QaDd QavB Qas QY QT QU QnR QaE QbT QQ Qab QJ QaY Qac QuX Qwm Qbxy QaPn Qabm Qrl Qhq Qaa QaH QN Qam QDT Qbk Qdp.
Import QFN QxE Qar QWC Qcx QhY.
Import words alignment.

Import Qay2 QYb Qcj Ql5 QaFx QbQ Qaf QsQ Qac Qbx QaEq QDT Qad Qata Qau.
Import Q7g Qgk.
Import Qan9 Qc1.
Import Q6X Qjw Qq1 Qaz.
Import Qaw8 Qd5 Qab.
Import Qaw QbI QY QT QU QcX Qap QZ Qaq QaK QQ QJ QaY QVY QaLE Qabm Qhf Qaa QaH QN Qam QG Qbk Qdp Qae.
Import QaOz QbtR QbtS QbtT QbtU QaPn Qrl QE7 Qas Qc9 Qai QaE Qh4 Qa6.
Import SourceAllocation.
Import SourceSemantics.
Import Qak Qah QaWP Qaou Qbr QF4 QFA QaV Qax Q3E QaDd Qbb QLx.
Import Qha.
Import QiY.
Import QdM.
Import QKo.
Import QKy Qav3 QaRd QaJa.
Import QQ3 Qgk.
Import Qc1 QFl Qbqc Qas QY QT QU QZ Qaw0 QaE QQ Qxu QJ Qwm Qrl QUO QN Qbk Qdp Qae.
Import QFN QxE Qar QWC Qcx QhY.
Import QbiW QaaR QagL QeM QaY Qra Qa4 QbC Qa7 Qan QcX QaK Qaq QaPn.
Import Qar1 QaEb QboZ QbuQ Qb71 Qb72.
Import Qchu Qa6v QcI1 QcsS QcI2 Qb0P QcI3 QaoK Q49.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
Local Abbreviation create_body:=(function_body guestFn_create_finish).
Local Abbreviation setter:=(function_body guestFn_set_code).
Import QbUG QKy QaFZ QajT QJ1.
Example direct_finish_closed:excludes_site destroy_mark finish_allowed create_body=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaws Qbmx.
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem root_finish_destroys input ctxt s0 k dd lower (en:S) child bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start initialized_attempt_tail dd ->reached initialized_attempt_tail dd create_body en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->creation_journal_names en log ->
has_word en(strlit "child")child /\ has_word en(strlit "msg")msg ->active_child en child ->frame_record child ->caller_table_links en ->
install_key bs msg tx fence first en ->creation_placement en msg ->
late_run lower create_body en ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
cheap_destroys create_body en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn (Hc & Hm) A Fr Links Saved Placement Late Seed.
pose proof(reached_trans _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(cheap_through finish_names finish_allowed create_body en(proj1 finish_closed)direct_finish_closed(proj1 Me)_).
intros f c x args b ls rt N Ac Here En.
unfold finish_names,named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.

pose proof(proj1 Seed)as R.
pose proof R as(hp & os & fs & warm & H & Al & Cap & _ & _ & _ & Gap & Fits & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(create_tail_reached en x c args child msg Me A Hc Hm Ac Here)as(len & cc & V1 & V2 & Narg & Small & Size & Msg1 & _ & Fee).
pose proof(path_mapped _ _ _ _ Me V1)as Mcc.
assert(Hcc:heap_ptr_at cc hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target_any cc x c args b ls rt hp len Mcc Hcc Cap Narg Small V2 Here En)as(-> & Code & Len & Bound & Heap & Gl & (m0 & key & LocalMsg & Addr & Cell) & High).
unfold has_word in Msg1,LocalMsg;rewrite Msg1 in LocalMsg;injection LocalMsg as <-.
set(x0:=set_locals ls(dec_clock x))in *.
assert(At:reached create_body en setter x0)by exact Inside.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
pose proof(fee_then_install en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(install_high en cc x0 child _ Fee Gl High)as(Safe & Wd).
assert(Pass:preserves_reservations en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(reserved_tables_across_fresh_region en x0 bs tx msg fence first _ _ Q0 Q0
(fun _ _ I=>or_introl I) Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct Saved as(key0 & wide & Slot & Tables & Query).
destruct(Placement key0 Slot)as(Ak & Lk).
pose proof(owned_created_key en bs tx msg fence first wide key0 Tables Ak Lk Query)as Held.
assert(MsgSame:gas_cell x0 msg 32=gas_cell en msg 32).
{ destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].


unfold gas_cell;apply W0;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
pose proof(bundle_heap_frame cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(payment_runtime_frame en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:creation_journal_names x0 log)by exact(creation_journal_reached create_body en _ x0 log (proj1 Me) ltac:(split;reflexivity) At Jn).

refine(MarkAccessAny.set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X
D Base U P Rd (reached_trans _ _ _ _ _ _ Rf At) BL LT Work Jx (created_key_keep en x0 bs tx msg fence first key Pass Held) Code Len Addr Lx (late_reached _ _ _ _ _ Late At) Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(reached_trans _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End QdOy.

Module QdOz.
 
Import Qcx QhY.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8Q QbP Qjw QaDa Qas QY QT QU QaaD Qd5 QIt Qay7 Qaku Qhx Qap Qak QaE QaL QQ Qcz QcZ Qbi Qab Qai QacU QlH QJ QaRY QaZu QuX QLx QaFZ QarC Qrl QUO Qyk QgP Qaa QN Qha QG Qaz Qdp.
Import QMW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QFN.
Import Qbhq Qqe.
Import QbKn Q49 QaRd QKy Qa6v Qa7.
Import QbUF QaSe QbFO QbPb QaoM Qq6 Qrg Qt4 QC1 QOX QeP QBb Qdg Qai Qdx Qav Qa0 QbH Qbb Qan.
Import QbUG Qb73 QcsT QbuE QaU3 QabS Qbx6 QxE QJ1 Qcl Qac Qah Qc9 QjK QcJ QcG QhX Qis ProtectedGlobal QY Qaq QdM QaK Qik QaqH.
Local Abbreviation finish:=(function_body guestFn_create_finish).
Lemma bind_child_finish (s:S) ls rt child msg:
code s=guest_table ->has_word s(strlit "child")child ->has_word s(strlit "msg")msg ->
QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]finish ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch Ms (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch,Ms in V;injection V as <-.
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <-;reflexivity|discriminate L].
Qed.
Import Qaws QdOy.
Theorem priced_root_deposit input ctxt s0 k d (s x:S) q args b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start initialized_attempt_tail d ->
reached initialized_attempt_tail d creation_child_tail s ->
lreach creation_child_tail s q x ->calls_here q(strlit "create_finish")args ->
QJ.entry_call x(strlit "create_finish")args b ls rt ->
finish_inputs (more_clock 2 s) ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros D start U P Init Path L H E (child & msg & bo & arr & pl & rows & n & bs & ws & tx & log & buf & dir & floor & fence & first & packet & stop & wide &
Ch & Ms & Fr & Geo & J & Owned & Room & Data & Place).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Init Path))as Map.
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(QbuE.finish_tail s child msg Map Ch Ms q x args Visit H)as(-> & Cu & Mu & Ex).
pose proof(path_mapped _ _ _ _ Map Visit)as Mx.
pose proof(QaqH.named_body x _ _ b ls rt finish Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Path(QdM.entry_reached _ _ _ _ _ _ _ _ _ Visit H E))as Route.
assert(Act:active_child en child).
{ change(active_child(state_frame x)child);rewrite Ex;unfold active_child.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord child)s))(strlit "ev")=Some(ValWord child)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Je:creation_journal_names en log).
{ pose proof(creation_journal_reached creation_child_tail s finish en log (proj1 Map) ltac:(vm_compute;split;reflexivity) (QdM.entry_reached _ _ _ _ _ _ _ _ _ Visit H E) J)as Je;exact Je. }
destruct(finish_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide (more_clock 2 s) en child Map Geo Owned Room Ex Data)
as((Links & world & kb & X & Old) & _ & Key).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first world kb X en Old)as(stamp & Pin).
pose proof Old as(_ & item & address & L0 & (_ & (hp & _ & _ & _ & _ & (Ws & _)) & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ d _ en C (proj2 ws_pointer_after_init) Route))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k d D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Geo as(BL & Lb & Ba & Atx & _).
refine(root_finish_destroys stamp input ctxt s0 k d 0 en child bs pl rows n bo arr tx log buf msg fence first world kb X
D (declaration_base _ _ _ D) U P Init Route BL ltac:(lia) Work Je
(conj(bind_child_finish x _ _ _ _ (proj1 Mx) Cu Mu E)(finish_bound_message x _ _ _ _ _ (proj1 Mx) Cu Mu E)) Act Fr Links Key _ (fun _ _ _=>N.le_0_l _) Pin).
exact(creation_placement_keep (more_clock 2 s) en msg ltac:(unfold gas_cell;now rewrite(f_equal (@memory _ _) Ex:memory en=memory s)) Place).
Qed.
End QdOz.

Module QdOA.
 
Import Qcx QhY.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8Q QbP Qjw QaDa Qas QY QT QU QaaD Qd5 QIt Qay7 Qaku Qhx Qap Qak QaE QaL QQ Qcz QcZ Qbi Qab Qai QacU QlH QJ QaRY QaZu QuX QLx QaFZ QarC Qrl QUO Qyk QgP Qaa QN Qha QG Qaz Qdp.
Import QMW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QFN QxE.
Import Qbhq Qqe.
Import QbKn Q49 QaRd QKy Qa6v Qa7.
Import QbUF QaSe QbFO QbPb QaoM Qq6 Qrg Qt4 QC1 QOX QeP QBb Qdg Qai Qdx Qav Qa0 QbH Qbb Qan.
Import Qc6f Qb73 QbUG Qa7G QaS9.
Import Qb8T QdOz.
Theorem covered_creation_finish:marked_writer creation_body(strlit "create_finish").
Proof.
unfold marked_writer.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k ((D & M0 & Sites0 & _) & Facts & Meter & _) c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+2) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
destruct(checked_pair_order (set_clock k s0) M0 B(live_saved_pairs_sound _ (proj1 M0) Sites0))as(U0 & P0).
destruct(precreate_back _ _ M0 Root)as(m & site & sc0 & els & en & u & ls & sh & val & mid & _ & _ & Rsc & _ & _ & _ & CE & _ & Steps & Pick & _ & _ & _ & _ & _ & DC & _).
destruct(wrapper_after_attempt_init _ _ (proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Pick) DC)))as Route.
destruct(tail_location c x q args L H)as(post & FromC & InTail).
pose proof(reached_trans _ _ _ _ _ _ Root FromC)as Visit.
pose proof(metered_finish_inputs input ctxt s0 (k+2) 0 (more_clock 2 post) D Meter U1 P1 (more_reached 2 _ _ _ _ Visit)
ltac:(change(2<=clock post+2);lia))as Data.
exact(priced_root_deposit input ctxt s0 k st post x q args b ll rt D U0 P0 Init (reached_trans _ _ _ _ _ _ Route FromC) InTail H E Data e R).
Qed.
Local Abbreviation tx:=(function_body guestFn_process_transaction).
End QdOA.

Module QcKZ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx QbZ QbB.
Import QaGb.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qax Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q8p Qc8 Qa2v.
Import QaSe Qaws QaxA QakG Qav4.
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Definition outside_price (start:S) p (s:S):=cheap_destroys p s.
Definition outside_body (start:S) p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Lemma marked_driver:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)driver).
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_facts all_marked)).
intros input ctxt s0 k ((M & _) & A) s Root e Way.
destruct(driver_path _ _ _ _ Root Way)as[E|[E|[E|[E|(h & H & R)]]]];try discriminate E.
intros r t n Ev NT W;exact(A h H e r t n R (path_mapped _ _ _ _ (path_mapped _ _ _ _ M H) R) Ev NT W).
Qed.
Definition route_price (start:S) p (s:S) f:=forall q x args b ls rt,
lreach p s q x ->calls_here q f args ->QJ.entry_call x f args b ls rt ->
outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:destroy_mark clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names: mapped s ->routes p names=true ->
(forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(first_called_scope _ _ _ _ Visit)as[L|(q & x & f & args & b & ls & rt & L & H & E & Rest)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(excluded_body _ _ harmless_closed x f args b ls rt C E A)as Ex.
pose proof(excluded_reach _ _ harmless_closed b (set_locals ls(dec_clock x)) _ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:
mapped start ->reached QG.entry_call start p s ->
(exists ps sh,FLOOKUP guest_table f=Some(ps,(b,sh))) ->
outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(reached_trans _ _ _ _ _ _ R(lreach_reached _ _ _ _ L))as A.
pose proof(QaqH.named_body x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _ (QdM.entry_reached _ _ _ _ _ _ _ _ _ A H E)).
Qed.


Lemma route_depth0_prepare start:mapped start ->
outside_body start(function_body guestFn_set_delegation) ->
outside_body start(function_body guestFn_depth0_prepare).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_depth0_prepare) s [strlit "set_delegation"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "set_delegation") (function_body guestFn_set_delegation) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
Lemma route_frame_prologue start:mapped start ->
outside_writer start(function_body guestFn_frame_prologue)(strlit "move_ether") ->
outside_body start(function_body guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_frame_prologue) s [strlit "move_ether"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->
outside_body start(function_body guestFn_frame_prologue) ->
outside_body start(function_body guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_frame_start) s [strlit "frame_prologue"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "frame_prologue") (function_body guestFn_frame_prologue) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
Lemma route_process_message start:mapped start ->outside_body start driver ->
outside_body start(function_body guestFn_frame_start) ->
outside_body start(function_body guestFn_depth0_prepare) ->
outside_body start(function_body guestFn_process_message).
Proof.
intros M Driver H1 H2 s R.
refine(outside_routes start (function_body guestFn_process_message) s [strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "run_frames") (function_body guestFn_run_frames) M R ltac:(vm_compute;do 2 eexists;reflexivity) Driver).
- exact(delegate_body _ _ _ (strlit "frame_start") (function_body guestFn_frame_start) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(delegate_body _ _ _ (strlit "depth0_prepare") (function_body guestFn_depth0_prepare) M R ltac:(vm_compute;do 2 eexists;reflexivity) H2).
Qed.
Lemma route_process_create_message start:mapped start ->
outside_writer start(function_body guestFn_process_create_message)(strlit "create_finish") ->
outside_body start(function_body guestFn_process_message) ->
outside_writer start(function_body guestFn_process_create_message)(strlit "increment_nonce") ->
outside_writer start(function_body guestFn_process_create_message)(strlit "destroy_storage") ->
outside_body start(function_body guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start (function_body guestFn_process_create_message) s [strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _ (strlit "process_message") (function_body guestFn_process_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->
outside_body start(function_body guestFn_process_create_message) ->
outside_body start(function_body guestFn_process_message) ->
outside_body start(function_body guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start (function_body guestFn_process_message_call) s [strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "process_create_message") (function_body guestFn_process_create_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
- exact(delegate_body _ _ _ (strlit "process_message") (function_body guestFn_process_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
Qed.
Lemma route_process_transaction start:mapped start ->
outside_writer start(function_body guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->
outside_body start(function_body guestFn_process_message_call) ->
outside_writer start(function_body guestFn_process_transaction)(strlit "increment_nonce") ->
outside_writer start(function_body guestFn_process_transaction)(strlit "create_ether") ->
outside_writer start(function_body guestFn_process_transaction)(strlit "set_account_balance") ->
outside_body start(function_body guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start (function_body guestFn_process_transaction) s [strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _ (strlit "process_message_call") (function_body guestFn_process_message_call) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->
outside_body start(function_body guestFn_process_message_call) ->
outside_body start(function_body guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_process_unchecked_system_transaction) s [strlit "process_message_call"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "process_message_call") (function_body guestFn_process_message_call) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
End QcKZ.

Module QdOB.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx QbZ QbB.
Import QaGb.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qax Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhb Qa2v.
Import Qbms Qbmt QaSe QbfO Qa7G Qcn.
Local Abbreviation prologue:=(function_body guestFn_frame_prologue).
Import Qaws QcKZ.
Lemma child_price (start s:S):mapped start ->outside_body start driver ->
reached QG.entry_call start start_frame_call s ->
outside_price start start_frame_call s.
Proof.
intros M Driver R e At.
destruct(through_calls _ _ _ (proj1 child_paths) _ _ _ _ (proj1 M) (proj2 child_paths) R ltac:(vm_compute;reflexivity))
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
unfold named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QaqH.named_body x _ args b ls rt driver (path_mapped _ _ _ _ M Ac) En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(Driver _ (QdM.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En) e (reached_trans _ _ _ _ _ _ Inside At)).
Qed.
Definition root_move(start:S):=forall x en,
reached QG.entry_call start process_launch_tail x ->
reached QG.entry_call start prologue en ->
state_frame en=state_frame x ->clock en+2<=clock x ->
route_price start prologue en(strlit "move_ether").
Theorem move_of_root start:mapped start ->outside_body start driver ->root_move start ->outside_writer start prologue(strlit "move_ether").
Proof.
intros M Driver Root en Visit q u args b ls rt L H E e R.
destruct(prologue_start_reached start en (proj1 M) Visit)as(st & At & Eq & T & From).
destruct(frame_start_caller_reached start st (proj1 M) At)as(x & Ex & Tx & [Launch|(Child & Into)]).
- exact(Root x en Launch Visit (eq_trans Eq Ex)ltac:(lia) q u args b ls rt L H E e R).
- pose proof(QdM.entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L) H E)as Call.
exact(child_price start x M Driver Child e (reached_trans _ _ _ _ _ _ Into(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _ Call R)))).
Qed.
End QdOB.

Module QdOC.
 
Import Qcx QhY.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8Q QbP Qjw QaDa Qas QY QT QU QaaD Qd5 QIt Qay7 Qaku Qhx Qap Qak QaE QaL QQ Qcz QcZ Qbi Qab Qai QacU QlH QJ QaRY QaZu QuX QLx QaFZ QarC Qrl QUO Qyk QgP Qaa QN Qha QG Qaz Qdp.
Import QMW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QFN.
Import Qbhq Qqe.
Import QbKn Q49 QaRd QKy Qa6v Qa7.
Import QbUF QaSe QbFO QbPb QaoM Qq6 Qrg Qt4 QC1 QOX QeP QBb Qdg Qai Qdx Qav Qa0 QbH Qbb Qan.
Import QbUG Qb73 QcsT QbuE QaU3 QabS Qbx6 QxE QJ1 Qcl Qac Qah Qc9 QjK QcJ QcG QhX Qis ProtectedGlobal QY Qaq QdM QaK Qik QaqH.
Import Qchv QaOH QaC9 QaV QKm Qbr QxN QaEx QacD Qam QkX Qc6k QcsV Qa7G QaS9 QbfO.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Qaws Qbci.
Theorem prepared_priced:
covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call (set_clock k s0) move en ->
forall msg src dst,prepared_transfer en msg ->
gas_cell en msg 16=panSem.Word src ->gas_cell en msg 32=panSem.Word dst ->
has_word en(strlit "sender")src ->has_word en(strlit "recipient")dst ->cheap_destroys move en).
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_setup covered_facts)).
intros input ctxt s0 k (D & M & Sites & _) en Pro msg src dst
(bs & pl & rows & n & bo & arr & tx & log & buf & fence & first & sender & recipient &
(ws & kb & X & Old) & BL & LT & Live & J & From & To & SR & RR) A B Snd Rcp.
unfold start_setup in D.
rewrite A in From;injection From as <-.
rewrite B in To;injection To as <-.
destruct(checked_pair_order (set_clock k s0) M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & d & Q & Init & Route).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof Old as(_ & ? & ? & L0 & (_ & (hp & _ & _ & _ & _ & (Ws & _)) & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ d _ en C (proj2 ws_pointer_after_init) Route))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k d D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct Old as(_ & item & address & inner & Placed & _ & JGap & _ & Rows & Sep).
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(attempt_table_bounds input ctxt s0 k d move en bs pl rows n bo arr tx log _ msg fence first D Init Route (proj1 Live) J)as(High & Order & Buf & _ & _ & Cap).
pose proof(proj1 Live)as(? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & BG & _).
destruct(initialized_storage_key_table input ctxt s0 k d D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ d _ en C (proj2 block_pointer_after_init) Route)),B' in BG;injection BG as ->.
exact(MarkBuilderWalkTransfer.transfer_destroys_any input ctxt s0 k ws item inner en 0 buf address (w2n tx) kb bs pl rows n bo arr tx log msg fence first src dst
D Pro Work Gap High (conj Rows Placed) Live U P (fun _ _ _=>N.le_0_l _) Sponge Snd Rcp SR RR Order Buf BL LT J Cap).
Qed.
End QdOC.

Module QdOD.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx QbZ QbB.
Import QaGb.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qax Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhb Qa2v.
Import Qbms Qbmt QaSe QbfO Qa7G Qcn.
Local Abbreviation prologue:=(function_body guestFn_frame_prologue).
Import Qchv Qc6i Qc6j QcsV Qa2e Qy2 Qty Qbz QbI7 QXm Qbg Qac Qav QbKm QC1 Qt4 QcsR QY Qdx QeP Qdg QU.
Import finite_map.
Local Abbreviation move:=(function_body guestFn_move_ether).
Definition prepared_move (en:S):=exists msg src dst,prepared_transfer en msg /\
gas_cell en msg 16=panSem.Word src /\gas_cell en msg 32=panSem.Word dst /\
has_word en(strlit "sender")src /\has_word en(strlit "recipient")dst.
Import QdOB Qaws Qb8T QdOC QcKZ.
Theorem move_of_prepared:
covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call (set_clock k s0) move en ->prepared_move en ->cheap_destroys move en) ->
covered_starts(fun _ _ s0 k=>root_move(set_clock k s0)).
Proof.
intro Cheap.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts)covered_histories) Cheap)).
intros input ctxt s0 k (((D & Facts) & Meter & _) & Pay) x en Rx Ren Eq Time q u args b ls rt L H E e R.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _).

destruct(Inside (N.le_0_l _))as((_ & (Sys & Tx & Res & _) & _) & Setters & Auth & _).
destruct(prepared_message_root_exited input ctxt s0 k x 0 D U P Setters (proj1 Auth) (N.le_0_l _) Rx)as(ev & rec & Root & Gap & _ & Fr & Floor).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ L))as T.
pose proof E as(? & _ & _ & Ne).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
destruct(launch_transfer_direct input ctxt s0 k 1 x en ev rec D U2 P2 Sys Tx Res (setter_tables_next _ _ (setter_tables_next _ _ Setters))
(completed_authorizations_up _ 0 2 ltac:(lia) Auth) ltac:(lia) Rx Ren Eq Root Fr Floor Gap)as(msg & Link & Msg).
pose proof(path_mapped _ _ _ _ M Ren)as Men.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal (@globals 64 _) Eq:globals en=globals x);exact(proj1 Root)).
pose proof(scalar_frame_access en ev 112 Men Fr ltac:(lia) eq_refl)as Dom.
destruct Msg as[Zero|Prep];[exfalso;exact(move_flag en u ev msg q args Active Dom Link Zero L H)|].
pose proof Prep as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & src & dst & _ & _ & _ & _ & _ & From & To & _).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(returning_transfer_fields en u q args b ls rt ev msg src dst Men Visit H Active Dom Link From To E)as(-> & Sender & Recipient).
pose proof(QdM.entry_reached _ _ _ _ _ _ _ _ _ Visit H E)as At.
pose proof(prologue_move_memory en u q args (proj1 Men) Visit H)as Data.
set(st:=set_locals ls(dec_clock u)).
assert(Mem:memory st=memory en)by exact(f_equal fst Data).
refine(Pay st (reached_trans _ _ _ _ _ _ Ren At) _ e R).
exists msg,src,dst;refine(conj (transfer_copy en st msg (f_equal snd Data) (eq_trans(proj2(path_mapped _ _ _ _ Men At))(eq_sym(proj2 Men)))
(reached_byte_order _ _ _ _ At) (fun a _=>f_equal(fun m=>m a)Mem) Prep) _).
unfold gas_cell in From,To|-*;rewrite Mem;auto.
Qed.


Theorem marked_move:marked_writer (function_body guestFn_frame_prologue)(strlit "move_ether").
Proof.
assert(V:covered_starts(fun _ _ s0 k=>root_move(set_clock k s0))).
{ refine(move_of_prepared _). refine(covered_map _ _ _ prepared_priced).
intros input ctxt s0 k Paid en Visit (msg & src & dst & Prep & From & To & A & B).
exact(Paid en Visit msg src dst Prep From To A B). }
refine(covered_map _ _ _ (covered_both _ _ covered_facts (covered_both _ _ marked_driver V))).
intros input ctxt s0 k ((M & _) & Driver & R);exact(move_of_root _ M Driver R).
Qed.
End QdOD.

Module QcK0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx QbZ QbB.
Import QaGb.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qax Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q8p Qc8 Qa2v.
Import QNK QU QaSe QbPa QaR Qd2 Qoj Qbrx QaRX.
Import QbKm Qc6d Qc6e.
Import Qb8T QdOu QdOw QdOx QdOA QdOD QcKO QbPl QcKZ.
Local Abbreviation tx:=(function_body guestFn_process_transaction).
Theorem marked_transactions:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)tx).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(function_body guestFn_depth0_prepare))).
{ refine(covered_map _ _ _ (covered_both _ _ covered_facts sign_marked)).
intros input ctxt s0 k ((M & _) & A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Way) Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(function_body guestFn_process_message_call))).
{ refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ covered_facts marked_driver)
(covered_both _ _ marked_move(covered_both _ _ covered_creation_finish(covered_both _ _ Depth
(covered_both _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k (((M & _) & Driver) & V & F & D & N & C).
pose proof(route_process_message _ M Driver (route_frame_start _ M(route_frame_prologue _ M V)) D)as P.
exact(route_process_message_call _ M (route_process_create_message _ M F P N C) P). }
refine(covered_map _ _ _ (covered_both _ _ covered_facts(covered_both _ _ Call
(covered_both _ _ live_writer(covered_both _ _ (marked_sender_edit false)(covered_both _ _ marked_credit (marked_sender_edit true))))))).
intros input ctxt s0 k ((M & _) & P & C & N & E & B);exact(route_process_transaction _ M C P N E B).
Qed.
End QcK0.

Module Qct7.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Import Qa9 QGU Qat QZ Qau Qaq QaB Qdk Qaj QaC QaI.
Import QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QgE QpE.
Import QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import QmZ.
Import QiR Qaa QbQ Qba.
Import QBs.
Import Qsz.
Import QaN QNB QgH Qq2 QbO QFu QmC QrD Qfm QaT QhS QbA QfP Qug.
Import QcE QaF QN QT QU QQ.
Import Qbf QJ Q1s QIu QbW.
Import QtR QLO Qayt Q4m Qamc QW9 QamE Qaoe Qaof Qaq6 QUS.
Import Qacq QE9 Qq6 Qrg Qvt.
Import QaYs QayV Q1q Qa1d QaR7.
Import QYr Qgw QdD Q19 QaZM QasI QbO0 QbaA QaM1 QbjJ QaI9 Qb0F QrV Qxh Qg3 Qarw Q4n QaoN Qvr QKe.
Import Qcip Qciq QaKV Qaqq.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qb1z QaxA Qaws.
Definition marked_seed:= (strlit "destroy_storage",marked_price)::signed_list.
Definition marked_plan:=List.map strlit ["destroy_account";"modify_state_commit";"clear_account_preserving_balance";"create_ether";"increment_nonce";"move_ether";"set_account_balance";"set_code";"create_finish";"frame_prologue";"frame_start"].
Definition marked_list:=Eval vm_compute in List.fold_left signing_step marked_plan marked_seed.
Lemma marked_checked:List.fold_left signing_step marked_plan marked_seed=marked_list.
Proof. vm_cast_no_check(eq_refl marked_list). Qed.
Theorem marked_list_ok {F:Type} (root:prog 64)(start:state 64 F):
cheap_destroys root start -> List.Forall (given_on root start) message_list ->
List.Forall (given_on root start) marked_list.
Proof.
intros A G;rewrite <-marked_checked.
apply (fold_property signing_step (List.Forall (given_on root start)) (signing_step_ok root start) marked_plan marked_seed).
constructor;[|exact(signed_list_ok root start G)].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
intros u o v h R _;exact(A u R o v h).
Qed.
Eval vm_compute in List.map snd (List.firstn 12 marked_list).
End Qct7.

Module Qcis.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Import Qa9 QGU Qat QZ Qau Qaq QaB Qdk Qaj QaC QaI.
Import QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QgE QpE.
Import QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import QmZ.
Import QiR Qaa QbQ Qba.
Import QBs.
Import Qsz.
Import QaN QNB QgH Qq2 QbO QFu QmC QrD Qfm QaT QhS QbA QfP Qug.
Import QcE QaF QN QT QU QQ.
Import Qbf QJ Q1s QIu QbW.
Import QtR QLO Qayt Q4m Qamc QW9 QamE Qaoe Qaof Qaq6 QUS.
Import Qacq QE9 Qq6 Qrg Qvt.
Import QaYs QayV Q1q Qa1d QaR7.
Import QYr Qgw QdD Q19 QaZM QasI QbO0 QbaA QaM1 QbjJ QaI9 Qb0F QrV Qxh Qg3 Qarw Q4n QaoN Qvr QKe.
Import Qcip Qciq QaKV Qaqq.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qb1z QaxA Qaws.
Import Qct7 QPa.
Definition rescue_plan:=List.map strlit ["refill_frame_state_gas";"frame_halt";"frame_exception";"frame_start"].
Definition revised_list:=Eval vm_compute in List.fold_left signing_step rescue_plan marked_list.
Lemma rescue_checked:List.fold_left signing_step rescue_plan marked_list=revised_list.
Proof. vm_cast_no_check(eq_refl revised_list). Qed.
Definition start_body:=function_body guestFn_frame_start.
Eval vm_compute in List.map (fun x=>full_over revised_list (strlit x)) ["frame_prologue";"frame_start";"frame_exception";"frame_halt";"refill_frame_state_gas"].
Theorem revised_list_ok {F:Type} (root:prog 64)(start:state 64 F):
cheap_destroys root start -> List.Forall (given_on root start) message_list ->
List.Forall (given_on root start) revised_list.
Proof.
intros A G;pose proof(marked_list_ok root start A G)as L.
rewrite <-rescue_checked.
exact(fold_property signing_step (List.Forall (given_on root start)) (signing_step_ok root start) rescue_plan marked_list L).
Qed.
End Qcis.

Module Qc8W.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaZZ Qjk QjP QaL QaM QaB QJ Qiw QOM QdQ QU QjL QgS QN.
Import Ast.
Import QT QaU Qau QaM Qcy Q0x Qcp Qdf Qat QsG.
Import list.
Import Q6o Qaj QacK.
Import Q4p Qae6 QaZ Qe2 QZ.
Import QaBN QaI QhD QbA.
Import Qba QaJT Qmd.
Import Qbvh.
Import QQ QbCw Qbvi Qaf Qjc Qg6 QaF QaN.
Import finite_map.
Import QN QT Qjk QgS QjP QaJT QaCT QdQ QU Qfz Qajj QOZ QQ QJ QaF.
Import Qiw QaC QaI QaZ Qae6 QacK Qau QaM Qe2.
Import QaBN Qai9.
Import QaGR QaTp Qmc Qag QOM QaB QjL.
Import QbcD Qa1p QvL QVh.
Import QbaV Qa6G.
Import QbmO Qbkd QbmP Qbke QbmQ Qbkf Qa7M QbmR Qac Qhi Qg6 Qjc QaN QbA.
Import FunctionalExtensionality.
Import QbGx QbGy QbGz.
Import Qgr Qk4 Qa6H.
Import Qbvp QaPE.
Import QbGw QbGA QbaW Qbvj QaSn QG.
Import QcE.
Import QLI Q0T QhF QdD QcsI QbQ QgH QaN.
Import extra.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QcM QU QaUc Qayq Qtv QXj Qaob Qchh QatS QbE.
Local Abbreviation prefix_scan_guard:=(Cmp asm.Less (Var Local(strlit "i")) (Var Local(strlit "n"))).
Definition prefix_round:=Eval vm_compute in match normal_quote (fun _=>None) budget_body with Some n=>n|None=>0 end.
Lemma prefix_round_checked:normal_quote (fun _=>None) budget_body=Some prefix_round.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_round_work {F}:@fine_budget F statement_steps budget_body prefix_round.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact prefix_round_checked]. Qed.
Lemma prefix_no_continue {F}(s t:state 64 F):evaluate(budget_body,s)<>(Some panSem.Continue,t).
Proof. intro E;pose proof(byte_flow_sound budget_body eq_refl s t _ E)as B;contradiction. Qed.
Lemma prefix_step {F} (s u:state 64 F) i:has_word s(strlit "i")i ->evaluate(budget_body,s)=(None,u) ->has_word u(strlit "i")(i+n2w 1)%w.
Proof. intros H E;pose proof(framed_stride_sound (strlit "i") budget_body 1 eq_refl s i H)as A;rewrite E in A;exact A. Qed.
Import Qhx.
Definition short_left {F} bound (s:state 64 F) (m:N):=mapped s /\exists i n,has_word s(strlit "i")i /\has_word s(strlit "n")n /\w2n n<=bound /\w2n i<=w2n n /\m=w2n n-w2n i.
Lemma prefix_scan_work {F} bound (s:state 64 F) n:mapped s ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")n ->w2n n<=bound ->bound<=4294967296 ->
Qfz.work_at s (While prefix_scan_guard budget_body) (4+(4+prefix_round)*bound).
Proof.
intros M I0 N0 B Sm r t k E NT W.
assert(S0:short_left bound s (w2n n-w2n(n2w 0:word 64))) by(split;[exact M|exists(n2w 0),n;change(w2n(n2w 0:word 64)) with 0;repeat split;auto;lia]).
refine(N.le_trans _ _ _ (ranked_fine_work statement_steps prefix_scan_guard budget_body (short_left bound) prefix_round _ _ _ _ _ S0 E NT k W) _).
- intros a m v res u (Ma & i & x & Ai & An & Bx & Ix & ->) G Nz Pos Run Ok.
pose proof(eval_cmp_less a (Var Local(strlit "i")) (Var Local(strlit "n")) i x Ai An)as D.
pose proof(small_lt_warm (w2n i)(w2n x) ltac:(lia) ltac:(lia))as L.
rewrite !n2w_w2n in L;rewrite L in D;rewrite D in G.
destruct(N.ltb_spec(w2n i)(w2n x))as[Less|Bad];[|injection G as <-;contradiction Nz;reflexivity].
split;[intros j J;exact(prefix_round_work (dec_clock a) res u j (Ma:mapped(dec_clock a)) Run Ok J)|].
destruct res as[o|];[destruct o;try lia;exfalso;exact(prefix_no_continue _ _ Run)|].
assert(Succ:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt x);unfold word_add;change(w2n(n2w 1:word 64)) with 1;rewrite w2n_n2w;apply N.mod_small;lia. }
exists(w2n x-w2n(i+n2w 1)%w);split;[rewrite Succ;lia|split;[exact(mapped_preserved _ _ _ _ Run (Ma:mapped(dec_clock a)))|]].
exists(i+n2w 1)%w,x;split;[exact(prefix_step (dec_clock a) u i Ai Run)|split;[|repeat split;lia]].
unfold has_word;rewrite(framed_sound (strlit "n") budget_body eq_refl (dec_clock a) u _ Run I);exact An.
- change(statement_steps(While prefix_scan_guard budget_body)) with 4;change(w2n(n2w 0:word 64)) with 0;nia.
Qed.

Lemma dec_at {F} k sh e q (s:state 64 F) n:(forall v,eval s e=Some v ->Qfz.work_at (set_var k v s) q n) ->Qfz.work_at s (Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(fine_decl_at k sh e q s t r j n (fun v V u o h=>H v V o u h) E Nt W). Qed.
Definition bound_charge:N:=200000000000.
Theorem cost_bound {F}(s:state 64 F) logs:mapped s ->has_word s(strlit "logs")logs ->log_count_at s logs<=4294967296 ->
Qfz.work_at s (function_body guestFn_logs_encoded_bound) bound_charge.
Proof.
intros M L Small r t k E NT W.
eapply N.le_trans;[refine(dec_at _ _ _ _ s _ _ r t k E NT W)|].
- intros n Nread.
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w 8) L)(QbE.loaded_word _ _) Nread)as NE.
change(n=ValWord(load_table(memory s)logs 8))in NE;subst n.
eapply dec_at;intros p P.
eapply dec_at;intros total T.
eapply dec_at;intros i I0;injection I0 as <-.
refine(seq_work_after _ _ _ _ 5 _ _).
+ refine(prefix_scan_work 4294967296 _ (load_table(memory s)logs 8) _ _ _ Small (N.le_refl _)).
* exact M.
* unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ intros w _ a b j _ _ J;rewrite source_work_unfold in J;cbn [work_layer] in J;injection J as <-;vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
Lemma live_bound_call {F} key sh f args tail a b (s:state 64 F) vs:
extra.OPT_MMAP(eval s)args=Some vs ->
(forall p ls rt,clock s<>0 ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->
Qfz.work_at (set_locals ls(dec_clock s)) p a /\
forall v u,evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->Qfz.work_at (set_locals(locals s|+(key,v))u) tail b) ->
Qfz.work_at s (DecCall key sh f args tail) (statement_steps(DecCall key sh f args tail)+(a+b)).
Proof.
intros A Call r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite A in E,W;destruct(lookup_code(code s)f vs) as[[p[ls rt]]|];[|injection W as <-;lia].
destruct(clock s=?0)eqn:C;[injection W as <-;lia|]. apply N.eqb_neq in C;destruct(Call p ls rt C eq_refl)as[Paid Cont].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s))) as [res u] eqn:R.
assert(ok:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps p (set_locals ls(dec_clock s))) as [j J];rewrite J in W.
pose proof(Paid res u j R ok J) as body_bound.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry] =>
destruct (source_work_total statement_steps tail entry) as [z H];rewrite H in W;
destruct (evaluate(tail,entry)) as [o final] eqn:T;injection E as <- _;
pose proof (Cont _ _ eq_refl o final z T good H) end.
injection W as <-;lia.
Qed.
End Qc8W.

Module QdOE.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QEw QaN QaF QfZ Qay Qdv Qcd QaiS QU5 QXv QbA QGW QS6 Qa0 Qbm QaiH Q9X Qcj QcR Qb3 QpU QtE QEN Qms QdX QkJ QIj QRd QG3 QM5 QbN QdK Qbx Q0K Qcy QGp QS5 QTB Qfd Qcs QcH Qie QcA Qwo QqZ Qkr QaR Qcz QuQ QeX Qaq QU6 QmM QAr Qpb Qh5 Qdd QeO QyM QUW QrQ QbX QrY QlE QpC QcB Qs1 Qdi QiX QqT QLq Qka Qa2 QaD QaX QXn Qo0 QeC Qjr Qs9 QhZ QTu QJ9 Qzp QaA QtU Q7a QtY Qey QoR Qkc Q7I QlO QsH Qby Q2G QF9 QOv Qmf QoX Qj1 Qlg QnH QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qgn Qh4 Qr9 QrA QlR Qn0 Q7A QQL QOW QbG Quh Qkm QCB QbH Q8H Qb0 Qfe QBm Qzm Qxn QvQ QpF QQw Q8N QJT Qni QRk QM4 QOd QaAX Qa1C Q1T QaVt Qa0h Qqw QmA Qa1B QaHW Qat Qce QaG QbP QaC QfS QeY Qdj QcD Qba QaI Qbs Qch Qjd Qf3 QbJ Qga QfH QbZ Qem QHe QafX QaM QjM QiO Qio QeZ Qb6 Qbu Qbl Qt5 QeR QbC Qbo QbK Qao QhW QakP QtA QES Qo4 QaG7 QaX5 QK4 QkD Qaqu Qoo Qv9 Qa1K QJG QaMx Qfq Qaj QH8 QavN QaQP QaN9 Qaj2 QarC QdL QpL QbS ProtectedGlobal QaAo QvS Qbt Qx1 Qa2Q QaGT Qo9 QWS QyF QUa QjG Qh2 QjF QTS Qaks QaXu QaR4 QkL QbL QbV Qdh Q2g Qcx QkM QhU Q3O Qvb Q3D Qb7 QY Qah QZM Qap QaT QcP Qtl Qp3 QNF Qab QjS Qc9 QFH QFw Qam Qad QsN QcJ Qcc QYd QT1 Qew Qcb Qbb Qbr QjU QkX QZU Qhc QhX QjK QdW Qau Q5P Q5F Qdo QmB QhL QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qg0 Qae Qpa Q3P Qag Qik QE7 Qac QVV Qbj Qbq Qbc QHD Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70 Q4U Q1Q QbT QaY Qak8 QlG QadR Qim Qhq QVD QaQ Qh1 Qpm QqS QhY Qjm QapQ Qkf Qha Qgo QkF QZI Qagu Qars QabT QasG Qaq4.
Import QfO.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai QaL Qan QbY QaV Qax QaB QvP Qa5 QbB QiT QcI QcZ Qbi QcK Qck QyS Qbb7 QaH QaO Qdx QBb QMc Q2H.
Import Qaf Qda Qd8 QabE QcN QMG.
Import Basic HostMemory.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QOX QVO Qt4 QC1 QatH.
Import QbaB Qbcg.
Import Qc8P QcKG Qchn QaKV QKe QUS Q19 QdD Qxh QYr Qao.
Import QbY Qax Qbr QaV Qan Qaa QiT Qa5 QvP Qbu Qa3B.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(function_body guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Import Qcio Qc8W QaF Qayq Qati QvS Qbb7.
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match counted_quote (full_over receipt_table) 2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=statement_steps enc+(bound_charge+rest_price).
Lemma receipt_computed:counted_quote (full_over receipt_table) 2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en (function_body guestFn_logs_bloom)t ->Qfz.work_at t (function_body guestFn_logs_bloom) 56000000000000000000) ->
reached_budget enc en rest rest_price.
Proof.
intro Bloom;refine(reached_counted_quote enc en _ 2 (full_over_ok enc en receipt_table _) rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn [fst snd] in *.
- assert(E:p=function_body guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=function_body guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply everywhere_reached,enc_work.
Qed.

Lemma price_encoder {F}(en:state 64 F) logs safe:mapped en ->has_word en(strlit "logs")logs ->log_layout en logs safe ->
reached_budget enc en rest rest_price -> Qfz.work_at en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn [extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(live_bound_call (strlit "bound") One (strlit "logs_encoded_bound") _ rest bound_charge rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame en entry logs _ Rows ltac:(intros;reflexivity))as(Re & _).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(cost_bound entry logs M Le (proj1 Limits))|].
intros val u Run;destruct(logs_bound_return entry u logs val Le Limits Run)as(-> & _).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(mapped_preserved _ _ _ _ Run (M:mapped entry)).
Qed.
Theorem covered_receipt:covered_budget enc receipt_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (receipt_callers_all covered_facts covered_histories)));intros input ctxt s0 k (Facts & Callers).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en (proj1 M) At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
destruct(encoder_entry_heap caller out (path_mapped _ _ _ _ M Rc) Floor en Way)as(hp & H & Low & Hi).
destruct(Inputs I en Way hp H Hi)as(logs & L & Rows).
refine(price_encoder en logs _ Me L Rows (receipt_work en _) r t j E Ok W).
exact(receipt_bloom_bound caller en out (path_mapped _ _ _ _ M Rc) Floor Sponge Way (Inputs I en Way)).
Qed.


Print receipt_price.
End QdOE.

Module Qc8X.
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
Import Parameters SourceSemantics.
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import QNL Qaj Qci QaZ QbQ Qg8 QhD Qkv.
Import QKH QcE QaF Qgw QdD.
Import Qhi QaV QG QXj QSE Qc5I.
Definition ns_addr:exp 64:=Op Add [(Var Local (strlit "recs")); (Panop Mul [(Var Local (strlit "i")); (panLang.Const (n2w 24))]); (panLang.Const (n2w 16))].
Definition ns_row:prog 64:=(Dec (strlit "ns") One (panLang.Load One (Op Add [(Var Local (strlit "recs")); (Panop Mul [(Var Local (strlit "i")); (panLang.Const (n2w 24))]); (panLang.Const (n2w 16))]))
(Seq
(Assign Local (strlit "access_list_cost") (Op Add [(Var Local (strlit "access_list_cost")); (Op Sub [(panLang.Const (n2w 3000)); (panLang.Const (n2w 100))]); (Panop Mul [(Var Local (strlit "ns")); (Op Sub [(panLang.Const (n2w 2100)); (panLang.Const (n2w 100))])])]))
(Seq
(Assign Local (strlit "tokens_in_access_list") (Op Add [(Var Local (strlit "tokens_in_access_list")); (panLang.Const (n2w 80)); (Panop Mul [(Var Local (strlit "ns")); (panLang.Const (n2w 128))])]))
(Assign Local (strlit "i") (Op Add [(Var Local (strlit "i")); (panLang.Const (n2w 1))]))))).
Definition ns_loop:=While (Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "n"))) ns_row.
Lemma load_arg {F}(s:state 64 F) a v:eval s(panLang.Load One a)=Some v ->exists q,eval s a=Some(ValWord q).
Proof. cbn [eval is_wf_shape];destruct(eval s a)as[[[w]| |]|];try discriminate;intro;exists w;reflexivity. Qed.
Lemma row_values {F} (s t:state 64 F):
mapped s ->evaluate(ns_row,s)=(None,t) ->
exists data i,has_word s(strlit "recs")data /\ has_word s(strlit "i")(n2w i) /\ ordinaryDomain (data+n2w(i*24+16))%w.
Proof.
intros M;unfold ns_row;rewrite evaluate_eqn;cbn[evaluate_body].
fold ns_addr;destruct(eval s(panLang.Load One ns_addr))as[v|]eqn:L;[|discriminate].
intro E;clear E.
assert(A:exists q,eval s ns_addr=Some(ValWord q)).
{ exact(load_arg _ _ _ L). }
destruct A as(q & Q);pose proof(loaded_domain s _ _ _ (proj2 M) Q L) as D.
unfold ns_addr in Q;cbn[eval extra.OPT_MMAP]in Q.
destruct(FLOOKUP(locals s)(strlit "recs"))as[[[d]| |]|]eqn:R;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);split;[exact R|split;[rewrite n2w_w2n;exact I|]].
rewrite <-word_add_n2w,<-word_mul_n2w,n2w_w2n.
change(Some(ValWord(d+((w*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord q))in Q.
rewrite(proj1 WORD_ADD_0)in Q;injection Q as <-;exact D.
Qed.
Lemma addr_val {F} (s:state 64 F) data i:
has_word s(strlit "recs")data ->has_word s(strlit "i")(n2w i) ->
eval s ns_addr=Some(ValWord(data+n2w(i*24+16))%w).
Proof.
intros D I;unfold ns_addr;cbn [eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord(data+n2w(i*24+16))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Definition remaining {F}(s:state 64 F):N:=
match eval s ns_addr with Some (Val (panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):
mapped s ->evaluate(ns_row,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(row_values _ _ M Run)as(data & i & D & I & Dom).
apply ordinary_cell in Dom as(_ & Limit);change heapEnd with 33806089704 in Limit.
pose proof(framed_stride_sound (strlit "i") ns_row 1 eq_refl s _ I)as Nxt.
rewrite Run in Nxt;cbn[effect_post]in Nxt;rewrite word_add_n2w in Nxt.
assert(K:has_word t(strlit "recs")data).
{ unfold has_word;rewrite(framed_sound (strlit "recs") ns_row eq_refl s t None Run ltac:(vm_compute;auto));exact D. }
unfold remaining;rewrite(addr_val s _ _ D I),(addr_val t _ _ K Nxt).
replace ((i+1)*24+16) with (i*24+16+24) by lia.
rewrite <-word_add_n2w,WORD_ADD_ASSOC;cbn[ValWord].
rewrite frame_slot_offset by (change(dimword 64)with 18446744073709551616;lia). lia.
Qed.
Definition row_fee:=Eval vm_compute in match normal_quote (fun _=>None) ns_row with Some n=>n|None=>0 end.
Lemma ns_row_fee {F}:@fine_budget F statement_steps ns_row row_fee.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition ns_limit:N:= statement_steps ns_loop+(statement_steps ns_loop+row_fee)*33806089705.
Lemma ns_budget {F}:@fine_budget F statement_steps ns_loop ns_limit.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s ns_addr)as[[[a]| |]|];lia).
unfold ns_loop in Run,W.
refine(N.le_trans _ _ _ (ranked_fine_work statement_steps _ ns_row
(fun x n=>mapped x /\ n=remaining x) row_fee _ _ s r t (conj M eq_refl) Run NT k W) _).
- intros x n v o y (Mx & ->) G NZ Tick E Good.
split;[intros j J;exact(ns_row_fee (dec_clock x) o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x ns_addr)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(no_continue_checked ns_row eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances (dec_clock x) y Mx E)|].
exact(conj(mapped_preserved _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l; apply N.mul_le_mono_l; exact B.
Qed.
Definition ns_mark (p:prog 64):bool:=match p with While (Cmp asm.Lower _ (Var Local n)) (Dec x _ _ _)=>bool_decide(n=strlit "n" /\ x=strlit "ns")|_=>false end.
Lemma ns_origin:guest_sites ns_mark QG.entry_call=[ns_loop].
Proof. vm_compute;reflexivity. Qed.
Print ns_limit.
End Qc8X.

Module Qc8Y.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE Qxh QuK.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Import Q71 QaIo.
Import QapF QaUi QbjJ.
Definition token_price:N:=1000+100*domain_size.
Theorem token_work F:@fine_budget F statement_steps (function_body guestFn_count_tokens_in_data) token_price.
Proof.
refine(abstract_budget [] 40 _ [strlit "p";strlit "n"] _ (specs_nil) _).
intros vs w kx Sh Hx;destruct vs as [|a [|b [|? ?]]];try discriminate Sh;clear Sh.
destruct a as [[p]|?|? ?],b as [[n]|?|? ?].
all:unfold guestFn_count_tokens_in_data;walk;unfold token_price,domain_size in *;try solve[apply Hx;nums].
1:apply(open_loop (fun l _ a=>exists c z:word 64,l=[(strlit "i",ValWord c);(strlit "zeros",ValWord z);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=domain_span(w2n p)0(w2n c) /\a<=100+100*w2n c));
[eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;nums]|].
1:{ intros l w2 a (c & z & -> & Le & Co);pose proof(span_all (w2n p)(w2n c)(below_wrap p)(N.lt_le_incl _ _(below_wrap c)));unfold domain_size in *;reduce;split;[apply Hx;nums|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof (below_wrap n);lia))).
all:walk;try solve[apply Hx;nums].
all:assert(New:w2n c+1<=domain_span(w2n p)0(w2n c+1))by(apply byte_count;assumption).
all:eexists _,_;split;[reflexivity|rewrite E;nums]. }
all:stuck Hx.
Qed.
End Qc8Y.

Module Qct8.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Import Qa9 QGU Qat QZ Qau Qaq QaB Qdk Qaj QaC QaI.
Import QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QgE QpE.
Import QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import QmZ.
Import QiR Qaa QbQ Qba.
Import QBs.
Import Qsz.
Import QaN QNB QgH Qq2 QbO QFu QmC QrD Qfm QaT QhS QbA QfP Qug.
Import QcE QaF QN QT QU QQ.
Import Qbf QJ Q1s QIu QbW.
Import QtR QLO Qayt Q4m Qamc QW9 QamE Qaoe Qaof Qaq6 QUS.
Import Qacq QE9 Qq6 Qrg Qvt.
Import QaYs QayV Q1q Qa1d QaR7.
Import QYr Qgw QdD Q19 QaZM QasI QbO0 QbaA QaM1 QbjJ QaI9 Qb0F QrV Qxh Qg3 Qarw Q4n QaoN Qvr QKe.
Import Qcip Qciq QaKV Qaqq.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qb1z QaxA Qaws.
Import QG Qaa Qcis Qc8X Qc8Y QaYu QaRc.
Definition token_list:=(strlit "count_tokens_in_data",token_price)::revised_list.
Definition ns_prices:=[(ns_mark,ns_limit)].
Definition intrinsic_quote:=marked_quote ns_prices(full_over token_list)(function_body guestFn_calculate_intrinsic_cost).
Definition intrinsic_price:N:=Eval vm_compute in match intrinsic_quote with Some v=>v|None=>0 end.
Lemma intrinsic_checked:intrinsic_quote=Some intrinsic_price.
Proof. vm_cast_no_check(eq_refl(Some intrinsic_price)). Qed.
Definition intrinsic_list:=Eval vm_compute in signing_step ((strlit "calculate_intrinsic_cost",intrinsic_price)::token_list)(strlit "validate_transaction").
Lemma validated:signing_step ((strlit "calculate_intrinsic_cost",intrinsic_price)::token_list)(strlit "validate_transaction")=intrinsic_list.
Proof. vm_cast_no_check(eq_refl intrinsic_list). Qed.
Theorem intrinsic_ok {F:Type}(start:state 64 F) q x:
mapped start ->reached QG.entry_call start q x ->
List.Forall (given_on q x) revised_list ->List.Forall (given_on q x) intrinsic_list.
Proof.
intros M R G.
assert(T:List.Forall (given_on q x) token_list).
{ constructor;[|exact G]. intros ps p sh D;vm_compute in D;injection D as _ <- _.
exact(everywhere_reached _ _ _ _ (token_work F)). }
rewrite <-validated;apply signing_step_ok;constructor;[|exact T].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
refine(marked_quote_ok _ _ _ _ (full_over_ok _ _ token_list T) _ _ _ intrinsic_checked).
unfold ns_prices;constructor;[|constructor].
intros p H;refine(budget_inner _ _ _ _ R _ _ _).
exact(mark_priced start _ _ _ (proj1 M) ns_origin (everywhere_reached _ _ _ _ ns_budget) p H).
Qed.
Eval vm_compute in List.map snd(List.firstn 3 intrinsic_list).
End Qct8.

Module QdOF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QXj QaM Qbc Qa1b QboV Qa1c QYt QaV QbY QOY.
Import QaUk.
Open Scope N_scope.
 
Import QZH QcKQ.
Import QcKR QcKS.
Definition decoded_at_allocations (start:state 64 HostMemory.HostMemory):=forall u array,
reached QG.entry_call start address_array_allocation u ->0+1+1<=clock u ->heap_ptr_at u array ->decoded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations (set_clock (k+2) s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
set(start:=set_clock (k+2) s0) in *.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U0 & P0).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U P)as((_ & Facts) & _).
destruct(Facts (N.le_0_l _))as((Seeds & (_ & _ & Rest & _) & _) & _).
destruct(Runs 0 (N.le_0_l _) U P)as(Txs & _).
pose proof(system_returns_hold input ctxt s0 (k+2) (0+1) D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(decoded_count_at input ctxt s0 (k+2) (0+1) u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.

Definition slot_room:N:=4839567.
Definition address_limit:N:=7864300.
Definition row_counts (start:state 64 HostMemory.HostMemory):=
(forall m goal x,seq_anchored m goal array_mark address_array_allocation ->spine_slot m (strlit "nal") address_output_builder=true ->
m address_array_allocation=false ->
reached QG.entry_call start goal x ->exists n,has_word x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,seq_anchored m goal (binding_name "al_keys") after_listed_rows ->spine_slot m (strlit "nkeys") after_listed_rows=true ->goal<>after_listed_rows ->
reached QG.entry_call start goal x ->exists n,has_word x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts (set_clock k s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts (covered_both _ _ covered_rows covered_decoded)))).
intros input ctxt s0 k (D & Facts & Rows0 & Decoded).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(declaration_base _ _ _ D)as B.
set(start:=set_clock k s0) in *.
assert(Rows:forall u array,reached QG.entry_call start address_array_allocation u ->heap_ptr_at u array ->allocation_inputs u array).
{ intros u array Ru Hp;apply(more_states 2 start u array);refine(Rows0 (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) _ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(seq_anchor_path start x m goal _ _ Route M R)as(u & Ru & Path).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & Bottom & Fit).
assert(Ct:decoded_count u)by exact(Decoded (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) ltac:(change(0+1+1<=clock u+2);lia) H).
destruct Ct as(n & Nal & Small & Data).
pose proof(path_code _ _ (proj1 M) _ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold address_array_allocation in P0.
inversion P0;subst;[exfalso;unfold address_array_allocation in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ address_output_builder _|-_=>
assert(Edge:child_run address_array_allocation u address_output_builder (set_var (strlit "al_addrs") v (set_locals (locals u) mid)))
by(unfold address_array_allocation;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(address_array_reserved u _ array n Cu H Fit Nal Small Edge)as(_ & Room & Lim & _ & _ & Lu).
exists n;split.
+ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+ change(w2n heap_limit)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx & Floor & Wide & Field).
exact(decoded_rows_fit u tx array n Floor Wide Field H ltac:(lia)).
- intros m goal x Route Slot Off R;destruct(seq_anchor_path start x m goal _ _ Route M R)as(t & At & Path).
destruct(recover_route _ _ _ _ _ _ address_array_route (proj1 M) At)as(u & Ru & Way).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & _ & Fit).
pose proof(path_code _ _ (proj1 M) _ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n & be & key & Nal & Small & Be & Key & Hi & _ & Data).
assert(Count:exists c,has_word t(strlit "nkeys")(n2w c) /\c<=slot_limit).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(empty_reservation_count u t array Cu H Fit Nal Way)|unfold slot_limit;lia].
- destruct(Data ltac:(lia))as(tx & records & Tx & In & Slot216 & Wide).
exact(reservation_key_count u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In (or_intror(conj Wide Slot216)) Way). }
destruct Count as(c & Kc & Lc);exists c;split.
+ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path Slot);exact Kc.
+ destruct(transaction_permanent_floor start t after_listed_rows M B eq_refl At)as(keys & Pk & Low & High).
assert(W:w2n(n2w c:word 64)=c)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia]).
assert(Sm:52*w2n(n2w c:word 64)+8<dimword 64)by(rewrite W;unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia).
unfold slot_room;rewrite <- W.
inversion Path;subst;try contradiction.
lazymatch goal with Run:evaluate _=(Some(panSem.Return ?v),?mid) |- _ =>
refine(allocated_slot_limit t (set_var (strlit "al_keys") v (set_locals(locals t)mid)) keys _ Kc Sm (path_mapped _ _ _ _ M At) Pk Low High _)
end.
eapply continuation_run;eauto.
Qed.
 
Section Loops.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of warm_mark warm_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q warm_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of copy_mark copy_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q copy_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u slots_loop s ->q<>slots_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of slots_mark slots_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q slots_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start (entry_of warm_mark warm_loop) x ->exists n,has_word x (strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct warm_anchor as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start (entry_of copy_mark copy_loop) x ->exists n,has_word x (strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct copy_anchor as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start (entry_of slots_mark slots_loop) x ->exists n,has_word x (strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct slots_anchor as(A & B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:reached_budget QG.entry_call start warm_body row ->
reached_budget QG.entry_call start warm_loop (scan_cost (below (strlit "i") nal_next) warm_body row (address_limit+1)).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_warm)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold nal_next in *;cbn [eval OPT_MMAP] in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(local_after (strlit "nal") warm_body st u r w (proj1 loop_shapes) Way X Run)as K;cbn [eval] in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n & H & Le).
exists(n2w (n+1));split;[unfold nal_next;cbn [eval OPT_MMAP];pose proof(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)as K;cbn [eval] in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem copy_loop_work row:reached_budget QG.entry_call start key_outer_body row ->
reached_budget QG.entry_call start copy_loop (scan_cost (below (strlit "i") nal_exp) key_outer_body row address_limit).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_copy)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nal") key_outer_body st u r pos (proj1(proj2 loop_shapes)) Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem slots_loop_work row:reached_budget QG.entry_call start slots_body row ->
reached_budget QG.entry_call start slots_loop (scan_cost (below (strlit "i") nkeys_exp) slots_body row slot_room).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_slots)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nkeys") slots_body st u r pos (proj1(proj2(proj2 loop_shapes))) Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nkeys") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
End Loops.
End QdOF.

Module QdOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QXj QaM Qbc Qa1b QboV Qa1c QYt QaV QbY QOY.
Import QaUk.
Open Scope N_scope.
Import QdOF QXK QUo QaYu.
Import Qbmx QaIo.
Import MarkAccessDescent.
Definition blob_row:prog 64:=(Seq
(If (Cmp asm.NotEqual (LoadByte (Op asm.Add [(panLang.Load One (Op asm.Add [(Var Local (strlit "tx")); (panLang.Const (n2w 256))])); (Panop Mul [(Var Local (strlit "j")); (panLang.Const (n2w 32))])])) (panLang.Const (n2w 1)))
(panLang.Raise (strlit "BlockErr") (panLang.Const (n2w 88)))
panLang.Skip)
(Assign Local (strlit "j") (Op asm.Add [(Var Local (strlit "j")); (panLang.Const (n2w 1))]))).
Definition nb_exp:exp 64:=Var Local(strlit "nb").
Definition blob_scan:=While (below (strlit "j") nb_exp) blob_row.
Definition blob_mark (p:prog 64):bool:=match p with While (Cmp asm.Less _ (Var Local n)) (Seq (If _ (panLang.Raise _ _) _) _)=>bool_decide(n=strlit "nb")|_=>false end.
Definition blob_seq:=Eval vm_compute in List.hd panLang.Skip(guest_sites(heads blob_mark) QG.entry_call).
Definition blob_init:=Dec(strlit "j") One(panLang.Const(n2w 0))blob_seq.
Definition blob_dec_mark (p:prog 64):bool:=match p with Dec _ _ _ a=>heads blob_mark a|_=>false end.
Definition blob_guard:prog 64:=If (Cmp asm.Lower (panLang.Const(n2w 6)) nb_exp) (panLang.Raise (strlit "BlockErr") (panLang.Const(n2w 87))) panLang.Skip.
Definition blob_site:=Seq blob_guard blob_init.
Lemma blob_origin:
(forallb(declaration_origin blob_mark no_origin)(functions guestAst)=true /\guest_sites(immediate_mark blob_mark)QG.entry_call=[blob_seq;blob_scan]) /\
sole_parent (heads blob_mark) blob_init /\blob_mark blob_scan=true /\guest_sites blob_mark QG.entry_call=[blob_scan] /\sole_parent blob_dec_mark blob_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma six {F} (x y:state 64 F):evaluate(blob_guard,x)=(None,y) ->
exists n,has_word y(strlit "nb")n /\ w2n n<=6.
Proof.
intros E;destruct(guard_passed _ _ x y (fun m Z=>False_rect _ (raise_ends _ _ _ _ Z)) E)as(-> & w & G & H).
assert(Z:w=n2w 0)by(apply Classical_Prop.NNPP;intro N;exact(raise_ends _ _ _ _ (H N))).
subst w;unfold nb_exp in G;cbn [eval]in G.
destruct(FLOOKUP(locals x)(strlit "nb"))as[[[n]| |]|]eqn:N;try discriminate.
exists n;split;[exact N|]. apply(lower_not (n2w 6) n). injection G;auto.
Qed.
Section Loops.
Context {F:Type}(start:state 64 F)(M:mapped start).
Lemma blob_entry q u s:reached QG.entry_call start q u ->child_run q u blob_scan s ->q<>blob_scan ->
has_word s (strlit "j") (n2w 0) /\exists n,has_word s (strlit "nb")n /\w2n n<=6.
Proof.
intros Ru Edge No.
destruct blob_origin as((D & Only) & Par & Hit & _ & Guard).
pose proof(incoming_edge blob_mark u s q _ D (path_code _ _ (proj1 M) _ _ Ru) Edge Hit)as Mk.
pose proof(reached_selected _ _ _ _ _ (proj1 M) Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold blob_seq in Edge;inversion Edge;subst;reflexivity).
destruct(recover_sole_parent _ _ _ _ _ Par (proj1 M) Ru Hit)as(x & Rx & Step).
destruct(recover_sole_parent _ _ _ _ _ Guard (proj1 M) Rx eq_refl)as(y & Ry & Body).
assert(L:exists n,has_word x(strlit "nb")n /\ w2n n<=6).
{ unfold blob_site in Body;inversion Body;subst;eapply six;eassumption. }
destruct L as(n & B & Bound).
unfold blob_init in Step;inversion Step;subst.
match goal with H:eval _ _=_ |- _=>injection H as <- end;split;[apply bind_same|].
exists n;split;[apply bind_other;[discriminate|exact B]|exact Bound].
Qed.
Theorem blob_work row:reached_budget QG.entry_call start blob_row row ->
reached_budget QG.entry_call start blob_scan (scan_cost (below (strlit "j") nb_exp) blob_row row 6).
Proof.
change blob_scan with (While (below (strlit "j") nb_exp) blob_row).
apply counted_sites;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nb") blob_row st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(blob_entry q u s R E No)as(Z & n & H & Le);split;[exact Z|].
exists n;split;assumption.
Qed.
End Loops.
End QdOG.

Module QcK1.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Import Qa9 QGU Qat QZ Qau Qaq QaB Qdk Qaj QaC QaI.
Import QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QgE QpE.
Import QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import QmZ.
Import QiR Qaa QbQ Qba.
Import QBs.
Import Qsz.
Import QaN QNB QgH Qq2 QbO QFu QmC QrD Qfm QaT QhS QbA QfP Qug.
Import QcE QaF QN QT QU QQ.
Import Qbf QJ Q1s QIu QbW.
Import QtR QLO Qayt Q4m Qamc QW9 QamE Qaoe Qaof Qaq6 QUS.
Import Qacq QE9 Qq6 Qrg Qvt.
Import QaYs QayV Q1q Qa1d QaR7.
Import QYr Qgw QdD Q19 QaZM QasI QbO0 QbaA QaM1 QbjJ QaI9 Qb0F QrV Qxh Qg3 Qarw Q4n QaoN Qvr QKe.
Import Qcip Qciq QaKV Qaqq.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qb1z QaxA Qaws.
Import QG Qaa Qcis Qc8X Qc8Y QaYu QaRc.
Import QdOG Qct8 QcE QaF Qgw QdD QboV QOY.
Definition row_fee:=Eval vm_compute in match normal_quote (fun _=>None) blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@fine_budget F statement_steps blob_row row_fee.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition check_marks:=[(blob_mark,scan_cost (below (strlit "j") nb_exp) blob_row row_fee 6)].
Definition check_quote:=marked_quote check_marks(full_over intrinsic_list)(function_body guestFn_check_transaction).
Definition check_price:N:=Eval vm_compute in match check_quote with Some v=>v|None=>0 end.
Lemma check_checked:check_quote=Some check_price.
Proof. vm_cast_no_check(eq_refl(Some check_price)). Qed.
Definition check_list:=(strlit "check_transaction",check_price)::intrinsic_list.
Theorem check_ok {F:Type}(start:state 64 F) q x:
mapped start ->reached QG.entry_call start q x ->
List.Forall (given_on q x) intrinsic_list ->List.Forall (given_on q x) check_list.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
refine(marked_quote_ok _ _ _ _ (full_over_ok _ _ intrinsic_list G) _ _ _ check_checked).
unfold check_marks;constructor;[|constructor].
intros p H;refine(budget_inner _ _ _ _ R _ _ _).
destruct blob_origin as(_ & _ & _ & Only & _).
exact(mark_priced start _ _ _ (proj1 M) Only (blob_work start M _ (everywhere_reached _ _ _ _ row_work)) p H).
Qed.
Print check_price.
End QcK1.

Module QdOH.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import Qvr Q6H.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa9 QGU QT Qat QZ Qau Qaq QN QQ Qdk Qaj QaC QaI Qba.
Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.
Import QaT QHI Qcu.
Import Qac QbQ.

Import Q6H.
Import QU QaB QcY QL2 QaZ QarZ QaM7.
Import Qau2 QaNT QaLM.
Import Qaxz.
Import Qayu QakG Qaov.
Import QaTc QaSf QaMk.
Import Qaz6 QaTd QaTe.


Import Qaz7 QaQv QaSg.
Import QaM8 Qfm Qxa.
Import QtR QauK QW9 Qvr.
Import QeN.
Import QawK.
Import QaGN.
Import QaKs QamV Qq6 Qrg.
Import Qaue QaMl QaqJ Qav4 QaxA Qav5.
Import QaEc.
Import Qat0.
Import QaJb.

Import Qa1j.
Import panSem.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Import Qvr QVF.
Import Qae.
Import QbP.
Import QaMi.
Import QaHK.
Import List.
Import words alignment.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN.
Import QXj QaM QaBy QdD.
Import QtR QD9 QLO Qabp Qgw QrC.
Import Qkv QaHI QaDx Q4m.
Import QaHJ.
Import QdQ QcE QQ Qamc QW9.
Import Qxa Qvr Qau1 QJ Qaa QcC Qcv QbR Qax QbW Qah QaP.
Import alist.
Import Q61.

Import Qat0 QawL.
Import QaMl.
Import QGL Qs3 QyB QY QC0 QuZ Qd7 QwM QOm QhB QjD QcX.
Import Q3N Qqb Q4i QSm QVz Qnz QH0 QdR Qc6 QZ Qaq Qdl.
Import QaK Qeq Qa0 Qb1 QcQ QdF Qsc QdP QzD QTQ Q56.
Import QWe QpQ QzB Q0Q Qaev QrR Qac QaDv QaFc QHR QaEF QaED.
Import QaFd QaFe QaDw QbE QK7 Q4A QIw Qa7 QjJ QG7 Qad Qae.
Import Basic.
Import Qg3 Qav Qo0 Qao QHL QGN QuB QrI QrO Qzv Qwr Qh8.
Import QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI Qvd.
Import QBJ QQy Qgw QuI QWj QaGa.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qsz QjR QME QYc QKo Qr8 QFo Qgu QT QMH QOj Qkd.
Import QU Qna QFY QaT Qec Qi2 QbF QIo Qaj Qak QaG QWU QPP.
Import QPW Qa4 Qp9 QQ Qgz QaCK QaDr QaDs QaDt QaAZ QaBJ Qapo QaBI.
Import QaCL Qaqp QaDu QaCN QazN QaCM QGs Q0c Q3a QqX Qab QsZ.
Import Qer Qnh QQf QtQ QrS Qkp Qy2 Qaod QasH Qaru.
Import QI8 QsF QafB QNJ Qam6 QGg QatF QAH Qafc.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qpc.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0e Q9z Qm9 Qj2 QnG QkP Qb0 QxH.
Import QzC Qn5 QgO QlO Qoq Qai.
Import Qoc Qjg Qjy QhA Qty Qhu QAA Qly.
Import QeB QM3 QCi Qzo QyZ Qqx Qs7 QZe Qvf QM0 QJ4.
Import QAW QvH QAv QAz Qyz Qaso QaO QLX QYY.
Import Qm7 Qaa QN Qaxe Qap7 Qaxx Qav1 QaAw QaGL Qays QBb Qazj.
Import QRN QSC Qaz QajR QqJ QhV Qn7 QaR QdD QaF QaN.
Import QNB QJ QbO QhS QaB QcY Qbf Qfm QrD Qdx QaxY.
Import QaxX QbA QQg QaDm Qvt Qx3 Qq6 Qrg Qt4 QC1 QVO Qaq5.
Import QaAx Qaq6 Qasq Qdv QFk QtP QauI Q39 QMc Qdg QeP.
Import Qay QTL Qks QiZ QbD QaBK QoS QaDy QaEG QaEH QaGd Qapa.
Import QUS QRA Qan Qasp QaAv QeM Qbl QPs QJb QeR QlY.
Import QbC Qxa Qvr QKe QaEa QaKr QarZ QabU Q91 QamU QalV Qapb.




Import QamU QalV Qapb.
Import QamV Q6H QakG Qaov Qaqq QaPy QaQr.
Import QaJL QaKm Q1O Qty Qao.
Import QaIp Qau2 QKe.
Import Qa1g Qaxz.
Import QaYx Qayu QaqJ Qav4 Qaue QaOI Qa1h Qa1i QaYy QaBL QaW8 QayV QaGc.
Import Qav5 QbaG QaEc Qaz7 QbfT QaRi Qbd1 QbfU QaM8.
Import QaW9 QaKY.

Import QaJb Qbcj Qaz7 QaKY.
Import QaVb QaCP QaoN Qaof Q4m Qaoe QamE.
Import QNA Q4E.

Import Qa6x.
Import Base.
Import QcE QaF QN QT QU QQ QdD Qgw.
Import QtR QLO Qarw Qayt Q4m Qamc QW9 QamE Qaoe Qaof Q4n QaoN.
Import Qg3.
Import QaNQ QD9 Q71 QacI Qatk.
Import Lia List.

Import Qkv QDN QtR QD9.
Import Q4E QxI QdD QcE Qxh QuK.
Import Qxz Qhv Qg6 Qa1 Q0S Qji QacH QH7.
Import QKx Qain QacI Q71 Qatk Q0H QaZS QaCP.
Import QaOJ QawL QaIq Qa6y.

Import QbjU.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qa8V QaUk.
Definition warming_rows:=fold_alive lean_rate (op_rows []) op_loops [] 200 tab_names [(strlit "htab_grow",([top],0))].
Definition warming_quote p:=awalk lean_rate (op_rows []) op_loops [] warming_rows 200 [] p.
Lemma warm_cost:warming_quote warm_body=Some 16209571203249 /\ warming_quote slots_body=Some 16209571203248.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque op_rows op_loops.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma warming_valid:List.Forall (alive_row lean_rate root start) warming_rows.
Proof.
unfold warming_rows;apply fold_alive_ok;[exact(op_rows_hold root start [] (List.Forall_nil _))|apply op_loops_hold|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque warming_rows.
Lemma warming_alive p n s:warming_quote p=Some n -> reached root start p s ->mapped s ->has_heap s ->alive_at lean_rate s p n.
Proof.
unfold warming_quote;intros Q R M H;refine(awalk_ok lean_rate (op_rows []) op_loops [] warming_rows root start (op_rows_hold root start [] (List.Forall_nil _)) (op_loops_hold root start) (List.Forall_nil _) warming_valid 200%nat p [] n s Q R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End QdOH.

Module QdOI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Import Qvr Qxa QbA.
Local Opaque evaluate guest_table.
Theorem live_rounds {F} C g body (inv:state 64 F ->N ->Prop) price last
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
forall j,source_work statement_steps body (dec_clock s)=Some j ->
match r with None|Some panSem.Continue=>j+C*room u<=price+C*room s /\ exists m,m<n /\ inv u m|_=>j+owed C r u<=last+C*room s end):
forall n s,inv s n ->forall r t k,evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps(While g body)s=Some k ->
k+owed C r t<=last+statement_steps(While g body)+(statement_steps(While g body)+price)*n+C*room s.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E as <- <-;cbn [owed resumes];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn [negb andb] in E,W;[injection W as <-;injection E as <- <-;cbn [owed resumes];lia|].
destruct(clock s=?0)eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
cbn [negb andb] in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).

destruct(source_work_total statement_steps body(dec_clock s))as[j J].
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt j J)as Pd.
rewrite <-source_work_unfold,J in W.
destruct res as[res|];[destruct res|];cbn [repeats_loop] in W;
try solve[injection W as <-;injection E as <- <-;cbn [owed resumes] in *;nia].
all:destruct Pd as(X & m & smaller & next);
destruct(source_work_total statement_steps(While g body)u)as[h H];
pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as <-;nia.
Qed.
End QdOI.

Module QdOJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qcf QbR Qcv Qax Qf2 QgR QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qxa.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QboV QdOI Qvr Q61 QawL.
Theorem live_sites C last {F} root (start:state 64 F) i e b row L:root<>While (below i e) b ->
framed_stride i b=Some 1 ->L<2^63 ->
(forall (st u:state 64 F) pos r,(r=None \/r=Some Continue) ->eval st e=Some(ValWord pos) ->evaluate(b,dec_clock st)=(r,u) ->eval u e=Some(ValWord pos)) ->
(forall q u s,reached root start q u ->child_run q u (While (below i e) b) s ->q<>While (below i e) b ->
has_word s i (n2w 0) /\exists pos,eval s e=Some(ValWord pos) /\w2n pos<=L) ->
reached_budget root start b last ->
(forall s,reached root start b s ->mapped s ->has_heap s ->alive_at C s b row) ->
floor_ok b=true ->floor_ok (While (below i e) b)=true ->
returns_paid C root start (While (below i e) b) (last+scan_cost (below i e) b row L).
Proof.
intros Nr Stride Small Keep Entry Body.
set(I:=fun st:state 64 F=>exists j pos,has_word st i (n2w j) /\j<=w2n pos /\eval st e=Some(ValWord pos) /\w2n pos<=L).
assert(Next:forall (s:state 64 F) j pos (u:state 64 F) r v,has_word s i (n2w j) ->j<=w2n pos ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
eval s (below i e)=Some(ValWord v) ->v<>n2w 0 ->evaluate(b,dec_clock s)=(r,u) ->
j<w2n pos /\((r=None \/r=Some Continue) ->has_word u i (n2w (j+1)) /\eval u e=Some(ValWord pos))).
{ intros s j pos u r v Hj Le Up Fit G Nz Run.
pose proof(below_order s i e j pos v Hj Up ltac:(lia) ltac:(lia) G Nz) as Lt;split;[exact Lt|intro Way].
pose proof(framed_stride_sound _ _ _ Stride(dec_clock s)(n2w j)Hj) as X;rewrite Run in X.
split;[|exact(Keep s u pos r Way Up Run)].
rewrite <-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X]. }
assert(All:forall s,reached root start (While (below i e) b) s ->I s).
{ apply loop_facts;[exact Nr| |].
- intros q u s R E No;destruct(Entry q u s R E No) as(Z & pos & V & Le);exists 0,pos;split;[exact Z|split;[lia|split;[exact V|exact Le]]].
- intros s v t r R (j & pos & Hj & Le & Up & Fit) G Nz _ Run Way.
destruct(Next s j pos t r v Hj Le Up Fit G Nz Run) as(Lt & Go);destruct(Go Way) as(Hj' & Up').
exists(j+1),pos;split;[exact Hj'|split;[lia|split;[exact Up'|exact Fit]]]. }

intros Alive Fl Flo s R M Heap r t k E Nt W.
split;[|intro Res;exact(proj2(floor_room _ s t r Flo M Heap E Res))].
set(J:=fun st n=>reached root start (While (below i e)b) st /\ mapped st /\ has_heap st /\
exists j pos,has_word st i(n2w j) /\j<=w2n pos /\ eval st e=Some(ValWord pos) /\ w2n pos<=L /\ n=w2n pos+1-j).
destruct(All s R)as(j&pos&Word&Le&Up&Fit).
unfold scan_cost;rewrite N.add_assoc.
eapply N.le_trans with (m:=last+statement_steps(While(below i e)b)+(statement_steps(While(below i e)b)+row)*(w2n pos+1-j)+C*room s);[|nia].
refine(live_rounds C (below i e) b J row last _ (w2n pos+1-j) s _ r t k E Nt W) .
2:{unfold J;split;[exact R|split;[exact M|split;[exact Heap|exists j,pos;split;[exact Word|split;[exact Le|split;[exact Up|split;[exact Fit|reflexivity]]]]]]]. }
intros st n v a u (Rs&Ms&Hs&x&z&V&B&T&Fz&->) G Nz Cl Run Nto h Wh.
assert(Rb:reached root start b(dec_clock st))by(eapply reached_child;[exact Rs|exact(while_body_run _ _ _ _ G Nz ltac:(lia))]).
pose proof(at_flat C (dec_clock st) b last Fl Ms Hs (fun a u h=>Body _ a u h Rb Ms) a u h Run Nto Wh)as Flat.
destruct(Next st x z u a v V B T Fz G Nz Run)as(Lt&Go).
assert(Again:(a=None \/ a=Some Continue)->alive a=true->h+C*room u<=row+C*room st /\ exists m,m<w2n z+1-x /\ J u m).
{ intros Way A;destruct(Alive _ Rb Ms Hs a u h Run Nto Wh A)as[H U];split;[exact H|].
destruct(Go Way)as[P Q];exists(w2n z+1-(x+1));split;[lia|unfold J;split].
- eapply reached_child;[exact Rs|eapply while_next_run;[exact G|exact Nz|lia|exact Run|exact Way]].
- split;[exact(mapped_preserved _ _ _ _ Run Ms)|split;[exact U|]].
exists(x+1),z;split;[exact P|split;[lia|split;[exact Q|split;[exact Fz|reflexivity]]]]. }
destruct a as[[]|];try exact(proj1 Flat);apply Again;auto.
Qed.
End QdOJ.

Module QcK2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QXj QaM Qbc Qa1b QboV Qa1c QYt QaV QbY QOY.
Import QaUk.
Open Scope N_scope.
 
Import QZH QcKQ.
Import QcKR QcKS.

Import Qb8S QdOH Qav5 Qvr QdOJ.
Section Loops.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Theorem warm_live row:reached_budget QG.entry_call start warm_body row ->
returns_paid lean_rate QG.entry_call start warm_loop (row+scan_cost (below (strlit "i") nal_next) warm_body 16209571203249 (address_limit+1)).
Proof.
intro Body;refine(live_sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact (loop_stride_warm)|vm_compute;reflexivity| | |intro st;exact(warming_alive _ _ _ _ st (proj1 warm_cost))|vm_compute;reflexivity|vm_compute;reflexivity].
- intros st u pos r Way E Run;unfold nal_next in *;cbn [eval OPT_MMAP] in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(local_after (strlit "nal") warm_body st u r w (proj1 loop_shapes) Way X Run)as K;cbn [eval] in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count start Counts _ Rx)as(n & H & Le).
exists(n2w (n+1));split;[unfold nal_next;cbn [eval OPT_MMAP];pose proof(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)as K;cbn [eval] in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem slots_live row:reached_budget QG.entry_call start slots_body row ->
returns_paid lean_rate QG.entry_call start slots_loop (row+scan_cost (below (strlit "i") nkeys_exp) slots_body 16209571203248 slot_room).
Proof.
intro Body;refine(live_sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact (loop_stride_slots)|vm_compute;reflexivity| | |intro st;exact(warming_alive _ _ _ _ st (proj2 warm_cost))|vm_compute;reflexivity|vm_compute;reflexivity].
- intros st u pos r Way E Run;exact(local_after (strlit "nkeys") slots_body st u r pos (proj1(proj2(proj2 loop_shapes))) Way E Run).
- intros q u s R E No;destruct(slots_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count start Counts _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nkeys") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
End Loops.
End QcK2.

Module QcK3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QaV QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QbjL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QOY Qa1b QaUk QaYr Qa1c Qbcf QbhN QYt QXj QaM.
Import Qvr QKe QaKV QaRc QRA QUS Q19 Qvt QBM Qar0 QaR8 Qa6s Qao Qb3 QdD.
Import Qaqq QaYu QaIp QbfP QbuS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Section Deep.
 
Variables (mark:prog 64->bool) (price:prog 64->N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop (p:prog 64):bool:=if mark p then true else match p with
|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote (p:prog 64):option N:=if mark p then Some(price p) else if has_loop p then match p with
|Seq a b=>plus (Some 1) (plus (deep_quote a) (deep_quote b))
|If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(statement_steps p+N.max x y)|_,_=>None end
|Dec _ _ _ b=>plus (Some(statement_steps p)) (deep_quote b)
|DecCall key sh f args b=>plus (Some(statement_steps p)) (plus (match callee_price prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b))
|_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->reached_budget root start p n.
Hypothesis prices_ok:reached_env root start prices.
Hypothesis rate_ok:paid_env C root start rate.
Hypothesis mark_ok:forall p,mark p=true ->returns_paid C root start p (price p).
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->returns_paid C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price p=n)as <-by(destruct p;cbn [deep_quote] in Q;rewrite Mk in Q;injection Q as <-;reflexivity);exact(mark_ok p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok fuel p n _);destruct p;cbn [deep_quote] in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn [deep_quote] in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply plus_some in Q as(x & y & [= <-] & Q & ->);exact(paid_dec C _ _ _ _ _ _ _ (IH _ _ Q)).
- apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->);exact(paid_seq C _ _ _ _ _ _ (IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|] eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|] eqn:Qb;[|discriminate Q];injection Q as <-.
exact(paid_if C _ _ _ _ _ _ _ (IH _ _ Qa) (IH _ _ Qb)).
- apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|] eqn:Ca end.
+ injection Qa as <-;exact(paid_bind C _ _ _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with (if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa] end.
refine(Qau1.paid_bind_flat C root start _ _ _ _ _ a b _ Fl (IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Deep.
End QcK3.

Module QcK4.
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
Import QT QN QJ QEw Qb3 QaN QaF Qag QfZ Qax Qab QQ Qay Qdv Qai Qcd QbG QZ Qbr Qao Qaa QG.
Import alignment.
Import QaiS Qni QU5 QaY QXv QbA QaO Qah.
Import QGW QS6 Qa0 Qbm QkJ.
Import Qbu QaV QJT QaiH Q9X Qb6 Qa5 QeC QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import Qab Qbc Qcj QaO QcR Qb3 QpU QlE QbX QtE QEN Qms QdX Qax.
Import QkJ QIj QRd QG3.
Import QhZ QM5 QbN Qas QdK QeC Qjr Qbx Qat Q0K Qcy QaA QaY.
Import QGp Ql9 QcB Qa5 QaL QcI Qao.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QiO QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Import Qh2 Qfd Qcs QcH Qie Qae QZ Qad QTS Qaa QcA.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qac Qak Qav Qaq.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Import QabT QZI QyM QUW.
Import finite_map alist.
Import QrQ Qcx QmB QY QT Qah QU QbX Qap QrY QlE QpC QQ Qai Qaf QcB QJ Qs1 Qew QN Qar QG Qdi QiX Qad Qau.
Import HostMemory.
Import QqT QLq.
Import Qka Qam QaG QXn Qo0 QeC Qbu Qjr QaY QbZ Qac QbB QiT.
Import Qae.
Import Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import QaA QkD QY QtU QaL QQ QcP Qbi Qab Q7a QJ QtY QsS Qey Qa5 QN QG QoR Qkc Qao QvP Q7I.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QOv Qmf QoX Qj1 Qlg QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 Qaa QcN.
Import Q7A QQL QOW Qdo QbG.
Import Quh Qkm QCB QbH QaO Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qfe.
Import QBm Qzm Qxn.
Import Qkf QkL QbV QkF QvQ Qik QpF Qoo.
Import QQw.
Import Q8N QJT QZI Qni QRk QM4 QOd QabT QasG QaAX Qagu.
Import QIR.
Import Qwr Qh8 QHa QahA QasJ Qalb QaQ QaS Qa2 Qbe QaJ Qar QaH QayI.
Import QRY QapE Qa6p.
Import Qaww Qv3 QamJ Qaxy Qsg Qpm QqS Qa6q QbB8 Qawr Q7Q.
Import QIp Qg7 QaX Qad QcF QaD QcU Qoa Qeh QcIV QOX Qabq.
Import QaM3 Qxa QeU.
Import Basic Ast HostMemory.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Qadi Qabq.
Import QIp.
Import QaBL QaC QaD Qae QbfN QaP.
Import Qaww Qv3 QamJ Qaxy Qsg Qpm QqS Qa6q Qawr Q7Q.
Import Qagu Qa8F Qar0 QbuO QaR8 Qbym QqE QaoJ Qlz QvA QYn.
Import QahA Qwr QbB8 QaZO QaM3.
Import Qgo QbCd QbjN Qvr.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b /\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot b tx 16 acc /\leaf_table_slot b acc 24 c /\w2n c<=2097152 /\
room b+160+120*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(more_clock c sys)(more_clock c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken (sys b:S)bs tx msg fence first owns:(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->transaction_fields_after_record b tx ->
runtime_tables_owning b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp & old & fresh & warm & Hp & _ & Top & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot b tx 16(table_address r))in Sr.
assert(Floor:w2n tx+72<=w2n(table_address r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(single_entries b hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Rr Cc)as End.
unfold room,heap_credit,heap_ptr_at in *;rewrite Hp;cbn [ValWord];rewrite (proj2(N.leb_le _ _) Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n heap_limit)eqn:Hi;
lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in merge_scan_inputs start lower ->
forall sys inc (b:S),reached QG.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(incorporation_after_output start inc (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o & Init & To).
destruct(packet_scan_entry_from_work out start sys o inc b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected
(packet_work_at_builder out sys inc b bs pl rows n bo arr Frame Work))
as(tx & log & buf & cell0 & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & hp0 & registry & oldRegions & private & Inner &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & Name & _ & _ & Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc (b:S),reached QG.entry_call(set_clock k s0)tx_body sys ->reached tx_body sys system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->accounts_taken sys b).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys inc b Root Route Build Frame.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(merge_scans_from_history input ctxt s0 (k+1) 0 D Meter Runs (N.le_0_l _) U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0 (k+1) 0 D Scans (more_clock 1 sys)(more_clock 1 inc)(more_clock 1 b)
(more_reached 1 _ _ _ _ Root) (more_reached 1 _ _ _ _ Route) (more_reached 1 _ _ _ _ Build) Frame (N.le_add_l _ _))).
Qed.
End Facts.
End QcK4.

Module Qcit.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Import Q0o QLI Qgw QUT Qzq QDj Qzv Qalb QaIE QasJ QaNV QaL QcF QaD QaC QaLO Qh8 QHa QSF QahA QamJ QSU Qvr.
Import Qab Qa3D QaM3.
Import QaW6 Qa6u QbZ QbB QaZO.
Import HostMemory.
Import Qx3 Qq6 Qrg Qvt QBM QVE QatH Qt4 QC1 Q6H.

Import Qac Qq6 Qrg Qt4 QVO Qao Qaf Qbmr QbfN QbjN.
Import Qa4Z QbCe Qaht Qxa.
Import QbjS QbaH Qbyz QbKG Qb8H QbKH.
Import QaBL Qb8R QcK4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Definition counted_price m tail:N:=statement_steps builder_program+(statement_steps builder_after_index+(statement_steps account_scan_region+(statement_steps after_account_count+
(1+((statement_steps account_loop+(statement_steps account_loop+account_row_price)*m)+tail))))).
Local Opaque account_scan_body storage_outer_tail source_work.
Theorem builder_counted {F}(C:N)(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 16 acc ->leaf_table_slot s acc 24 m ->
(forall z,reached builder_program s storage_outer_tail z ->mapped z ->has_heap z ->paid_at C z storage_outer_tail tail) ->
paid_at C s builder_program(counted_price (w2n m) tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root builder_program s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(statement_steps builder_program)with(statement_steps(Dec(strlit "idx")One(Var Global(strlit "bal_index"))builder_after_index))by(rewrite <-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in *;unfold builder_after_index in *.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(table_loaded y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in *.
assert(Az:has_word z(strlit "aw")acc)by(unfold has_word;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:leaf_table_slot z acc 24 m)by exact Cell.
replace(statement_steps account_scan_region)with(statement_steps(Dec(strlit "cap")One(table_length_arg(strlit "aw"))after_account_count))by(rewrite <-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-* at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(read_table_count z _ acc m c Az Cz Vc)as ->.
rewrite account_loop_split in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as <-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in * end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(at_mono C u _ _ _(count_rounds C builder_program s u(strlit "i")(strlit "cap")account_scan_body account_row_price m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(paid_flat C _ _ _ _ account_body_floor(everywhere_reached _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+ unfold has_word;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold has_word;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+ apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop storage_outer_tail)u)(seq_right_run _ _ _ _ Eq))).
Qed.
Definition small_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition both_byte:N:=Eval vm_compute in scan_byte+(statement_steps account_loop+account_row_price)/120+1.
Eval vm_compute in (small_builder,both_byte,scan_byte).


Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.


 


End Facts.
End Qcit.

Module QdOK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg3 QT QN QQ QaN QJ Qaa Qaf Qax Qan QbY Qbr QG Qao QbB QbZ Qo0 Qh2 Qwr Qh8 QHa QahA QvP QU Qcl QaV Qac.
Import QapE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaZO Qxa Qvr.
Import Lia.
Import QbFX.
Import Qab QeU QKe QaP Qae.

Theorem tx_builder_suffix {F} (s z t:state 64 F) r:
mapped s ->reached tx_body s builder_program z ->evaluate(tx_body,s)=(r,t) ->
resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok builder_program=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/ room t<=room z).
{ pose proof(room_cap t)as L;unfold room,heap_credit;change(w2n heap_limit)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached tx_body s p u ->absent p=false ->follows_scan p=true /\finishes (room t) p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 suffix_tests)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(exclusion_step tail_mark below_prep(proj1 tail_scope) a x b y (path_code _ _ (proj1 M) _ _ Seen) Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(suffix_step _ _ _ _ _ (path_mapped _ _ _ _ M Seen) Run Bad H J). }
destruct(P _ _ R eq_refl)as[_ (a & w & Ev & G & K)].

destruct(floor_room _ _ _ _ BuilderFloor (path_mapped _ _ _ _ M R) Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _ (K Hw) L).
Qed.
End QdOK.

Module QcK5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg3 QT QN QQ QaN QJ Qaa Qaf Qax Qan QbY Qbr QG Qao QbB QbZ Qo0 Qh2 Qwr Qh8 QHa QahA QvP QU Qcl QaV Qac.
Import QapE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaZO Qxa Qvr.
Import Lia.

Import QbFX.
Import QOX.
Import QdOK.
Lemma exchange_both {F} rate price byte (s:state 64 F):
mapped s ->has_heap s ->floor_ok tx_body=true ->
(forall d,(forall z,reached tx_body (more_clock 1 s) storage_outer_tail z ->room s<=room z+d) ->
(forall z,reached tx_body (more_clock 1 s) builder_program z ->room s<=room z+d) ->
paid_at rate s tx_body (price+byte*d)) ->
paid_at (rate+byte) s tx_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(floor_room _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached tx_body (more_clock 1 s) storage_outer_tail z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(tx_suffix (more_clock 1 s) z (more_clock 1 t) r M R (more_evaluate 1 _ _ _ _ E Nt) Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached tx_body (more_clock 1 s) builder_program z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(tx_builder_suffix (more_clock 1 s) z (more_clock 1 t) r M R (more_evaluate 1 _ _ _ _ E Nt) Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia) ltac:(intros;lia) r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
Qed.
End QcK5.

Module QcK6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Import Q0o QLI Qgw QUT Qzq QDj Qzv Qalb QaIE QasJ QaNV QaL QcF QaD QaC QaLO Qh8 QHa QSF QahA QamJ QSU Qvr.
Import Qab Qa3D QaM3.
Import QaW6 Qa6u QbZ QbB QaZO.
Import HostMemory.
Import Qx3 Qq6 Qrg Qvt QBM QVE QatH Qt4 QC1 Q6H.

Import Qac Qq6 Qrg Qt4 QVO Qao Qaf Qbmr QbfN QbjN.
Import Qa4Z QbCe Qaht Qxa.
Import QbjS QbaH Qbyz QbKG Qb8H QbKH.
Import QaBL Qb8R QcK4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qcit.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.


 


End Facts.
End QcK6.

Module QbVe.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qg3 Qdg QHL QGN QuB QrI QrO Qdx QBb QMc Qzv.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX Q0I QXI QVO.
Import Qadi Qabq.
Import QEw QaN QaF Qag QfZ Qay Qdv Qcd.
Import QaiS QU5 QXv QbA.
Import QGW QS6 Qa0 Qbm.
Import QaiH Q9X Qb6 Qan.
Import Qbc Qcj QcR Qb3 QpU QtE QEN Qms QdX Qax.
Import QkJ QIj QRd QG3.
Import QM5 QbN Qas QdK Qbx Qat Q0K Qcy.
Import QGp QcI.
Import QbJ QjM QiO QS5 Qf3 Qio QeP QHe Qga Qdj QTB.
Import Qh2 Qfd Qcs QcH Qie QZ QTS QcA.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qaq.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Import QyM QUW.
Import QrQ QmB QT QU QbX Qap QrY QlE QpC Qai QcB Qs1 Qew Qdi QiX Qad Qau.
Import QqT QLq.
Import Qka QaD QaX Qam QaG QXn Qo0 QeC Qbu Qjr QaY QbZ Qac QbB QiT.
Import Qae.
Import Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import QaA QkD QY QtU QaL QQ QcP Qbi Qab Q7a QJ QtY QsS Qey Qa5 QN QG QoR Qkc Qao QvP Q7I.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QOv Qmf QoX Qj1 Qlg QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 Qaa QcN.
Import Q7A QQL QOW Qdo QbG.
Import Quh Qkm QCB QbH QaO Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qfe.
Import QBm Qzm Qxn.
Import Qkf QkL QbV QkF QvQ Qik QpF Qoo.
Import QQw.
Import Q8N QJT QZI Qni QRk QM4 QOd QabT QasG QaAX.
Import QIR.
Import Qh8 QHa QasJ Qalb QaQ QaS Qa2 Qbe QaJ Qar QaH QayI.
Import QRY QapE Qa6p.
Import Qaww Qv3 QamJ Qaxy Qsg Qpm QqS Qa6q Qawr Q7Q.
Import Qagu Qa8F Qar0 QbuO QaR8 Qbym QqE QaoJ Qlz QvA QYn.
Import QahA Qwr QbB8 QaZO QaM3.
Import QbrM Qbu8 Qcib Qth Qtd.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Import extra.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Import Q0o QLI Qgw QUT Qzq QDj Qzv Qalb QaIE QasJ QaNV QaL QcF QaD QaC QaLO Qh8 QHa QSF QahA QamJ QSU Qvr.
Import Qab Qa3D QaM3.
Import QbCd Qxa Q6H QaW6.

Import QbjS QbaH Qbyz QbKG.
Import words alignment.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import QaM QOe.
Import QZ.
Import QSh QcE QaF QaN Q0J QT Qxz.
Import option.
Import Qaj QN QT.
Import QZ4 Qd2 QQ QaF QaN Qgw QdD Qg3 QcE Qbf QpE Qaa QJ Qbu QgE QaA Qcy Qa5 Qao Qbs.
Import Qbpj Qbpk QbB6 QaL Qci QU QVF.
Import Qkv Qgr QOe QdV Qxz Q1s QaYs.
Import QtR QLO Qarw Q4m QW9 QamE Qaoe QaRb Qaof Q4n QaoN QaNQ QUS.
Import QE9 Qq6 Qrg Qvt.
Import QayV QRA Qxa Qvr Qau1.
Import QgH Q0o QbUC Qwr QaGc QaMi QaHK.

Import Q1q.
Import Q6H.
Import QchN QanY Qaht.
Import QbaH QbjS Qb0I Qa6u QLO QW9 QaRb.
Import Qvr QVF.
Import Qae.
Import QbP.
Import QaMi.
Import QaHK Qt7 QaOJ.
Import List.
Import Qgw.
Import QbrM Qbu8 QctK Qb1g Qb8D QctL QcJ8 QbCi Qbyz QbaH QbKH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Import Qc71 QcJ9.
Local Opaque sharp_low sharp_rows sharp_loops paid_quote normal_lookup entry_map full_rate stride_price changed squote cquote storage_scan_body.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)tx_body sys ->reached tx_body sys storage_outer_tail z ->
settled storage_outer_tail z witness_rate lean_extra storage_scan_body lean_price).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_entries covered_facts covered_histories)(covered_both _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:given_on QG.entry_call(set_clock k s0)decoder_fact).
{ intros ps p sh E;change(fst decoder_fact)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "decode_witness_to_mpt"))=Some QBM.decoder_body) by (vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(cquote_ok storage_outer_tail z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 storage_scan_body _ Q).
- intros p n Qp;exact(paid_inside _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(paid_inside _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q changing_bodies ->floor_ok q=true ->(forall y,reached storage_outer_tail z q y ->calm y q b) ->settled storage_outer_tail z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)calls_quoted q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled storage_outer_tail z q n b In Qq (paid_inside _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(function_body guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(coded_body _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(function_body guestFn_idx_start_storage)changing_bodies)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(function_body guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(coded_body _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(function_body guestFn_add_storage_write)changing_bodies)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(function_body guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(coded_body _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(function_body guestFn_remove_storage_write)changing_bodies)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
 
Definition low_scan_byte:N:=Eval vm_compute in(statement_steps outer_loop+(economical_price+row_cost lean_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:statement_steps outer_loop+(economical_price+row_cost lean_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:tail_with(economical_price+row_cost lean_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof (N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(tail_with 0 0).
rewrite N.mul_assoc;unfold tail_with;rewrite N.mul_0_r.
revert H;generalize((statement_steps outer_loop+(economical_price+row_cost lean_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F) d:
mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->
room sys<=room z+d ->
returns_paid C storage_outer_tail z storage_scan_body economical_price ->
normal_paid C storage_outer_tail z storage_scan_body lean_price ->
paid_at C z storage_outer_tail(scan_base+low_scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound) D Pay Back.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite (proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite (proj2 Cell)in Y;injection Y as <-.
refine(at_mono C z _ _ _(tail_rows C z(economical_price+row_cost lean_price 1747626)tx out m M H(row_settled_paid C economical_price storage_outer_tail z lean_price 1747626 Pay Back _)Ts Slot Cell) _).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QbVe.

Module QcK7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Import Q0o QLI Qgw QUT Qzq QDj Qzv Qalb QaIE QasJ QaNV QaL QcF QaD QaC QaLO Qh8 QHa QSF QahA QamJ QSU Qvr.
Import Qab Qa3D QaM3.
Import QaW6 Qa6u QbZ QbB QaZO.
Import HostMemory.
Import Qx3 Qq6 Qrg Qvt QBM QVE QatH Qt4 QC1 Q6H.

Import Qac Qq6 Qrg Qt4 QVO Qao Qaf Qbmr QbfN QbjN.
Import Qa4Z QbCe Qaht Qxa.
Import QbjS QbaH Qbyz QbKG Qb8H QbKH.
Import QaBL Qb8R QcK4.
Import Qcit QcJ9 QbVe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Local Opaque account_scan_body storage_outer_tail source_work.
Definition low_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition low_both:N:=Eval vm_compute in QbVe.low_scan_byte+(statement_steps account_loop+account_row_price)/120+1.
Eval vm_compute in (low_builder,low_both,QbVe.low_scan_byte).
Lemma low_counted m d:120*m<=d ->counted_price m(scan_base+QbVe.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:statement_steps account_loop+account_row_price<=(low_both-QbVe.low_scan_byte)*120)by(vm_compute;discriminate).
assert(V:QbVe.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(statement_steps account_loop+account_row_price)low_both QbVe.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite <-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite <-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys builder_program z ->room sys<=room z+d) ->
(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid lean_builder_rate tx_body sys(function_body guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_taken covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) (covered_both _ _ economical_rate(covered_low_row covered_facts covered_histories))))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate & Normal)sys Root d Acc Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at lean_builder_rate s builder_program (low_builder+low_both*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_ & tx & acc & m & Ts & Slot & Cell & _ & Took).
change(room b)with(room(state_frame b))in Took;rewrite <-Fs in Took;change(room(state_frame s))with(room s)in Took.
change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite <-Fs in Ts.
change(leaf_table_slot(state_frame b)tx 16 acc)in Slot;rewrite <-Fs in Slot.
change(leaf_table_slot(state_frame b)acc 24 m)in Cell;rewrite <-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(at_mono lean_builder_rate s builder_program _ _ (builder_counted lean_builder_rate s(scan_base+QbVe.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted (w2n m) d ltac:(lia))).
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_low lean_builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(rate_at witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(paid_inside _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
Theorem low_heap_at rate:lean_builder_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys builder_program z ->room sys<=room z+d) ->
(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid rate tx_body sys(function_body guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(covered_map _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(rate_at lean_builder_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End QcK7.

Module QdOL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import Qa1 QU QT QdD Qfz QQ QN Qg3 QgH QaN QJ Qaa QYr Qxh QeU Qae Qje QaM QbW Q1s Qah.
Import QOY Qxa Qvr QKe QaRc.
Import QaP QvT Qay QdT Qcv QaF.

Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Definition outs:=(option N*N)%type.
Definition out_price (o:outs) (r:option(panSem.result 64)):option N:=match r with None=>fst o|Some _=>Some(snd o) end.
Definition add_outs (n:N) (o:outs):outs:=(option_map (N.add n) (fst o),n+snd o).
Definition fall_max (a b:option N):option N:=match a,b with Some x,Some y=>Some(N.max x y)|Some x,None=>Some x|None,_=>b end.
Definition join_outs (a b:outs):outs:=(fall_max (fst a) (fst b),N.max (snd a) (snd b)).
Definition seq_outs (a b:outs):outs:=match fst a with None=>(None,1+snd a)|Some x=>(option_map (fun y=>1+(x+y)) (fst b),1+N.max (snd a) (x+snd b)) end.
Definition call_outs (n:N) (h:outs):outs:=(Some(n+match fst h with Some x=>x|None=>0 end),n+snd h).
Definition worst (o:outs):N:=match fst o with Some x=>N.max x (snd o)|None=>snd o end.
 
Definition ends (p:prog 64):bool:=match p with panLang.Return _|Raise _ _=>true|_=>false end.
Lemma ends_sound {F} p:ends p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->False.
Proof.
destruct p;try discriminate;intros _ s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Section Rate.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Abbreviation owed:=(owed C).
Definition outs_at (s:state 64 F) p (o:outs):=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
exists n,out_price o r=Some n /\k+owed r t<=n+C*room s /\(resumes r=true ->has_heap t).
Definition returns_outs p o:=forall s,reached root start p s ->mapped s ->has_heap s ->outs_at s p o.
Local Abbreviation paid:=(returns_paid C root start).
Lemma outs_worst p o:returns_outs p o ->paid p (worst o).
Proof.
intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(n & Q & X & Y);split;[|exact Y].
unfold worst;destruct r as[r|];cbn [out_price] in Q;[injection Q as <-;destruct(fst o);lia|rewrite Q;lia].
Qed.
Lemma paid_outs p n:paid p n ->returns_outs p (Some n,n).
Proof. intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X & Y);exists n;split;[destruct r;reflexivity|split;assumption]. Qed.
Lemma paid_leaves p n:ends p=true ->paid p n ->returns_outs p (None,n).
Proof.
intros L P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X & Y);exists n;split;[|split;assumption].
destruct r as[r|];[reflexivity|exfalso;exact(ends_sound p L s t E)].
Qed.
Lemma outs_seq p q a b:returns_outs p a ->returns_outs q b ->returns_outs (Seq p q) (seq_outs a b).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(P s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H)as Ps.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(n & N0 & X & Y);injection W as <-;cbn [out_price] in N0;injection N0 as <-.
destruct a as [[x|] y];cbn [seq_outs fst snd] in *.
+ exists(1+N.max y (x+snd b));split;[reflexivity|split;[change(1+j+owed (Some z) u<=1+N.max y (x+snd b)+C*room s);lia|exact Y]].
+ exists(1+y);split;[reflexivity|split;[change(1+j+owed (Some z) u<=1+y+C*room s);lia|exact Y]].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(n & N0 & X & Y);cbn [out_price] in N0;cbn [Qvr.owed resumes] in X.
destruct a as [[x|] y];cbn [fst] in N0;[injection N0 as <-|discriminate N0].
destruct(Q u (reached_child _ _ _ _ _ _ Re (seq_right_run p q s u L)) (mapped_preserved _ _ _ _ L M) (Y eq_refl) _ _ _ E Nt Hw)as(m & M0 & X2 & Y2).
injection W as <-;cbn [seq_outs fst snd];destruct r as[r|];cbn [out_price fst snd] in *.
+ injection M0 as <-;eexists;split;[reflexivity|split;[change(1+(j+h)+owed (Some r) t<=1+N.max y (x+snd b)+C*room s);lia|exact Y2]].
+ rewrite M0;eexists;split;[reflexivity|split;[change(1+(j+h)+owed None t<=1+(x+m)+C*room s);lia|exact Y2]].
Qed.
Lemma outs_left a b n r:out_price a r=Some n ->exists m,out_price (join_outs a b) r=Some m /\n<=m.
Proof. destruct a as[[x|] y],b as[[u|] v],r;cbn;intro E;try discriminate E;injection E as <-;eexists;(split;[reflexivity|lia]). Qed.
Lemma outs_right a b n r:out_price b r=Some n ->exists m,out_price (join_outs a b) r=Some m /\n<=m.
Proof. destruct a as[[x|] y],b as[[u|] v],r;cbn;intro E;try discriminate E;injection E as <-;eexists;(split;[reflexivity|lia]). Qed.
Lemma outs_added n o r m:out_price o r=Some m ->out_price (add_outs n o) r=Some(n+m).
Proof. destruct o as[[x|] y],r;cbn;intro E;try discriminate E;injection E as <-;reflexivity. Qed.
Local Ltac stuck:=eexists;split;[reflexivity|split;[cbn [Qvr.owed resumes add_outs snd];lia|discriminate]].
Lemma outs_if e p q a b:returns_outs p a ->returns_outs q b ->returns_outs (If e p q) (add_outs (statement_steps(If e p q)) (join_outs a b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[[[w]| |]|] eqn:G;try solve[injection W as <-;injection E as <- <-;stuck].
rewrite <-?source_work_unfold in W.
pose proof(reached_child _ _ _ _ _ _ Re (branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in *.
- destruct(source_work_total statement_steps q s)as[j J];rewrite J in W;injection W as <-.
destruct(Q s Edge M H _ _ _ E Nt J)as(n & N0 & X & Y);destruct(outs_right a b n r N0)as(m & M0 & Le).
exists(statement_steps(If e p q)+m);split;[exact(outs_added _ _ _ _ M0)|split;[lia|exact Y]].
- destruct(source_work_total statement_steps p s)as[j J];rewrite J in W;injection W as <-.
destruct(P s Edge M H _ _ _ E Nt J)as(n & N0 & X & Y);destruct(outs_left a b n r N0)as(m & M0 & Le).
exists(statement_steps(If e p q)+m);split;[exact(outs_added _ _ _ _ M0)|split;[lia|exact Y]].
Qed.
Lemma outs_dec key sh e q o:returns_outs q o ->returns_outs (Dec key sh e q) (add_outs (statement_steps(Dec key sh e q)) o).
Proof.
intros Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:V;[|injection W as <-;injection E as <- <-;stuck].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;stuck].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (key,v)) s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o1 z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q (set_var key v s) (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H o1 z j B Nt J)as(n & N0 & P & G).
change(room(set_var key v s))with(room s)in P.
exists(statement_steps(Dec key sh e q)+n);split;[exact(outs_added _ _ _ _ N0)|split;[change(statement_steps(Dec key sh e q)+j+owed o1 z<=statement_steps(Dec key sh e q)+n+C*room s);lia|exact G]].
Qed.
Lemma outs_bind key sh f args q a o:
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->paid body a) ->returns_outs q o ->
returns_outs (DecCall key sh f args q) (add_outs (statement_steps (DecCall key sh f args q)+a) o).
Proof.
intros P Q s Re M H r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;stuck].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;stuck].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [b0 r0]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body (set_locals ls (dec_clock s)) (reached_child _ _ _ _ _ _ Re (bound_run key sh f args q s body ls rt En)) M H)as Bd.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o1 z] eqn:B.
assert (Good:o1<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o1 as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;cbn [Qvr.owed resumes] in X;
try solve [injection W as <-;injection E as <- <-;eexists;split;[reflexivity|split;[cbn [Qvr.owed resumes add_outs snd];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;stuck].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;
destruct(Q entry (reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)) Mz (Y eq_refl) o2 y h Qe) as (n & N0 & X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as <- <-;injection W as <-;eexists;split;[exact(outs_added _ _ _ _ N0)|split;[lazymatch goal with |-context[Qvr.owed C o2 ?w]=>change(owed o2 w)with(owed o2 y) end;nia|exact Y2]].
Qed.
 
Lemma call_least n h r:exists m,out_price (call_outs n h) r=Some m /\n<=m.
Proof. destruct r;cbn;eexists;(split;[reflexivity|lia]). Qed.
Lemma call_handled n h r m:out_price h r=Some m ->exists x,out_price (call_outs n h) r=Some x /\n+m<=x.
Proof. destruct h as[[a|] b],r;cbn;intro E;try discriminate E;injection E as <-;eexists;(split;[reflexivity|lia]). Qed.
Lemma outs_call kind f args a h:
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->paid body a) ->writes_other_heap(panLang.Call kind f args)=true ->
(forall dst tag key p,kind=Some(dst,Some(tag,(key,p))) ->returns_outs p h) ->
returns_outs (panLang.Call kind f args) (call_outs (statement_steps (panLang.Call kind f args)+a) h).
Proof.
intros P Pure Hd s Re M H r t k E good W.
assert(Reduce:(exists dst tag key p x (u:state 64 F) j i,kind=Some(dst,Some(tag,(key,p))) /\reached p x p x /\True /\
evaluate(p,x)=(r,t) /\source_work statement_steps p x=Some i /\reached root start p x /\mapped x /\has_heap x /\
k=statement_steps(panLang.Call kind f args)+(j+i) /\j+C*room x<=a+C*room s) \/
(k+owed r t<=statement_steps(panLang.Call kind f args)+a+C*room s /\(resumes r=true ->has_heap t))).
2:{ destruct Reduce as[(dst & tag & key & p & x & u & j & i & Kd & _ & _ & Ev & Wk & Rx & Mx & Hx & -> & Le)|(X & Y)].
- destruct(Hd _ _ _ _ Kd x Rx Mx Hx r t i Ev good Wk)as(m & M0 & X & Y).
destruct(call_handled (statement_steps (panLang.Call kind f args)+a) h r m M0)as(y & Y0 & Ly);exists y;split;[exact Y0|split;[lia|exact Y]].
- destruct(call_least (statement_steps (panLang.Call kind f args)+a) h r)as(y & Y0 & Ly);exists y;split;[exact Y0|split;[lia|exact Y]]. }
destruct kind as[[dst [[tag [key p]]|]]|].
2,3:right;refine(eq_rect _ (fun v=>k+owed r t<=v+C*room s /\_) (paid_call C root start _ f args a 0 P Pure _ s Re M H r t k E good W) _ _);[intros;discriminate|lia].
pose proof E as E0;pose proof W as W0.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
 
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|right;injection W as <-;injection E as <- <-;split;[cbn [Qvr.owed resumes];lia|discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|right;injection W as <-;injection E as <- <-;split;[cbn [Qvr.owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [b0 r0]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body (set_locals ls (dec_clock s)) (reached_child _ _ _ _ _ _ Re (called_run _ f args s body ls rt En)) M H)as Bd.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn [Qvr.owed resumes] in X;
try solve [right;injection W as <-;injection E as <- <-;split;[cbn [Qvr.owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- right;assert(W1:Some(statement_steps(panLang.Call (Some(dst,Some(tag,(key,p)))) f args)+(j+0))=Some k)by exact W;rewrite N.add_0_r in W1;injection W1 as <-;clear W W0.
destruct(negb _) in E;[injection E as <- <-;split;[cbn [Qvr.owed resumes];lia|discriminate]|].
destruct dst as[[kd name]|];[|injection E as <- <-;split;[cbn [Qvr.owed resumes];change(room(set_locals (locals s) z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|split;[cbn [Qvr.owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low & Al);destruct kd.
+ split;[lazymatch goal with |- ?l+_ <= ?w=>change(l+C*room z<=w) end;nia|intros _;exists low;exact Al].
+ assert(Ne:name<>strlit "heap_ptr").
{ unfold writes_other_heap in Pure;cbn [keeps_key] in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn [destination_ok] in D;apply bool_decide_spec in D;congruence. }
destruct(room_pointer low z Al)as(hp & Hp & Rz).
lazymatch goal with |-context[Qvr.owed C _ ?u]=>assert(Au:allocated_through(w2n hp)(globals u))by
(destruct Hp as(h0 & H0 & B0);exists h0;split;[change(FLOOKUP(globals z |+ (name,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);
pose proof(room_floor _ u Au)as Ru end.
split;[cbn [Qvr.owed resumes];nia|intros _;eexists;exact Au].
- destruct(bool_decide(eid=tag)) eqn:Tag;[apply bool_decide_spec in Tag;subst tag|
right;injection W as <-;injection E as <- <-;split;[cbn [Qvr.owed resumes];change(room(empty_locals z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid) as [shape|] eqn:Sh;[|right;injection W as <-;injection E as <- <-;split;[cbn [Qvr.owed resumes];lia|discriminate]].
destruct(_ && _)%bool eqn:Hv in E;rewrite Hv in W;[|right;injection W as <-;injection E as <- <-;split;[cbn [Qvr.owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as [T1 V];apply bool_decide_spec in T1.
rewrite <-?source_work_unfold in W.
lazymatch type of E with evaluate(_,?entry)=_=>
destruct (source_work_total statement_steps p entry) as [i Hw];
left;exists dst,eid,key,p,entry,entry,j,i;split;[reflexivity|split;[apply reached_root|split;[exact Logic.I|split;[exact E|split;[exact Hw|
split;[exact(reached_child _ _ _ _ _ _ Re (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V))|split;[exact Mz|split;[exact(Y eq_refl)|split;[|change(room entry)with(room z);lia]]]]]]]]];
change(source_work statement_steps p entry)with(source_work statement_steps p entry)in W;rewrite Hw in W;injection W as <-;reflexivity end.
Qed.
End Rate.
 
Section Quote.
Variables (plain:prog 64->option N) (prices rate:mlstring->option N).
Definition atom_outs p:option outs:=match QaRc.row_quote plain prices rate 400%nat p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Definition lift2 (g:outs->outs->outs) a b:=match a,b with Some x,Some y=>Some(g x y)|_,_=>None end.
Fixpoint exit_quote (p:prog 64):option outs:=match p with
|Seq a b=>lift2 seq_outs (exit_quote a) (exit_quote b)
|If _ a b=>option_map (add_outs (statement_steps p)) (lift2 join_outs (exit_quote a) (exit_quote b))
|Dec _ _ _ b=>option_map (add_outs (statement_steps p)) (exit_quote b)
|DecCall _ _ f _ b=>match callee_price prices rate f with Some n=>option_map (add_outs (statement_steps p+n)) (exit_quote b)|None=>atom_outs p end
|panLang.Call (Some(_,Some(_,(_,h)))) f _=>if writes_other_heap p then match callee_price prices rate f,exit_quote h with Some n,Some o=>Some(call_outs (statement_steps p+n) o)|_,_=>None end else None
|_=>atom_outs p end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->reached_budget root start p n.
Hypothesis prices_ok:reached_env root start prices.
Hypothesis rate_ok:paid_env C root start rate.
Lemma atom_outs_ok p o:atom_outs p=Some o ->returns_outs C root start p o.
Proof.
unfold atom_outs;destruct(QaRc.row_quote _ _ _ _ p)as[n|]eqn:Q;[|discriminate];intro E;injection E as <-.
pose proof(QaRc.row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok _ p n Q)as P.
destruct(ends p)eqn:L;[exact(paid_leaves C root start p n L P)|exact(paid_outs C root start p n P)].
Qed.
Theorem exit_quote_ok:forall p o,exit_quote p=Some o ->returns_outs C root start p o.
Proof.
fix rec 1;intros p o Q;destruct p;try exact(atom_outs_ok _ _ Q);cbn [exit_quote] in Q.
- destruct(exit_quote p)as[a|]eqn:Qa;[|discriminate Q];injection Q as <-;exact(outs_dec C _ _ _ _ _ _ _ (rec _ _ Qa)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(outs_seq C _ _ _ _ _ _ (rec _ _ Qa) (rec _ _ Qb)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(outs_if C _ _ _ _ _ _ _ (rec _ _ Qa) (rec _ _ Qb)).
- destruct o0 as[[dst [[tag [key h]]|]]|];try exact(atom_outs_ok _ _ Q).
lazymatch type of Q with (if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q] end.
destruct(callee_price prices rate _)as[n|]eqn:Qa;[|discriminate Q];destruct(exit_quote h)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-.
refine(outs_call C _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Qa) Pure _);intros d tg ky p0 E;injection E as <- <- <- <-;exact(rec _ _ Qb).
- destruct(callee_price prices rate _)as[n|]eqn:Qa;[|exact(atom_outs_ok _ _ Q)].
destruct(exit_quote p)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(outs_bind C _ _ _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Qa) (rec _ _ Qb)).
Qed.
Definition exit_price p:=option_map worst (exit_quote p).
Theorem exit_price_ok p n:exit_price p=Some n ->returns_paid C root start p n.
Proof. unfold exit_price;destruct(exit_quote p)as[o|]eqn:Q;[|discriminate];intro E;injection E as <-;exact(outs_worst C root start p o (exit_quote_ok p o Q)). Qed.
End Quote.
End QdOL.

Module QdOM.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.

Import QaQD Qbhv QaMU Qayq Qati QaD6.


Import QaqF QaUc Qaob QbfK Qau.


Import Qa6r Qgz.
Import QbO2 QcE Qhx QaM QdV QcM QaF QaN.
Local Abbreviation row:=Qapg.bloom_log_row.
Local Abbreviation rows:=Qapg.bloom_rows.

Import Qb7U Q0T Qfz QD9 QKx Q0H Qaza QboW QtR.
Import Qbu3 QbKh Qac0 Qi9.
 
Definition topics_at_most {F}(s:state 64 F) m:=forall v u n,eval s row_lookup=Some v ->
evaluate(address_add,set_var(strlit "log")v s)=(None,u) ->eval u nt_lookup=Some n ->
exists nt,n=ValWord nt /\w2n nt<=m.
Theorem exact_count {F}(s:state 64 F)hp out st pad front data i n:
bloom_setup s hp out st pad front ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
i<n ->row_limits s data n ->receipt_source front out (log_record_at s data i+n2w 16)%w ->
topics_at_most s (w2n(QbE.load_table(memory s)(log_record_at s data i) 16)).
Proof.
intros(M & O & H & S & Hi & Cap & Fit) P I Active (_ & Rows) (High & Free) v u z Read Run Field.
pose proof(budget_read s data i v P I Read)as ->.
set(row:=log_record_at s data i)in *;set(a:=(row+n2w 16)%w)in *.
set(b:=set_var(strlit "log")(ValWord row)s)in *.
assert(Ob:has_word b(strlit "out")out)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:has_word u(strlit "log")row).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & t & Args & Look & Exec & _ & ->).
unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:Qapg.bloom_inv s hp out st pad front a u).
{ refine(Qapg.bloom_add s hp out st pad front a Hi Cap High ltac:(lia) Lo (QaxE.log_field 0) 20 ltac:(vm_compute;reflexivity) b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:QaMU.bloom_inv s hp out st pad front a u).
{ refine(QaMU.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (QaxE.log_field 0) 20 ltac:(vm_compute;reflexivity) b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(QbE.load_table(memory s)row 16);split;[|exact(N.le_refl _)].
rewrite(budget_field u row 16 z L Field);unfold QbE.load_table;unfold a in Keep;rewrite Keep;reflexivity.
Qed.

Lemma few_topics {F}(s:state 64 F)nt m:mapped s ->has_word s(strlit "nt")nt ->
has_word s(strlit "j")(n2w 0) ->w2n nt<=m ->m<=1048576 ->Qfz.work_at s topic_walk (4+1000004*m).
Proof.
intros M Nt J Le Small r t k E Good W.
pose proof(signed_variable_loop s(strlit "j")(strlit "nt")topic_round nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F) M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*log_visits nt)in B.
pose proof(log_visits_count nt m Le ltac:(change(2^63)with 9223372036854775808;lia));lia.
Qed.
Lemma work_shift p:forall a b,declaration_work p (a+b)=declaration_work p a+b.
Proof. induction p;intros;cbn [declaration_work];try lia;rewrite IHp;lia. Qed.
Definition row_base:=declaration_work Qapg.bloom_log_row (1+(1000000+declaration_work row_suffix (1+(4+4)))).
Theorem sized_row {F}(s:state 64 F) m:mapped s ->topics_at_most s m ->m<=1048576 ->
Qfz.work_at s Qapg.bloom_log_row (row_base+1000004*m).
Proof.
intros M Count Small.
assert(Eq:row_base+1000004*m=declaration_work Qapg.bloom_log_row (1+(1000000+declaration_work row_suffix (1+((4+1000004*m)+4))))).
{ unfold row_base;replace(1+(4+1000004*m+4))with((1+(4+4))+1000004*m) by lia;rewrite(work_shift row_suffix (1+(4+4)) (1000004*m)).
generalize(declaration_work row_suffix (1+(4+4)))as a;intro a;replace(1+(1000000+(a+1000004*m)))with((1+(1000000+a))+1000004*m) by lia;rewrite(work_shift Qapg.bloom_log_row (1+(1000000+a)) (1000004*m));reflexivity. }
rewrite Eq;set(k:=declaration_work row_suffix (1+((4+1000004*m)+4))).
rewrite whole_row;apply declaration_work_sound;intros v V.
apply seq_work_after;[intros r t j;apply(address_add_price F);exact M|].
intros u Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mu.
unfold k;apply declaration_work_sound;intros n N0 z[= <-].
destruct(Count v u n V Run N0)as(nt & -> & Le).
apply seq_work_after.
- apply(few_topics _ nt);[exact Mu| | |exact Le|exact Small];unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(mapped_preserved _ _ _ _ Step Mu).
Qed.
Lemma row_base_small:row_base+4<=40000*64.
Proof. vm_compute;discriminate. Qed.
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
bloom_setup s hp out st pad front /\ log_layout s logs(receipt_source front out) /\
log_count_at s logs=n /\ has_word s(strlit "p")(log_data_at s logs) /\
has_word s(strlit "n")(n2w n) /\ exists i,i<=n /\has_word s(strlit "i")(n2w i) /\fuel=n-i.
Definition size_inv {F}(s:state 64 F)hp out st pad front logs n (total m:N):=
bloom_setup s hp out st pad front /\ log_layout s logs(receipt_source front out) /\
log_count_at s logs=n /\ has_word s(strlit "p")(log_data_at s logs) /\
has_word s(strlit "n")(n2w n) /\ exists i,i<=n /\has_word s(strlit "i")(n2w i) /\
log_budget s(log_data_at s logs)n=total /\m=40000*(total-log_budget s(log_data_at s logs)i).
Lemma budget_grows {F}(s:state 64 F) d i n:i<=n ->log_budget s d i<=log_budget s d n.
Proof.
intro L;replace n with(i+(n-i)) by lia;generalize(n-i) as e;intro e;rewrite <-(N2Nat.id e);induction(N.to_nat e)as[|k IH];[rewrite N.add_0_r;lia|].
rewrite Nat2N.inj_succ,<-N.add_1_r,N.add_assoc,budget_next;lia.
Qed.
Lemma budget_memory {F}(s t:state 64 F) d n:memory t=memory s ->log_budget t d n=log_budget s d n.
Proof.
intro E;rewrite <-(N2Nat.id n);induction(N.to_nat n)as[|k IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r,!budget_next,IH;unfold row_size_at,log_record_at;rewrite E;reflexivity.
Qed.
Lemma sized_rows {F}(s:state 64 F)hp out st pad front logs n total m:
size_inv s hp out st pad front logs n total m ->Qfz.work_at s rows (4+m).
Proof.
intros Init r t k E Good W.
refine(N.le_trans _ (4+0+m) _ (spent_loop_work statement_steps (Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n"))) row
(fun s fuel=>size_inv s hp out st pad front logs n total fuel) 0 _ m s r t Init E Good k W) _);[|lia].
intros x fuel flag res u (Setup & Layout & Len & P & Nn & i & Le & I & Tot & ->) G NZ Live B Ok h Work.
pose proof Layout as(D & C & Bounds & Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(eval_cmp_less x (Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n) I Nn)as Guard.
rewrite small_lt_warm in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as <-;contradiction].
pose proof(sized_row (dec_clock x) _ (proj1 Setup)
(exact_count (dec_clock x) hp out st pad front (log_data_at x logs) i n Setup P I L Bounds (proj1(proj2(Cells i L)))) (proj1(proj2 Bounds i L)) res u h B Ok Work)as Row.
change(memory(dec_clock x))with(memory x)in Row;change(log_record_at(dec_clock x)(log_data_at x logs)i)with(log_record_at x(log_data_at x logs)i)in Row.
pose proof(budget_next x (log_data_at x logs) i)as Next;unfold row_size_at in Next;cbv zeta in Next.
pose proof(budget_grows x (log_data_at x logs)(i+1)n ltac:(lia))as Grow;rewrite Tot in Grow.
pose proof row_base_small as Base;unfold QbE.load_table in *.
destruct res as[v|];[pose proof(byte_flow_sound row eq_refl _ _ _ B)as Fl;destruct v;try contradiction;lia|].
destruct(row_step_frame (dec_clock x) u hp out st pad front Setup B)as(Su & Keep).
destruct(log_layout_frame x u logs _ Layout Keep)as(LayoutU & _).
assert(Cn:log_count_at u logs=log_count_at x logs)by(unfold log_count_at,QbE.load_table;rewrite Keep by exact C;reflexivity).
assert(Cp:log_data_at u logs=log_data_at x logs)by(unfold log_data_at,QbE.load_table;rewrite Keep by exact D;reflexivity).
assert(Same:forall j,j<=n ->log_budget u(log_data_at x logs)j=log_budget x(log_data_at x logs)j).
{ intros j Lj;rewrite <-(N2Nat.id j) in *;induction(N.to_nat j)as[|q IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r in *;rewrite !budget_next,IH by lia;f_equal.
destruct(Cells (N.of_nat q) ltac:(lia))as(C1 & C2 & C3);cbv zeta in C2,C3.
unfold row_size_at,log_record_at,QbE.load_table in *;cbv zeta;rewrite(Keep _ C1);change(memory(dec_clock x))with(memory x);rewrite(Keep _ C2),(Keep _ C3);reflexivity. }
exists(40000*(total-log_budget x(log_data_at x logs)(i+1)));split;[lia|split;[|change(statement_steps(While _ _))with 4;lia]].
unfold size_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold has_word;rewrite(framed_sound (strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold has_word;rewrite(framed_sound (strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|split;[rewrite Same by lia;exact Tot|rewrite Same by lia;reflexivity]]].
pose proof(nested_stride_sound (strlit "i")row 1 eq_refl (dec_clock x)(n2w i) I)as Nxt.
rewrite B in Nxt;rewrite <-word_add_n2w;exact Nxt.
Qed.
Definition clear_bloom:=dynamic_clear(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match function_body guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@fine_budget F statement_steps clear_bloom 1000000.
Proof.
refine(goes_budget F sharp_log_table 4 _ [] _ (sharp_log_table_ok F) _).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,dynamic_clear,loc;open_step;gwalk;try solve[settle|few_bytes].
all:known_prices;unfold after in *;lia.
Qed.
Lemma bloom_return F:@fine_budget F statement_steps (panLang.Return(Const(n2w 0))) 2.
Proof.
refine(goes_budget F [] 2 _ [] _ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qayq.
Lemma count_by_budget {F}(s:state 64 F) logs:
64*log_count_at s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,log_budget.
generalize (log_data_at s logs) as d;intro d.
generalize (log_count_at s logs) as n;intro n.
rewrite <-(N2Nat.id n) at 1.
induction (N.to_nat n) as [|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn [row_prefix];unfold row_size_at;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
bloom_setup s hp out st pad front ->has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front out) ->
receipt_budget s logs<=w2n heap_limit ->
Qfz.work_at s (function_body guestFn_logs_bloom) 118120000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=118120000000000-2000000).
assert(Q:Qfz.work_at s (Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply seq_work_after;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Lu:has_word u(strlit "logs")logs)by(unfold has_word;rewrite L;exact Logs).
assert(Preserve:forall a,receipt_source front out a ->memory u a=memory s a).
{ intros a (_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(log_layout_frame s u _ _ Data Preserve)as(Layout & Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n heap_limit)with 2952790016 in Budget.
apply declaration_work_sound;intros n Nv p Pv i [= <-].
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 8) Lu)(QbE.loaded_word _ _) Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:has_word d(strlit "logs")logs)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval d _ _ (n2w 0) Ld)(QbE.loaded_word _ _) Pv)as PE.
change(p=ValWord(log_data_at u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(log_data_at u logs))d)).
assert(Init:size_inv head hp out st pad front logs (log_count_at u logs)(log_budget head (log_data_at u logs)(log_count_at u logs))(40000*(log_budget head (log_data_at u logs)(log_count_at u logs)-log_budget head (log_data_at u logs) 0))).
{ assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Su:keccak_scratch_layout u st pad front)by(unfold keccak_scratch_layout;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold log_count_at;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]]. }
apply(seq_work_after rows (panLang.Return(Const(n2w 0))) head cost 2).
- intros r t j E Good W;pose proof(sized_rows _ _ _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
pose proof(budget_memory u head (log_data_at u logs)(log_count_at u logs) eq_refl)as Hb;change(log_budget u (log_data_at u logs)(log_count_at u logs))with(receipt_budget u logs)in Hb;rewrite Same in Hb;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(mapped_preserved _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _ (Q r t j E Good W) _);vm_compute;discriminate.
Qed.
End QdOM.

Module QcK8.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.

Import QaQD Qbhv QaMU Qayq Qati QaD6.


Import QaqF QaUc Qaob QbfK Qau.


Import Qa7 QJ Qat QaOY QaQD.

Import QbO1 QdOM Qa6r Qfz.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qfz.work_at (set_locals ls(dec_clock en)) p 118120000000000.
Import Qayq.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
w2n buf<=w2n hp ->has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
receipt_budget s logs<=w2n heap_limit ->
lreach (receipt_bloom_scope g yes no) s receipt_bloom_call en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(lexical_alloc s en (strlit "bloom")(Const(n2w 256)) _ 256 hp M H Fit ltac:(vm_compute;reflexivity) eq_refl R)
as(b & Mb & L & Mem & Hb & Room & Top & Body & G).
pose proof(bloom_lexical_site _ _ _ _ _ Body)as ->.
assert(Ob:has_word en(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:has_word en(strlit "logs")logs)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:keccak_scratch_layout en st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh (vs & Args & Look & _).
cbn [OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qfz.work_at ?e _ _=>set(entry:=e)end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
refine(priced_bloom entry _ hp st pad front logs (conj Mb(conj O(conj Hb(conj Layout(conj Top(conj (N.le_trans _ _ _ Fit Cap) Room)))))) B _ _).
all: destruct(log_layout_frame s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D & C & Bounds & Cells) & Same).
2: rewrite Same;exact Budget.
assert(Shift:forall a,receipt_source front buf a ->receipt_source front hp a).
{ intros a (Hi & Free);split;[exact Hi|unfold log_cell_free in *;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P & A & Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QcK8.

Module QdON.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.
Import QaQD QaxE Qbku.

Import QaqF Qbv0 Qati Qayq QaD6.
Import QbFh QbO1 QcK8 Qa7.

Theorem lexical_fields {F}(s t:state 64 F) buf hp st pad front guard g yes no logs:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no) s receipt_bloom_call t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(QdS.lreach_seq _ _ _ _ _ Run)as[(Bad & _)|[Bad|(u & Status & Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(QdS.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Bad|(v & Advance & Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(status_frame s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(QdS.lreach_seq _ _ _ _ _ Tail2)as[(Bad & _)|[Bad|(x & Word & Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(QdS.lreach_seq _ _ _ _ _ Tail3)as[(Bad & _)|[Bad|(y & Inc & Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
assert(Lv:has_word v(strlit "logs")logs)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:has_word y(strlit "logs")logs)by(unfold has_word;rewrite(framed_sound(strlit "logs")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,receipt_source front buf a ->memory y a=memory s a).
{ intros a (_&Free);unfold log_cell_free in Free;rewrite Area by lia;apply W;lia. }
destruct(log_layout_frame s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout (proj1 Room) Ly DataY ltac:(rewrite Eq;lia) Scope).
Qed.
End QdON.

Module QdOO.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.
Import QaQD QaxE Qbku.
Import Qbv0 Qbl QnO.

Import QM6 QbFh Qati Qayq QaqF QaD6.

Import QbO1 QcK8 QdON Qa7 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F) hp st pad front logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front hp) ->
lreach (function_body guestFn_encode_receipt) s receipt_bloom_call t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(QdS.lreach_deccall _ _ _ _ _ _ _ _ Run)as[(Bad & _)|(pc & ls & sh & val & mid & (vs & Args & Look & _) & Bound & _ & Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(logs_bound_return entry mid logs val Le (proj1(proj2(proj2 Re))) Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:has_word b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b receipt_alloc_size=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold receipt_alloc_size;cbn [eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(lexical_alloc b t (strlit "buf")receipt_alloc_size _ (receipt_budget s logs+400) hp Mb Hb Fit Small Sz Alloc)as(c & Mc & Lc & Mcb & Hc & Room & Top & Body & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qlr.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(start & Read & Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qlr.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad & _)|(p & Read & Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(Qlr.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad & _)|(w & _ & Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair) head receipt_bloom_call t)in Fields.
assert(Lh:has_word head(strlit "logs")logs).
{ unfold head,d,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,receipt_source front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(log_layout_frame s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia) Layout A P Lh Rh ltac:(lia) Fields).
Qed.
End QdOO.

Module QdOP.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv QcS Qa9 Qaf.
Import Qax Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Import QyS QM6 QH8 Qij Qah QbT Qap QK4 QjU QaG.

Import QvS QavN QbdE QaqF Qati.

Import Qbb7 QcIR QdOO QcK8.
Theorem receipt_bloom_bound {F}(s en:state 64 F) out:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
receipt_log_inputs en ->
forall t,reached (function_body guestFn_encode_receipt)en (function_body guestFn_logs_bloom)t ->
Qfz.work_at t (function_body guestFn_logs_bloom) 118120000000000.
Proof.
intros M Floor (Physical & Layout) At Inputs t Path.
destruct(encoder_entry_heap s out M Floor en At)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(bloom_at_encoder en t (proj1 Me) Path)as(u & ls & rt & Lex & Ent & ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdOP.

Module Qc8Z.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QEw QaN QaF QfZ Qay Qdv Qcd QaiS QU5 QXv QbA QGW QS6 Qa0 Qbm QaiH Q9X Qcj QcR Qb3 QpU QtE QEN Qms QdX QkJ QIj QRd QG3 QM5 QbN QdK Qbx Q0K Qcy QGp QS5 QTB Qfd Qcs QcH Qie QcA Qwo QqZ Qkr QaR Qcz QuQ QeX Qaq QU6 QmM QAr Qpb Qh5 Qdd QeO QyM QUW QrQ QbX QrY QlE QpC QcB Qs1 Qdi QiX QqT QLq Qka Qa2 QaD QaX QXn Qo0 QeC Qjr Qs9 QhZ QTu QJ9 Qzp QaA QtU Q7a QtY Qey QoR Qkc Q7I QlO QsH Qby Q2G QF9 QOv Qmf QoX Qj1 Qlg QnH QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qgn Qh4 Qr9 QrA QlR Qn0 Q7A QQL QOW QbG Quh Qkm QCB QbH Q8H Qb0 Qfe QBm Qzm Qxn QvQ QpF QQw Q8N QJT Qni QRk QM4 QOd QaAX Qa1C Q1T QaVt Qa0h Qqw QmA Qa1B QaHW Qat Qce QaG QbP QaC QfS QeY Qdj QcD Qba QaI Qbs Qch Qjd Qf3 QbJ Qga QfH QbZ Qem QHe QafX QaM QjM QiO Qio QeZ Qb6 Qbu Qbl Qt5 QeR QbC Qbo QbK Qao QhW QakP QtA QES Qo4 QaG7 QaX5 QK4 QkD Qaqu Qoo Qv9 Qa1K QJG QaMx Qfq Qaj QH8 QavN QaQP QaN9 Qaj2 QarC QdL QpL QbS ProtectedGlobal QaAo QvS Qbt Qx1 Qa2Q QaGT Qo9 QWS QyF QUa QjG Qh2 QjF QTS Qaks QaXu QaR4 QkL QbL QbV Qdh Q2g Qcx QkM QhU Q3O Qvb Q3D Qb7 QY Qah QZM Qap QaT QcP Qtl Qp3 QNF Qab QjS Qc9 QFH QFw Qam Qad QsN QcJ Qcc QYd QT1 Qew Qcb Qbb Qbr QjU QkX QZU Qhc QhX QjK QdW Qau Q5P Q5F Qdo QmB QhL QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qg0 Qae Qpa Q3P Qag Qik QE7 Qac QVV Qbj Qbq Qbc QHD Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70 Q4U Q1Q QbT QaY Qak8 QlG QadR Qim Qhq QVD QaQ Qh1 Qpm QqS QhY Qjm QapQ Qkf Qha Qgo QkF QZI Qagu Qars QabT QasG Qaq4.
Import QfO.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai QaL Qan QbY QaV Qax QaB QvP Qa5 QbB QiT QcI QcZ Qbi QcK Qck QyS Qbb7 QaH QaO Qdx QBb QMc Q2H.
Import Qaf Qda Qd8 QabE QcN QMG.
Import Basic HostMemory.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QOX QVO Qt4 QC1 QatH.
Import QbaB Qbcg.
Import QdOP QcKG Qchn QaKV QKe QUS Q19 QdD Qxh QYr Qao.
Import QbY Qax Qbr QaV Qan Qaa QiT Qa5 QvP Qbu Qa3B.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(function_body guestFn_encode_receipt).
Import Qcio Qc8W QaF Qayq Qati QvS Qbb7.
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",118120000000000);(strlit "encode_logs",enc_price)].
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match counted_quote (full_over receipt_table) 2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=statement_steps enc+(bound_charge+rest_price).
Lemma receipt_computed:counted_quote (full_over receipt_table) 2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en (function_body guestFn_logs_bloom)t ->Qfz.work_at t (function_body guestFn_logs_bloom) 118120000000000) ->
reached_budget enc en rest rest_price.
Proof.
intro Bloom;refine(reached_counted_quote enc en _ 2 (full_over_ok enc en receipt_table _) rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn [fst snd] in *.
- assert(E:p=function_body guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=function_body guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply everywhere_reached,enc_work.
Qed.

Lemma price_encoder {F}(en:state 64 F) logs safe:mapped en ->has_word en(strlit "logs")logs ->log_layout en logs safe ->
reached_budget enc en rest rest_price -> Qfz.work_at en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn [extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(live_bound_call (strlit "bound") One (strlit "logs_encoded_bound") _ rest bound_charge rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame en entry logs _ Rows ltac:(intros;reflexivity))as(Re & _).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(cost_bound entry logs M Le (proj1 Limits))|].
intros val u Run;destruct(logs_bound_return entry u logs val Le Limits Run)as(-> & _).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(mapped_preserved _ _ _ _ Run (M:mapped entry)).
Qed.
Theorem covered_receipt:covered_budget enc receipt_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (receipt_callers_all covered_facts covered_histories)));intros input ctxt s0 k (Facts & Callers).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en (proj1 M) At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
destruct(encoder_entry_heap caller out (path_mapped _ _ _ _ M Rc) Floor en Way)as(hp & H & Low & Hi).
destruct(Inputs I en Way hp H Hi)as(logs & L & Rows).
refine(price_encoder en logs _ Me L Rows (receipt_work en _) r t j E Ok W).
exact(receipt_bloom_bound caller en out (path_mapped _ _ _ _ M Rc) Floor Sponge Way (Inputs I en Way)).
Qed.


Print receipt_price.
End Qc8Z.

Module QcK9.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qaj QaD Qcg QQ9 Qaf QaU Qat QZ Qag Qbl Qf8 QCE Qba QU QY Qsh QcM Qbt Qac QaM Qau QaY Qauj Qbx Qcu QFa QaL QcA QaA Qa0 Qoi QaE QaG Qae QaI Quy QBQ QoG QaC0 Qar QoW Qbj Qa2 QbY QaV Qax Qan Qcl QiL QaoY ProtectedGlobal Qah QnY Qa21 QaNn QaPU QaMz QaF QaN Qab Qbm.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg QEz QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qabq.
Import QC1 QaUl Qapa Qxh QaJN QPO QYr Q1q QaS6 QaNR Qadi QaCO QaUm Qt4 QBM Qvt QxI QGN.
Open Scope N_scope.
Import Qb3 Qhi QaCO QaYt QaI9 QvT Qbs QGN Qaa QdD QuI QEz QQy Qbf QG.
Import QU Qcu QaM QQ Q4E Qaq5 QaV0 QiL Qa22 QaE QaMz QaNn QaPU ProtectedGlobal QcE QaF QaN QgH QbW Qgw.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 

Definition restore_list:list(mlstring*N):=[(strlit "htab_set",QcKz.setter_price);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match normal_quote (listed restore_list) journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:normal_quote (listed restore_list) journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=Eval vm_compute in 7+(4+restore_pass)*journal_capacity.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*journal_capacity.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP guest_table(strlit "htab_set")=Some(params_of(strlit "htab_set"),(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP guest_table(strlit "htab_del")=Some(params_of(strlit "htab_del"),(function_body guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(free_layers++free_base)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@normal_env F(listed restore_list).
Proof.
unfold restore_list;refine(put_free _ _ _ _ _ _ _ set_declared (QcKz.setter_ok F)).
refine(put_free _ _ _ _ _ _ _ del_declared(free_env _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed normal_quote htab_set_price normal_lookup.
Theorem set_loop_bound {F} (s t:state 64 F) r k:
mapped s ->evaluate(restore_loop,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps restore_loop s=Some k ->k<=4+(4+restore_pass)*journal_remaining s.
Proof.
intros M E Good W;refine(ranked_fine_work statement_steps journal_guard journal_body
(fun st n=>mapped st /\n=journal_remaining st) restore_pass _ (journal_remaining s) s r t (conj M eq_refl) E Good k W).
intros st n v res u (Map & ->) Guard Nz Pos Run Nt;split.
- intros k' K;exact(normal_quote_sound _ restore_lookup_env _ _ restore_pass_checked (dec_clock st) res u k' Map Run Nt K).
- assert(Positive:0<journal_remaining st).
{ destruct(journal_guard_live st v Guard Nz)as(snap & len & S & L & Less);unfold journal_remaining,has_word in *;rewrite S,L;cbn[ValWord];lia. }
destruct res as [res|];[destruct res|];try exact Positive.
+ exfalso;exact(falls_through_sound journal_body eq_refl (dec_clock st) u _ Run).
+ exists(journal_remaining u);split;[exact(journal_pass_decreases (dec_clock st) u v Map Guard Nz Run)|split;[exact(mapped_preserved _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F) r k:
mapped s ->evaluate(function_body guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps(function_body guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*journal_remaining s.
Proof.
intros M E Good W;change(evaluate(Seq restore_loop(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work statement_steps(Seq restore_loop(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn[work_layer]in W;destruct(evaluate(restore_loop,s))as[[res|] u]eqn:Loop in E,W.
- injection E as <- <-;rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps restore_loop s)as(j & J);rewrite J in W;injection W as <-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*journal_remaining s);lia.
- rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps restore_loop s)as(j & J);rewrite J in W;injection W as <-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate) J);change(1+(j+2)<=7+(4+restore_pass)*journal_remaining s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F) n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=journal_capacity ->journal_remaining s<=journal_capacity.
Proof. intros N Le;unfold journal_remaining;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in
evaluate_decls before guestAst=Some initial ->mapped start ->
reached_budget QG.entry_call start(function_body guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(journal_counter_seeds before initial Decl)as(Count & Cap).
destruct(reached_count_range start(proj1 M)Count) with(p:=function_body guestFn_state_restore)(s:=s)as(n & C & Le).
- intros en Seen _;destruct(reached_room_flow start(proj1 M)Cap _ _ Seen)as(live & Check & Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(reached_count_decrement_positive start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:covered_budget(function_body guestFn_state_restore)capped_restore_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup covered_facts)).
intros input ctxt s0 k (D & Facts);unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
exact(capped_restore _ _ k D M).
Qed.

Print capped_restore_price.
End QcK9.

Module QdOQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.

Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate guest_table root_lookup.
Import Qvr Qau1.
Section Bind.
Context {F:Type} (C:N).
Lemma saving_bind root (start:state 64 F) key sh f args q a b d:
(forall s body ls rt v z,reached root start (DecCall key sh f args q) s -> mapped s ->QJ.entry_call s f args body ls rt -> evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s) ->
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->reached_budget root start body a) ->floor_ok (DecCall key sh f args panLang.Skip)=true ->returns_paid C root start q b ->
returns_paid C root start (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Grow P Ok Q s Re M H r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(floor_room _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn [evaluate_body] in E,D0.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
assert(Body:reached_budget root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [b0 r1]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re (bound_run key sh f args q s body ls rt En))as Rb.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:Bd.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ Bd M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection W as <-;injection E as <- <-;injection D0 as <- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U & _);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn [evaluate_body] in D0;injection D0 as <- <-;destruct(Fl eq_refl)as(U & Y);change(room z<=room s)in U.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;
destruct(Q entry (reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)) Mz Y o2 y h Qe) as (X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
pose proof(Grow _ _ _ _ _ _ Re M En Bd)as G.
pose proof(N.mul_le_mono_l _ _ C G)as Space;rewrite N.mul_add_distr_l in Space.
injection E as <- <-;injection W as <-;split;[change(owed C o2 (set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Bind.
End QdOQ.

Module QcLa.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgg QaL Qcd QcK Qck Qju QaW5.
Definition warm_site (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "aa") && bool_decide(f=strlit "htab_new")
|_=>false end.
Definition warm_tail:=Eval vm_compute in match prefix_target warm_site [] (transaction_after_fresh false) with Some p=>p|_=>panLang.Skip end.
Definition warm_rest:=match warm_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.



Lemma suffix_globals {F} mark p target:prefix_target mark [] p=Some target ->
forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start target u /\evaluate(target,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
induction p;intros Q root start st t ret Reach E;cbn [prefix_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;exists st,t;auto];try discriminate Q.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
exact(IHp Q _ _ _ _ _ (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) Tail).
- destruct (_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|] z]eqn:A.
+ injection E as -> ->;exfalso;exact(all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e H;discriminate H) _ No _ _ _ A).
+ exact(IHp2 Q _ _ _ _ _ (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|] z]eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:QJ.entry_call st m0 l b ls rt)by(exists vs;auto).
exact(IHp Q _ _ _ _ _ (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) Tail).
Qed.
End QcLa.

Module QcLb.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgg QaL Qcd QcK Qck Qju QaW5.
Import QcLa QiE Qf2.
Definition hot (p:prog 64):=match p with
|DecCall k _ f _ _=>(bool_decide(k=strlit "aa") || bool_decide(k=strlit "ak")) && bool_decide(f=strlit "htab_new")
|_=>false end.
Lemma hot_tables: forallb(excluded_entry hot arena_family)(functions guestAst)=true /\
forallb(excluded_entry hot init_only)(functions guestAst)=true /\
excludes_site hot init_only first_initializer=true /\
forallb(excluded_entry hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis P:saved_pair_words QG.entry_call start 0.
Lemma next_hot p (s t:state 64 F) h ret q:
check_marks [] p=true ->writes_other_heap p=true ->excludes_site mem_init_mark after_memory_init p=true ->
prefix_target hot [] p=Some q ->hot q=true ->
reached QG.entry_call start p s ->heap_at s h ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached QG.entry_call start q u /\ heap_at u ptr /\ w2n h<=w2n ptr /\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At (H & Al & Low & High) E.
destruct(suffix_globals _ _ _ Cut _ _ _ _ _ (reached_root p s) E)as(u & last & Visit & Run & G).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ At).
set(low:=w2n h).
assert(Init:allocated_through low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1 & A2 & A3 & A4).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
pose proof(reached_pointer_property p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved)
hot A4 Init Pure _ _ Visit Target (N.le_0_l _))as Floor.
change(allocated_through low(globals u))in Floor.
destruct Floor as(ptr & Ptr & Bound & Top).
assert(Ar:guest_arenas u).
{ refine(paired_source_arena hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site (N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp & fp & sp & (Hh & _ & _) & (_ & _ & _ & _ & _ & Ah & _ & _)).
change(heap_ptr_at u ptr)in Ptr.
assert(hp=ptr)by(unfold heap_ptr_at in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr (conj Ah (conj (N.le_trans _ _ _ Low Bound) Top))).
Qed.
End Rows.
End QcLb.

Module Qc80.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgg QaL Qcd QcK Qck Qju QaW5.

Definition binding k n half q:=DecCall k One(strlit "htab_new")(constructor_operands n half)q.
Lemma bind_growth {F} root (start s t:state 64 F) k n stride half q ret h:
table_constructor_ok n stride half=true ->mapped s ->heap_at s h ->
reached root start (binding k n half q) s ->
evaluate(binding k n half q,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached root start q u /\ heap_at u ptr /\ w2n h+table_bytes stride half<=w2n ptr /\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ok Ms H At E;unfold binding in *.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & b & ls & rt & val & z & last & A & L & R & New & Site & Tail).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs' & b' & ls' & rt' & val' & z' & last' & A' & L' & New' & Tail' & ->).
rewrite A in A';injection A' as <-. rewrite L in L';injection L' as <- <- <-.
rewrite New in New';injection New' as <- <-. rewrite Tail in Tail';injection Tail' as <-.
cbn[constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),constructor_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(table_grows en z h _ _ _ val Ms H Ok eq_refl eq_refl New)as(h1 & H1 & G1).
do 3 eexists;split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
End Qc80.

Module Qct9.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgg QaL Qcd QcK Qck Qju QaW5.
Import QcLa QiE Qf2.
Import QcLb Qc80 Qxa Qvr.
Definition warm_sites {F} root (start:state 64 F):=forall p s,hot p=true ->reached root start p s ->guest_arenas s.
Lemma hot_here {F} (start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->
warm_sites QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct hot_tables as(A1 & A2 & A3 & A4).
refine(paired_source_arena hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site (N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma saving_space {F} root (start:state 64 F) k sh n stride half q:
warm_sites root start ->
hot(DecCall k sh (strlit "htab_new")(constructor_operands n half) q)=true ->
table_constructor_ok n stride half=true ->
forall s body ls rt v z,reached root start (DecCall k sh (strlit "htab_new")(constructor_operands n half) q) s ->
mapped s ->QJ.entry_call s (strlit "htab_new")(constructor_operands n half) body ls rt ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->room z+table_bytes stride half<=room s.
Proof.
intros Sites Target Ok s body ls rt v z R Ms (vs & A & L & _) New.
destruct(Sites _ _ Target R)as(h & fp & sp & Ptr & O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh & _ & _);destruct O as(Low & Top & _ & _ & _ & Ah & _ & _).
exact(conj Hh(conj Ah(conj Low Top))). }
cbn[constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),constructor_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(table_grows en z h _ _ _ v Ms H Ok eq_refl eq_refl New)as(h1 & H1 & G1).
rewrite(room_at z h1 (proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(room_at s h (proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia.
Qed.
End Qct9.

Module QdOR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QaV QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QbjL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QOY Qa1b QaUk QaYr Qa1c Qbcf QbhN QYt QXj QaM.
Import Qvr QKe QaKV QaRc QRA QUS Q19 Qvt QBM Qar0 QaR8 Qa6s Qao Qb3 QdD.
Import Qaqq QaYu QaIp QbfP QbuS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbKs QchM.

Import QbUU Qctg QchO Qau1.
Import Qb03 QdOQ Qct9 QcLb QaW5 Qbw.
Definition same_operands (args:list(exp 64)) (n h:N):bool:=
match args with
|panLang.Const x::panLang.Const y::nil=> N.eqb (w2n x) n && N.eqb (w2n y) (2*h)
|_=>false end.
Lemma same_correct args n h:same_operands args n h=true ->args=constructor_operands n h.
Proof.
destruct args as[|a l];[discriminate|];destruct a;try discriminate.
destruct l as[|b l];[discriminate|];destruct b;try discriminate.
destruct l;[|discriminate].
cbn[same_operands];rewrite Bool.andb_true_iff,!N.eqb_eq;intros [A B].
unfold constructor_operands;rewrite <-A,<-B,!n2w_w2n;reflexivity.
Qed.
Definition warm_size k sh f args (q:prog 64):option N:=
if hot(DecCall k sh f args q) then
if same_operands args 20 32 then Some 4248 else
if same_operands args 52 8 then Some 1720 else None
else None.
Lemma bind_saving {F} C root (start:state 64 F) k sh f args q a b d:
warm_sites root start ->warm_size k sh f args q=Some d ->
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->reached_budget root start body a) ->
floor_ok(DecCall k sh f args panLang.Skip)=true ->
returns_paid C root start q b ->
returns_paid C root start (DecCall k sh f args q) (statement_steps (DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G;apply saving_bind;unfold warm_size in G.
destruct(hot _)eqn:H;[|discriminate].
assert(Fn:f=strlit "htab_new") by (unfold hot in H;apply Bool.andb_true_iff in H;destruct H as[_ H];apply bool_decide_spec in H;exact H).
subst f.
destruct(same_operands _ _ _)eqn:A in G.
- injection G as <-;apply same_correct in A;subst args.
exact(saving_space _ _ k sh 20 24 32 q S H ltac:(vm_compute;reflexivity)).
- destruct(same_operands _ _ _)eqn:D in G;[|discriminate].
injection G as <-;apply same_correct in D;subst args.
exact(saving_space _ _ k sh 52 56 8 q S H ltac:(vm_compute;reflexivity)).
Qed.
End QdOR.

Module Qcua.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QaV QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QbjL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QOY Qa1b QaUk QaYr Qa1c Qbcf QbhN QYt QXj QaM.
Import Qvr QKe QaKV QaRc QRA QUS Q19 Qvt QBM Qar0 QaR8 Qa6s Qao Qb3 QdD.
Import Qaqq QaYu QaIp QbfP QbuS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbKs QchM.

Import QbUU Qctg QchO Qau1.
Import Qb03 QdOR Qct9.
Section Surcharge.
Variable C:N.
Variables (flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge (p:prog 64):option N:=
match p with
|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a)
(if has_loop pivot a then plain b else surcharge b))
|Dec _ _ _ b=>plus(Some(statement_steps p))(surcharge b)
|DecCall key sh f args b=>match warm_size key sh f args b with
|Some d=>plus(Some(statement_steps p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b)))
|None=>plus(Some(statement_steps p))(plus(match callee_price prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b)) end
|panLang.Call(Some(None,None)) f _=>if bool_decide(f=strlit "incorporate_tx_into_block") then Some(statement_steps p+flat) else None
|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:warm_sites root start.
Hypothesis plain_ok:forall p n,plain p=Some n ->returns_paid C root start p n.
Hypothesis prices_ok:reached_env root start prices.
Hypothesis rate_ok:paid_env C root start rate.
Hypothesis body_ok:returns_paid C root start (function_body guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->returns_paid C root start p (n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply plus_some in Q as(x & y & [= <-] & Q & ->).
eapply paid_mono;[exact(paid_dec C _ _ _ _ _ _ _ (IH _ _ Q))|lia].
- apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
destruct(has_loop pivot p1).
+ eapply paid_mono;[exact(paid_seq C _ _ _ _ _ _ (IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+ eapply paid_mono;[exact(paid_seq C _ _ _ _ _ _ (plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as <-;apply bool_decide_spec in D;subst.
eapply paid_mono;[apply (paid_call C root start _ _ _ (flat+extra) 0)|lia].
+ intros ps body rt H;rewrite incorporated_lookup in H;injection H as <- <- <-;exact body_ok.
+ vm_compute;reflexivity.
+ intros;discriminate.
- lazymatch type of Q with context[warm_size ?key ?sh ?f ?args ?tail]=>destruct(warm_size key sh f args tail)as[d|]eqn:Size end.
{ apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb] end.
injection Qb as <-;unfold flat_call in Qa;lazymatch type of Qa with (if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa] end.
eapply paid_mono;[refine(bind_saving C root start _ _ _ _ _ a (c+extra) d Sites Size _ Fl (IH _ _ Qc))|lia].
intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa). }
apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
rewrite <-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|] eqn:Ca end.
+ injection Qa as <-;exact(paid_bind C _ _ _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with (if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa] end.
refine(Qau1.paid_bind_flat C root start _ _ _ _ _ a (b+extra) _ Fl (IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End Qcua.

Module QdOS.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.

Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate guest_table root_lookup.
Import Qvr QaW5.
Local Opaque evaluate guest_table.
Lemma fresh_room {F}(s mid:state 64 F):
mapped s ->guest_arenas s ->evaluate(QcB.fresh_tx_call,s)=(None,mid) ->
room mid + row_bytes <= room s.
Proof.
intros M (h & fp & sp & Ptr & O) New.
destruct(returning_local_call s mid None _ _ New)as(p & ls & sh & v & fin & (vs & A & L & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),fresh_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(fresh_grows en fin h fp sp v M Ptr O Run)as(h1 & H1 & G1).
assert(Hm:heap_at mid h1).
{ apply(heap_at_frame fin mid h1);[|exact H1].
change(globals(state_frame fin)=globals(state_frame mid));rewrite Frame;reflexivity. }

rewrite(room_at mid h1 (proj1 Hm) (proj2(proj2(proj2 Hm)))).
rewrite(room_at s h (proj1 Ptr) ltac:(pose proof(proj2(proj2(proj2 Hm)));lia)).
pose proof(proj2(proj2(proj2 Hm)));lia.
Qed.

Lemma prefix_credit {F} C root (start:state 64 F) p q a b flat:
returns_paid C root start p a ->returns_paid 0 root start p flat ->
returns_paid C root start q b ->
forall s,reached root start (Seq p q) s ->mapped s ->has_heap s ->
(forall mid,evaluate(p,s)=(None,mid)->room mid+row_bytes<=room s) ->
paid_at C s (Seq p q) (1+N.max a (flat+b-C*row_bytes)).
Proof.

intros P Flat Q s Re M H Grow r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(P s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H)as Ps.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C (Some z) u<=1+N.max a (flat+b-C*row_bytes)+C*room s);lia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(X & Y);cbn [owed resumes] in X.
destruct(Q u (reached_child _ _ _ _ _ _ Re (seq_right_run p q s u L)) (mapped_preserved _ _ _ _ L M) (Y eq_refl) _ _ _ E Nt Hw)as(X2 & Y2).
pose proof(proj1(Flat s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H None u j L ltac:(discriminate) J))as Cost.
pose proof(N.mul_le_mono_l _ _ C (Grow u eq_refl)) as Space;rewrite N.mul_add_distr_l in Space.
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+N.max a (flat+b-C*row_bytes)+C*room s);lia|exact Y2].
Qed.
End QdOS.

Module QcLc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QaV QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QbjL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QOY Qa1b QaUk QaYr Qa1c Qbcf Qcio QYt QXj QaM.
Import Qvr QKe QaKV QaRc QRA QUS Q19 Qvt QBM Qar0 QaR8 Qa6s Qao Qb3 QdD.
Import Qaqq QaYu QaIp QbfP QbuS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbKs QchL.

Import QbUU Qctf Qb8p Qau1.
Import Qb03 QbFX Qxa Qa4Z QaBL Q6H.

Import Qcth Qcti Qctj QOX.
Import Qb1z Qctl QaGc.
Import QbUN QaOI QbFY QchQ QakG Qaov QayV Qb8q.
Import QctJ QcKJ QcKK.
Import QdOL.
Import QcKL QcKP.
Import QbKH Qb8R.
Theorem tx_frame_seed:covered_budget destroy_program destroy_given ->blob_price_fine ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid band_tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) /\
returns_paid band_tx_rate QG.entry_call start (function_body guestFn_set_delegation) signer_flat).
Proof.
intros A C;refine(covered_map _ _ _ (covered_both _ _ (joint_frames_hold A C)(signer_delegation(signing_given_from(budget_within(function_body guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k (R & D);split.
- intros sys Root;exact(R sys Root).
- intros y At My Hy;refine(rate_at low_byte band_tx_rate y _ _ _ _ My Hy (D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.

Import Qb8S QcKX QcKY.
Import QcK0 Qct7 Qaws Qcis Qc8Z.
Import Qct8 QcK1.
 
Definition way_price loops c l p:=exit_price (marked_quote loops c) c (rate_of l) p.
Fixpoint way_table loops (c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with []=>Some l|f::fs=>
match FLOOKUP guest_table f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c ((f,n)::l) fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price marked_quote rate_of.
Theorem way_table_ok loops c names:reached_env root start c ->loops_priced root start loops ->forall l m,paid_env C root start (rate_of l) ->
way_table loops c l names=Some m ->paid_env C root start (rate_of m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn [way_table] in Q;[injection Q as <-;exact R|].
destruct(FLOOKUP guest_table f)as[[ps [p sh]]|] eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|] eqn:W;[|discriminate Q].
refine(IH _ _ (paid_env_put C root start l f n R _) Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as <- <- <-.
exact(exit_price_ok _ c (rate_of l) C root start (marked_quote_ok root start loops c E L) E R p n W).
Qed.
End Table.

Definition sign_tx:list(mlstring*N):=((strlit "state_restore",QcK9.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",merge_heap_price)::check_list).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",signer_flat)]).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match way_table [] (full_over sign_tx) pre_seed chain_names with Some l=>l|None=>[] end.
Lemma pre_rows_are:way_table [] (full_over sign_tx) pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Import QcK2 QcK3.
Definition live_mark (p:prog 64):=if warm_mark p then true else if slots_mark p then true else del_mark p.
Definition live_fee (p:prog 64):=if warm_mark p then QaYu.warm_row+QOY.scan_cost (QOY.below (strlit "i") nal_next) warm_body 16209571203249 (address_limit+1)
else if slots_mark p then QaYu.slots_row+QOY.scan_cost (QOY.below (strlit "i") nkeys_exp) slots_body 16209571203248 slot_room
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee (marked_quote tx_loops (full_over sign_tx)) (full_over sign_tx) (rate_of pre_rows) 400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price [] (full_over sign_tx) [] short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:has_value(row_price [] (full_over sign_tx) [] short_exit) exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(statement_steps merge_incorporation_call+(merge_base+0)+exit_fee).
Import Qcit QcK5 QcK6 QcK7.
Definition small_entry:=Eval vm_compute in 1+(statement_steps builder_incorporation_call+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_byte.
Import Qcua Qct9.
Definition small_quote:=Qcua.surcharge band_tx_rate small_entry pre_plain (full_over sign_tx) (rate_of pre_rows).
Import QdOS QaW5 QaM2 Qay.
Definition first_op:=QcB.fresh_tx_call.
Definition later_op:=transaction_after_fresh false.
Definition first_quote:=row_price [] (full_over sign_tx) [] first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:has_value first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:has_value(small_quote later_op) later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost (first_cost+later_cost-band_tx_rate*22000).
Lemma reduced:forall d,1+N.max first_cost (first_cost+(later_cost+both_bytes*d)-band_tx_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with (1+N.max first_cost (first_cost+later_cost-band_tx_rate*22000));lia.
Qed.
Print small_flat.
Section Transaction.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Qcua.surcharge full_over message_list message_rows row_table way_table exit_price row_price row_quote marked_quote guest_sites tx_loops copy_price warm_price slots_price fixed_price del_price del_paid_price deep_quote.
Theorem both_local:warm_sites QG.entry_call start ->(forall x,reached QG.entry_call start tx_body x ->guest_arenas x) ->List.Forall (given_on QG.entry_call start) message_list ->returns_paid band_tx_rate QG.entry_call start (function_body guestFn_set_delegation) signer_flat ->
row_counts start ->loops_priced QG.entry_call start tx_loops ->reached_budget QG.entry_call start (function_body guestFn_encode_receipt) receipt_price ->
reached_budget QG.entry_call start (function_body guestFn_state_restore) QcK9.capped_restore_price ->
(forall sys s,reached QG.entry_call start tx_body sys ->reached tx_body sys merge_program s ->Qfz.work_at s merge_program merge_heap_price) ->
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid band_tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) ->
returns_paid band_tx_rate QG.entry_call start del_loop del_paid_price ->
forall x,reached QG.entry_call start tx_body x ->mapped x ->has_heap x ->cheap_destroys tx_body x ->
forall d,returns_paid band_tx_rate tx_body x builder_body (low_builder+low_both*d) ->
reached_budget tx_body x merge_program (merge_base+merge_byte*d) ->
paid_at band_tx_rate x tx_body (small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Merge Frames Sweep x Rx Mx Hx Destroy d Builder Cheap.
assert(Gl:List.Forall (given_on tx_body x) sign_tx).
{ apply List.Forall_cons;[refine(QaYu.put_given _ _ _ _ _ _ (budget_inner _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ decl_receipt (budget_inner _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ decl_merge _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply (check_ok _ _ _ M Rx);apply (intrinsic_ok _ _ _ M Rx);apply revised_list_ok;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(given_inner _ _ _ _ Rx a). }
pose proof(full_over_ok tx_body x sign_tx Gl)as E.
assert(Seed:paid_env band_tx_rate tx_body x (rate_of pre_seed)) by exact(put_paid _ _ _ _ _ _ _ decl_frames (Frames x Rx) (put_paid _ _ _ [] _ _ _ delegation_decl (paid_inside _ _ _ _ _ _ _ Rx Rows) (nothing_paid _ _ _))).
pose proof(way_table_ok band_tx_rate tx_body x [] (full_over sign_tx) _ E (List.Forall_nil _) pre_seed pre_rows Seed pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->returns_paid band_tx_rate tx_body x p (live_fee p)).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct rows_computed as(_ & R2 & R3 & _);destruct single_sites as(_ & _ & _ & S4 & S5 & _).
pose proof(full_over_ok QG.entry_call start message_list G)as Orig.
assert(Empty:loops_priced QG.entry_call start []) by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _ (marked_quote_ok _ _ [] _ Orig Empty _ _ (some_value _ _ R2)) s Rs). }
destruct(slots_mark p)eqn:Sl.
{ pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _ (marked_quote_ok _ _ [] _ Orig Empty _ _ (some_value _ _ R3)) s Rs). }
pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Mk)as In;rewrite sweep_site in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->returns_paid band_tx_rate tx_body x p n).
{ exact(deep_quote_ok live_mark live_fee _ _ (rate_of pre_rows) 400%nat band_tx_rate tx_body x (marked_quote_ok tx_body x tx_loops (full_over sign_tx) E (loops_inner _ _ _ _ Rx _ Loops)) E Paid Marked). }
assert(Body:returns_paid band_tx_rate tx_body x (function_body guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:returns_paid band_tx_rate tx_body x short_exit exit_fee).
{ exact(row_price_ok band_tx_rate tx_body x [] (full_over sign_tx) [] short_exit exit_fee E (List.Forall_nil _) (nothing_paid _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:returns_paid band_tx_rate tx_body x merge_exit (small_exit+merge_byte*d)).
{ eapply paid_mono;[refine(paid_seq _ _ _ merge_incorporation_call short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _ (merge_base+merge_byte*d) 0).
+ intros ps body rt H;pose proof decl_merge as D;rewrite H in D;injection D as ->.
exact(paid_flat band_tx_rate tx_body x merge_program (merge_base+merge_byte*d) ltac:(vm_compute;reflexivity) Cheap).
+ vm_compute;reflexivity.
+ intros;discriminate.
- unfold small_exit,merge_incorporation_call;lia. }
eapply paid_mono;[refine(paid_seq _ _ _ builder_incorporation_call merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _ (low_builder+low_both*d) 0).
+ intros ps body rt H;pose proof decl_builder as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_compute;reflexivity.
+ intros;discriminate.
- change small_entry with(1+(statement_steps builder_incorporation_call+(low_builder+0)+small_exit)).
unfold builder_incorporation_call,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,returns_paid c tx_body x first_op first_cost).
{ intro c;exact(row_price_ok c tx_body x [] (full_over sign_tx) [] first_op first_cost E (List.Forall_nil _) (nothing_paid _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:warm_sites tx_body x).
{ intros pp uu h rr;exact(Hot pp uu h (reached_trans _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(Qcua.surcharge_ok band_tx_rate small_entry pre_plain (full_over sign_tx) (rate_of pre_rows) tx_body x (both_bytes*d) LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
pose proof(prefix_credit band_tx_rate tx_body x first_op later_op first_cost (later_cost+both_bytes*d) first_cost
(First _) (First _) Later x (reached_root _ _) Mx Hx (fun mid=>fresh_room x mid Mx (Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X (proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.

Import Qb8q.
Definition both_rate:=band_tx_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price [] (full_over message_list) both_iteration_rows tx_iteration with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:has_value (row_price [] (full_over message_list) both_iteration_rows tx_iteration) both_iteration_flat=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall (given_on QG.entry_call start) message_list ->returns_paid both_rate QG.entry_call start tx_body small_flat ->
returns_paid both_rate QG.entry_call start tx_iteration both_iteration_flat.
Proof.
intros G P;refine(row_price_ok both_rate QG.entry_call start [] (full_over message_list) both_iteration_rows tx_iteration both_iteration_flat (full_over_ok _ _ _ G) (List.Forall_nil _) _ (some_value _ _ both_iteration_computed)).
refine(put_paid _ _ _ _ _ _ _ decl_tx P (put_paid _ _ _ [] _ (function_body guestFn_decode_transaction) _ _ _ (nothing_paid _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(rate_at decode_rate both_rate _ _ _ _ _ Ms Hs (QbUN.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.

Print both_iteration_flat.


Print both_iteration_flat.
End QcLc.

Module QdOT.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgg QaL Qcd QcK Qck Qju QaW5.
Import QcLa QiE Qf2.
Import QcLb Qc80.
Definition key_tail:=Eval vm_compute in match prefix_target hot [] warm_rest with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F) h ret:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start(transaction_after_fresh false)s ->heap_at s h ->
evaluate(transaction_after_fresh false,s)=(Some(panSem.Return ret),t) ->
exists ptr,heap_ptr_at t ptr /\ w2n h+5968<=w2n ptr<=w2n heap_limit.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P (transaction_after_fresh false) s t h ret warm_tail
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) eq_refl At H E)as(a & ta & ha & Ra & Ha & La & Ea & Ga).
destruct(bind_growth _ _ a ta (strlit "aa") 20 24 32 warm_rest ret ha
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra) Ha Ra Ea)as(b & tb & hb & Rb & Hb & Lb & Eb & Gb).
destruct(next_hot start M B U P warm_rest b tb hb ret key_tail
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) eq_refl Rb Hb Eb)as(c & tc & hc & Rc & Hc & Lc & Ec & Gc).
destruct(bind_growth _ _ c tc (strlit "ak") 52 56 8 key_rest ret hc
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc) Hc Rc Ec)as(d & td & hd & Rd & Hd & Ld & Ed & Gd).
destruct(returning_marked_heap_floor key_rest d td(w2n hd)ret (path_code _ _ (proj1 M) _ _ Rd)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd)))))) Ed)as(ptr & Ptr & Grow).
exists ptr;split;[unfold heap_ptr_at;rewrite Ga,Gb,Gc,Gd;exact Ptr|].
change(table_bytes 24 32)with 4248 in Lb;change(table_bytes 56 8)with 1720 in Ld;lia.
Qed.
End QdOT.

Module Qciu.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import QaW5 QdOT.
Definition row_bytes:=27968.
Theorem body_grows {F}(start s t:state 64 F) h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start tx_body s ->mapped s ->arena_pointers s h fp sp ->ordered_arenas h fp sp ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists h',heap_ptr_at t h' /\w2n h+row_bytes<=w2n h'<=w2n heap_limit.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq QcB.fresh_tx_call(transaction_after_fresh false),s)=(Some(panSem.Return ret),t))in E.
destruct(returning_sequence QcB.fresh_tx_call _ s t ret eq_refl E)as(mid & New & Tail).
destruct(returning_local_call s mid None _ _ New)as(p & ls & sh & v & fin & (vs & A & L & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),fresh_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(fresh_grows en fin h fp sp v M Ptr O Run)as(h1 & H1 & G1).
assert(Hm:heap_at mid h1).
{ apply(heap_at_frame fin mid h1);[|exact H1].
change(globals(state_frame fin)=globals(state_frame mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P
(reached_child _ _ _ _ _ _ Site (seq_right_run _ _ _ _ New)) Hm Tail)as(h2 & H2 & G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold row_bytes;lia].
Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start tx_iteration st ->evaluate(tx_iteration,st)=(None,u) ->
sourceBase<=heap_pointer st /\heap_pointer st+row_bytes<=heap_pointer u<=w2n heap_limit.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(iteration_arenas start st 0 M B U P (N.le_0_l _) At)as(h & fp & sp & (Ph & _) & (Low & High & _)).
change(heap_ptr_at st h)in Ph.
destruct(source_work_total statement_steps tx_iteration st)as(k & W).
destruct(completed_tx_iteration st u k (proj1 Ms) Run W)as
(decode & dend & entry & z & tx & rv & d & j & Dec & _ & De & Dd & Dc & Dg & Eg & Tg & Tx & Ce & _ & To & _).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[memory_globals snd]in G1,G2,G3.
assert(Hd:heap_ptr_at decode h)by(unfold heap_ptr_at;rewrite G1;exact Ph).
destruct(returning_marked_heap_floor (function_body guestFn_decode_transaction) decode dend(w2n h)tx (eq_trans Dc(proj1 Ms))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ h(conj Hd(conj(N.le_refl _)High))) Dec)as(h1 & H1 & Grow1).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(cut_entry_arenas start entry 0 M B U P (N.le_0_l _) En)as(h2 & fp2 & sp2 & Ptr2 & Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(heap_ptr_at entry h2)in X;unfold heap_ptr_at in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En (path_mapped _ _ _ _ M En) Ptr2 Ord2 Tx)as(h3 & H3 & Grow3).
assert(Hu:heap_ptr_at u h3)by(unfold heap_ptr_at;rewrite G3;exact H3).
rewrite(heap_pointer_at _ _ Ph),(heap_pointer_at _ _ Hu);split;[exact Low|lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n heap_limit-N.max sourceBase(heap_pointer s))/row_bytes.
Definition heap_rows:=8998.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n heap_limit)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=heap_pointer s ->heap_pointer s+row_bytes<=heap_pointer u<=w2n heap_limit ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n heap_limit)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite <-(N.div_add (2952790016-heap_pointer u) 1 27968) by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End Qciu.

Module Qc81.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg QEz QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qabq.
Import QC1 QaUl Qapa Qxh QaJN QPO QYr Q1q QaS6 QaNR Qadi QaCO QaUm Qt4 QBM Qvt QxI QGN.
Import QbA QgH QaW5 Qb0G Qxa Qvr QaP QnN Qay.
Open Scope N_scope.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QKe Qae.
Import Qciu.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F) C b:mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
returns_paid C QG.entry_call start tx_iteration b ->reached_budget QG.entry_call start tx_loop(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start tx_iteration u ->has_heap u).
{ intros u Ru;destruct(iteration_arenas start u 0 Ms Base U P (N.le_0_l _) Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
exists (w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(enters_loop tx_guard s)eqn:En.
2:{ change tx_loop with (While tx_guard tx_iteration) in Work;rewrite source_work_unfold in Work;cbn [work_layer] in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as <-;lia. }
assert(Entry:has_heap s /\ room s<=251658241).
{ unfold enters_loop in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start tx_iteration (dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(iteration_arenas start (dec_clock s) 0 Ms Base U P (N.le_0_l _) Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(room_at s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n heap_limit)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard tx_iteration (fun st j=>j=1+heap_rank st) b Price) with (n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k) as (X & _);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start tx_iteration(dec_clock st)) by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(no_continue_checked tx_iteration eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start (dec_clock st) u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(statement_steps (While tx_guard tx_iteration))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:covered_paid C tx_iteration b ->phase_ok Transactions (arena_price C b).
Proof.
intros Price;refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts Price))).
intros input ctxt s0 k (D & Facts & Row).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
exact(arena_priced_loop (set_clock k s0) C b M B U P Row).
Qed.
End Qc81.

Module QdOU.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg QEz QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qabq.
Import QC1 QaUl Qapa Qxh QaJN QPO QYr Q1q QaS6 QaNR Qadi QaCO QaUm Qt4 QBM Qvt QxI QGN.
Import QbA QgH QaW5 Qb0G Qxa Qvr QaP QnN Qay.
Open Scope N_scope.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QKe Qae.
Import Qciu.
Import Qb0 QaA.
Theorem beacon_room {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start beacon_call_site u ->has_heap u /\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:guest_arenas u).
{ eapply(paired_source_arena (before_call "process_unchecked_system_transaction") start u beacon_call_site 0);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|lia]. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
rewrite(room_at u h Ph High);change(2701131776<=w2n h)in Low;change(w2n heap_limit)with 2952790016;lia.
Qed.
Theorem arena_priced_loop {F}(start:state 64 F) C b:mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
returns_paid C QG.entry_call start tx_iteration b ->returns_paid C QG.entry_call start tx_loop(4+heap_loop_price b).
Proof.
intros Ms Base U P Price s At M Hs r t k E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard tx_iteration (fun st j=>j=1+heap_rank st) b Price) with (n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k) as (X & Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start tx_iteration(dec_clock st)) by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(no_continue_checked tx_iteration eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start (dec_clock st) u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(statement_steps (While tx_guard tx_iteration))with 4 in X.
pose proof(heap_rank_cap s);idtac.
split;[unfold heap_loop_price;nia|exact Heap].
Qed.
End QdOU.

Module Qc82.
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
Import Qafr Qc4 Qb0 Qfw.
Import QdN QcR Qac.
Import QSP Qi1 Q3j Qou Qcb Qaz.
Import Qe3 QbcL Qdr.
Import QaSu Qms Qbna QaE.
Definition journal_output_regions key log bo arr b n:=request_output_regions key bo arr b n \/ (b=log /\n=journal_bytes).
Import Qkm Qap.
Theorem journal_floor input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall st,reached QG.entry_call start beacon_call_site st ->allocated_through 2717909712 (globals st).
Proof.
intros D start Sys Cut U P st Seen;destruct(initialized_beacon_request_output input ctxt s0 k sys lower D Sys Cut U P)as(b & hdr & bo & arr & Visit & Next & Layout & Gap & Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(direct_system_entry beacon_args after_beacon b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & Frame & Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:block_output_layout first hdr bo)by(change(block_output_layout(state_frame first)hdr bo);rewrite Frame;exact Layout).
assert(O:output_fields first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(output_fields(state_frame first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog & Low & Floor & Table).
destruct(initialized_system_key_address input ctxt s0 k first _ first D Root (reached_root _ _))as(bs & B & K).
pose proof Table as(q & tab & G & Slot & Sp & TabGap & Fit & _ & Tight & Empty);rewrite B in G;injection G as <-.
set(key:=block_key_address bs)in *.
assert(Initial:sponge_block_table first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp & H & Fits & High).
destruct(initialized_journal_before_output input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v & m & u & R & _ & Eq & _ & Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(path_clock_bound _ _ _ _ Reach);lia]) U P)as(key0 & log & bo0 & Sk & J & Cap & Bo0 & Before & Past).
rewrite K in Sk;injection Sk as <-;rewrite Bog in Bo0;injection Bo0 as <-.
pose proof(unique_beacon_call_state start st b(proj1 M)Seen Visit)as ->.
change(allocated_through 2717909712 (globals(state_frame b)));rewrite <-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;change(w2n log+16777216<=w2n bo)in Past;lia.
Qed.
End Qc82.

Module QdOV.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.

Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import QbdX Qa7C QpU Qb0 QaA Qb3 Qbr QaV Qax Qch Qdz Qck QcK Qcd Qab Qaa QG QN QT QJ Qaf QQ QaP Qai QbJ QjU QJE Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qc82 Qc4 Qaca QfJ QaO.
Definition loop_hit(p:prog 64):=match p with While _ (DecCall _ _ f _ (Seq panLang.Skip _))=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Definition avoid_block f:=header_trie_leaf f &&negb(bool_decide(f=strlit "execute_block")).
Example hit_checks:forallb(cut_entry beacon_site_mark loop_hit anywhere)(functions guestAst)=true /\
before_cut beacon_site_mark loop_hit anywhere QG.entry_call=true /\before_cut beacon_site_mark loop_hit anywhere tx_loop=false /\
forallb(excluded_entry loop_hit Qcd.writer_family)(functions guestAst)=true /\
output_tail_floor_check beacon_call_site=true /\
forallb(excluded_entry loop_hit avoid_block)(functions guestAst)=true /\excludes_site loop_hit avoid_block beacon_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem loop_floor input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start tx_loop s ->allocated_through 2717909712 (globals s).
Proof.
intros D start M U P At;pose proof(proj1 M)as C.
destruct hit_checks as(T & I & O & Closed & Check & X & Off).
destruct(reached_cut _ _ _ T _ _ _ _ C I O At)as(q & b & Mark & R & Path).
pose proof(reached_selected beacon_site_mark _ _ _ _ C R Mark)as Z;rewrite beacon_sites in Z;destruct Z as[<-|[]].
pose proof(path_code _ _ C _ _ R)as Cb.
refine(observed_output_floor loop_hit beacon_call_site b s tx_loop 2717909712 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & u & E & Next)];[discriminate Bad|];inversion E;subst.
- pose proof(excluded_reach _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(beacon_call,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;
destruct(open_system_call2 b _ beacon_args Cb Run)as(ls & rv & fin & Done & Eq & Reach & _)end.
refine(journal_floor input ctxt s0 k _ 0 D _ (N.le_0_l _) U P b R).
eapply reached_trans;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End QdOV.

Module QcLd.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg QEz QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qabq.
Import QC1 QaUl Qapa Qxh QaJN QPO QYr Q1q QaS6 QaNR Qadi QaCO QaUm Qt4 QBM Qvt QxI QGN.
Import QbA QgH QaW5 Qb0G Qxa Qvr QaP QnN Qay.
Open Scope N_scope.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QKe Qae.

Import Qb0 QaA.
Import QdOV QaP QaW5.
Import Qciu.
Definition floor_loop_price b:=(4+b)*8399.
Theorem priced_live_loop input ctxt s0 k C b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->

unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
returns_paid C QG.entry_call start tx_iteration b ->returns_paid C QG.entry_call start tx_loop(4+floor_loop_price b).
Proof.
intros D start Ms Base U P Price s At M Hs r t j0 E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard tx_iteration (fun st j=>j=1+heap_rank st) b Price) with (n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=j0) as (X & Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start tx_iteration(dec_clock st)) by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(no_continue_checked tx_iteration eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start (dec_clock st) u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(statement_steps (While tx_guard tx_iteration))with 4 in X.
destruct(loop_floor input ctxt s0 k s D Ms U P At)as(hp & Ph & Low & High).
assert(Bound:heap_rank s<=8398).
{ unfold heap_rank,row_bytes;rewrite(heap_pointer_at s hp Ph);change(w2n heap_limit)with 2952790016.
transitivity((2952790016-2717909712)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold floor_loop_price;nia|exact Heap].
Qed.
End QcLd.

Module Qciv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.

Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate guest_table root_lookup.
 
Import Qvr.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition finish_paid root (start:state 64 F) p b:=forall s,reached root start p s ->mapped s ->has_heap s ->
forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k -> k<=b+C*room s.
Lemma paid_dec root (start:state 64 F) key sh e q n:finish_paid root start q n ->finish_paid root start (Dec key sh e q) (statement_steps(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:V;[|injection W as <-;injection E as <- <-;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (key,v)) s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
pose proof(Q (set_var key v s) (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H o z j B Nt J)as P.
change(room(set_var key v s))with(room s)in P.
lia.
Qed.
Lemma paid_seq root (start:state 64 F) p q a b:returns_paid C root start p a ->finish_paid root start q b ->finish_paid root start (Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(P s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H)as Ps.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;change (1+j<=1+(a+b)+C*room s);lia.
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(X & Y);cbn [owed resumes] in X.
pose proof(Q u (reached_child _ _ _ _ _ _ Re (seq_right_run p q s u L)) (mapped_preserved _ _ _ _ L M) (Y eq_refl) _ _ _ E Nt Hw)as X2.
injection W as <-;change (1+(j+h)<=1+(a+b)+C*room s);lia.
Qed.
End Rate.
End Qciv.

Module QbVf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Import QbyB Qvr Qb3 Qb0 Qc4 Qvt Qb1x QbdV.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=function_body guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent (known_env c).
Definition item c a d (p:prog 64):=match p with
| panLang.Call (Some(None,None)) f _=>if bool_decide(f=system_name) then Some(statement_steps p+(a+0)) else if bool_decide(f=request_name) then Some(statement_steps p+(d+0)) else ordinary c p
| _=>ordinary c p end.

Section Tail.
Variable last_price:N.
Fixpoint pool (c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
| O,_=>Some last_price
| Datatypes.S j,Seq (While _ _) q=>prefix_grade 1(sum_grades (Some b)(pool c a b d j q))
| Datatypes.S j,Seq l q=>prefix_grade 1(sum_grades (item c a d l)(pool c a b d j q))
| Datatypes.S j,Dec _ _ _ q=>prefix_grade(statement_steps p)(pool c a b d j q)
| _,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables (c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:reached_budget QG.entry_call start block_bloom_call bloom_call_price.
Hypothesis Calls:block_callees QG.entry_call start c.
Hypothesis Sys:returns_paid C QG.entry_call start system_program a.
Hypothesis Req:returns_paid C QG.entry_call start request_program d.
Hypothesis Tx:returns_paid C QG.entry_call start tx_loop b.
Definition enough p v:=forall n,v=Some n ->returns_paid C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p (ordinary c p).
Proof.
intros Fl n Q;apply paid_flat;[exact Fl|exact(priced_part start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p (item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as [[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n [= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP guest_table request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n [= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP guest_table system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->Qciv.finish_paid C QG.entry_call start p n.
Hypothesis Done:Qciv.finish_paid C QG.entry_call start QbPw.final_part last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(prefix_grade 1(sum_grades x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros [= <-];exact(Qciv.paid_seq C QG.entry_call start l q i j (L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal (Seq l q)(pool c a b d (Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _ (item_ok _ F) Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal (Dec k sh e q)(pool c a b d (Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros [= <-];exact(Qciv.paid_dec C QG.entry_call start k sh e q x (Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal (Seq tx_loop q)(pool c a b d (Datatypes.S j) (Seq tx_loop q)).
Proof. intro Q;refine(seq_ok tx_loop q (Some b) _ _ Q);intros n [= <-];exact Tx. Qed.
Lemma end_done:terminal QbPw.final_part (pool c a b d O QbPw.final_part).
Proof. intros n E;change (Some last_price=Some n) in E;injection E as <-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal beacon_call_site (pool c a b d 15%nat beacon_call_site).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
exact end_done.
Qed.
End Block.
End Tail.
End QbVf.

Module Qcub.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Import QbyB Qvr Qb3 Qb0 Qc4 Qvt QaA.

Definition silent (_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn [reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon (n:N)(p:prog 64):option N:=
if before_call "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n) block_body=[(beacon_call_site,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote (from_beacon n) silent block_known block_body.


Theorem priced_head(start:state 64 HostMemory.HostMemory) n k:
reached_budget QG.entry_call start beacon_call_site n ->
region_quote (from_beacon n) silent block_known block_body=Some k -> reached_budget QG.entry_call start block_body k.
Proof.
intros R Q;refine(region_quote_sound (from_beacon n) silent block_known (reached QG.entry_call start)(fun _=>true) _ _ block_body k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(everywhere_reached QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply listed_regions_sound;rewrite one_cut;intros q m [E|[]];injection E as <- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Definition new_bloom_price:N:=statement_steps block_bloom_call+2150000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if block_bloom_mark p then Some new_bloom_price else None.
Theorem priced_local (base:state 64 HostMemory.HostMemory) root (start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->reached_budget root start block_bloom_call new_bloom_price ->
block_callees root start cost ->forall p n,
region_quote cheaper_marks silent (known_env cost) p=Some n -> reached_budget root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(region_quote_sound cheaper_marks silent (known_env cost)(reached root start)(fun _=>true) _ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))block_calls)eqn:H.
+ intros [= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(everywhere_reached root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(block_bloom_mark q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(reached_selected block_bloom_mark _ _ _ _ (proj1 M) Site Mk)as In;change(List.In q(guest_sites block_bloom_mark QG.entry_call))in In;rewrite block_bloom_sites in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qcub.

Module QdPg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Import QbyB Qvr Qb3 Qb0 Qc4 Qvt QaA.

Definition silent (_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn [reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon (n:N)(p:prog 64):option N:=
if before_call "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n) block_body=[(beacon_call_site,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote (from_beacon n) silent block_known block_body.


Theorem priced_head(start:state 64 HostMemory.HostMemory) n k:
reached_budget QG.entry_call start beacon_call_site n ->
region_quote (from_beacon n) silent block_known block_body=Some k -> reached_budget QG.entry_call start block_body k.
Proof.
intros R Q;refine(region_quote_sound (from_beacon n) silent block_known (reached QG.entry_call start)(fun _=>true) _ _ block_body k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(everywhere_reached QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply listed_regions_sound;rewrite one_cut;intros q m [E|[]];injection E as <- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Theorem priced_local (base:state 64 HostMemory.HostMemory) root (start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->reached_budget root start block_bloom_call bloom_call_price ->
block_callees root start cost ->forall p n,
region_quote bloom_marks silent (known_env cost) p=Some n -> reached_budget root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(region_quote_sound bloom_marks silent (known_env cost)(reached root start)(fun _=>true) _ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))block_calls)eqn:H.
+ intros [= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(everywhere_reached root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(block_bloom_mark q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(reached_selected block_bloom_mark _ _ _ _ (proj1 M) Site Mk)as In;change(List.In q(guest_sites block_bloom_mark QG.entry_call))in In;rewrite block_bloom_sites in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdPg.

Module QdOW.

Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Import QbyB QbPw Qb1x.
Import Qaa Qvr Qxa QajB Qct6.

Definition tree_key:=strlit "build_mpt_indexed".
Definition replace_tree (c:mlstring->N)(n m:N) (x:mlstring):N:=if bool_decide(x=tree_key) then n else if bool_decide(x=strlit "compute_state_root") then m else c x.

Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Bloom:reached_budget root start block_bloom_call bloom_call_price.
Hypothesis Calls:block_callees root start c.
Hypothesis U:reached_budget root start (function_body guestFn_mpt_set) set_price.
Hypothesis R:reached_budget root start (function_body guestFn_mpt_root) root_price.
Hypothesis Z:forall s, reached root start final_part s->mapped s->has_heap s->reached_budget final_part s (function_body guestFn_compute_state_root)(Qb1y.root_local s).
Lemma local_bounds s:reached root start final_part s ->forall p n,
reached_budget root start p n ->reached_budget final_part s p n.
Proof. intros At p n B u r t k Site;exact(B u r t k (reached_trans _ _ _ _ _ _ At Site)). Qed.
Definition local_rate (s:state 64 HostMemory.HostMemory):=replace_tree c (ridge_work ((room s+6)/8) set_price root_price) (Qb1y.root_local s).
Lemma local_calls s:reached root start final_part s ->mapped s ->has_heap s ->
block_callees final_part s (local_rate s).
Proof.
intros Site Map Heap f ps p sh In Decl;unfold local_rate,replace_tree.
destruct(bool_decide(f=tree_key))eqn:H.
- apply bool_decide_spec in H;subst f.
assert(D:FLOOKUP guest_table tree_key=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _ <- _.
exact(tail_trie_budget s _ _ Map Heap (local_bounds s Site _ _ U) (local_bounds s Site _ _ R)).
- destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
+ apply bool_decide_spec in J;subst f.
assert(D:FLOOKUP guest_table (strlit "compute_state_root")=Some([(strlit "out",One)],(function_body guestFn_compute_state_root,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _ <- _;exact(Z s Site Map Heap).
+ exact(local_bounds s Site _ _ (Calls f ps p sh In Decl)).
Qed.
End EndPrice.
End QdOW.

Module QcLe.

Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Import QbyB QbPw Qb1x.
Import Qaa Qvr Qxa QajB Qct6.

Import QdOW.

Section Symbolic.
Variable final_fixed:N.
Definition final_sites:=List.map strlit ["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Hypothesis final_calculation:forall cost,region_quote Qcub.cheaper_marks silent (known_env cost) final_part=Some(open_value cost(final_fixed,final_sites)).
Definition bare_final c:=open_value (replace_tree c (ridge_work 0 set_price root_price) Qb1y.root_base) (final_fixed,final_sites).
Definition allowance c:=bare_final c+3*(344+set_price).
Lemma sum_final c n m:open_value (replace_tree c n m)(final_fixed,final_sites)=
final_fixed+(c (strlit "build_block_access_list_rlp")+(c (strlit "validate_block_access_list_gas_limit")+(m+(n+(n+(n+0)))))).
Proof. reflexivity. Qed.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Bloom:reached_budget root start block_bloom_call Qcub.new_bloom_price.
Hypothesis Calls:block_callees root start c.
Hypothesis U:reached_budget root start (function_body guestFn_mpt_set) set_price.
Hypothesis R:reached_budget root start (function_body guestFn_mpt_root) root_price.
Hypothesis Z:forall s, reached root start final_part s->mapped s->has_heap s->reached_budget final_part s (function_body guestFn_compute_state_root)(Qb1y.root_local s).
Lemma final_paid C:420000000000000<=C ->
Qciv.finish_paid C root start final_part (allowance c).
Proof.
intros Big s At Map H r t j E Nt W.
pose proof(Qcub.priced_local start final_part s (local_rate c s) At M (local_bounds start s At _ _ Bloom)
(local_calls start c Calls U R Z s At Map H) _ _ (final_calculation (local_rate c s)) s r t j (reached_root _ _) Map E Nt W) as Cost.
refine(N.le_trans _ _ _ Cost _).
unfold allowance,bare_final,local_rate;rewrite !sum_final.
set(n:=(room s+6)/8).
assert(B:n*8<=room s+6) by(unfold n;rewrite N.mul_comm;apply N.mul_div_le;discriminate).
unfold ridge_work,set_price,Qb1y.root_local,Qb1y.root_slope;nia.
Qed.
End EndPrice.
End Symbolic.
End QcLe.

Module QdOX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qaza Qatk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work absorb_price.


Import QboW Qac0 Qi9 Qapg.
Import QbKh.
Eval vm_compute in sharp_entry_price.
Lemma topic_round_budget F:@fine_budget F statement_steps topic_round 60000.
Proof.
refine(goes_budget F sharp_log_table 4 _ [] _ (sharp_log_table_ok F) _).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in topic_round in change topic_round with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in *;unfold after in *;lia.
Qed.
End QdOX.

Module QdOY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qaza Qatk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work absorb_price.


Import QboW Qac0 Qi9 Qapg.
Import QbKh Qa6r QtR QD9 Q0S.
Import Qc6t Qc6u QaZ QaqF QcM QaM Qau QdV QaL Q0T.

Definition ptr {F}(s:state 64 F)row:=QbE.load_table(memory s)row 8.
Lemma topic_read_progress {F}(s t:state 64 F)out row j:
mapped s ->has_word s(strlit "log")row ->has_word s(strlit "out")out ->has_word s(strlit "j")(n2w j) ->
inside(ptr s row)(32*j) ->evaluate(topic_round,s)=(None,t) ->
inside(ptr s row)(32*(j+1)).
Proof.
intros M L O J Bound Run.
destruct(seq_done _ _ _ _ Run)as(mid & Call & _).
apply topic_next;[exact Bound|].
apply(read_topic s mid out topic_ptr M Call O).
destruct(eval s topic_ptr)as[v|]eqn:E;[rewrite(topic_ptr_eval s row j v L J E);reflexivity|].
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & _).
change(OPT_MMAP(eval s)[Var Local(strlit "out");topic_ptr;Const(n2w 32)]=Some vs)in Args.
cbn [OPT_MMAP]in Args;change(eval s(Var Local(strlit "out"))=Some(ValWord out))in O;rewrite O,E in Args;discriminate Args.
Qed.
Import QcsZ.
Import QdOX.
Lemma block_topic_walk {F}(s:state 64 F)hp out st pad front row:
bloom_setup s hp out st pad front ->has_word s(strlit "log")row ->has_word s(strlit "j")(n2w 0) ->
receipt_source front out (row+n2w 8)%w ->Qfz.work_at s topic_walk 67000000000000.
Proof.
intros Setup L J Safe r t k Run Good W.
set(I:=fun (x:state 64 F) d=>bloom_setup x hp out st pad front /\has_word x(strlit "log")row /\
exists j,has_word x(strlit "j")(n2w j) /\inside(ptr x row)(32*j) /\j+d=1100000000).
assert(Base:I s 1100000000)by(exact(conj Setup(conj L(ex_intro _ 0(conj J(conj (or_introl eq_refl)eq_refl)))))).
eapply N.le_trans;[refine(ranked_fine_work statement_steps (Cmp asm.Less(Var Local(strlit "j"))(Var Local(strlit "nt"))) topic_round I 60000 _ _ _ _ _ Base Run Good k W)|vm_compute;discriminate].
intros x d flag res y (Sx & Lx & j & Jx & Range & Rem) G Nz Tick B Ok.
assert(Max:j<1100000000)by(destruct Range as[Zero|(_ & Z)];[lia|unfold domain_top in Z;lia]).
split;[intros h;exact(topic_round_budget F (dec_clock x) res y h (proj1 Sx) B Ok)|].
destruct res as[v|];[pose proof(byte_flow_sound topic_round eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(topic_round_frame (dec_clock x) y hp out st pad front Sx B)as(Sy & Keep).
pose proof(topic_read_progress (dec_clock x) y out row j (proj1 Sx) Lx (proj1(proj2 Sx)) Jx Range B)as Next.
exists(d-1);split;[lia|split;[exact Sy|split]].
- unfold has_word;rewrite(framed_sound (strlit "log") topic_round eq_refl _ _ _ B Logic.I);exact Lx.
- exists(j+1);split.
+ pose proof(nested_stride_sound (strlit "j")topic_round 1 eq_refl(dec_clock x)(n2w j)Jx)as Inc.
rewrite B,word_add_n2w in Inc;exact Inc.
+ split;[unfold ptr,QbE.load_table;rewrite Keep by exact Safe;exact Next|lia].
Qed.
End QdOY.

Module QdOZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qaza Qatk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work absorb_price.


Import QboW Qac0 Qi9 Qapg.
Import QbKh Q0T.
Import QbfK Qa6r QcsZ QdOY QaqF QaUc Qau Qaob QaD6.
Theorem one_block_row {F}(s:state 64 F) hp out st pad front data i:
bloom_setup s hp out st pad front ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
receipt_source front out (log_record_at s data i+n2w 8)%w ->
Qfz.work_at s bloom_log_row 68000000000000.
Proof.
intros Setup P I Safe;pose proof(proj1 Setup)as M;rewrite whole_row.
set(k:=declaration_work row_suffix (1+(67000000000000+4))).
assert(B:Qfz.work_at s (Dec(strlit "log")One row_lookup(Seq address_add row_suffix))
(declaration_work bloom_log_row (1+(1000000+k)))).
{ rewrite whole_row;apply declaration_work_sound;intros v V.
apply seq_work_after;[intros r t j;apply(address_add_price F);exact M|].
intros u Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mu.
unfold k;apply declaration_work_sound;intros n N z[= <-].
pose proof(budget_read s data i v P I V)as ->.
set(row:=log_record_at s data i)in *;set(b:=set_var(strlit "log")(ValWord row)s)in *.
assert(Sb:bloom_setup b hp out st pad front).
{ destruct Setup as(Ms & O & Rest);split;[exact Ms|split;[|exact Rest]].
unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O. }
pose proof(proj1(address_add_frame b u hp out st pad front Sb Run))as Su.
assert(L:has_word u(strlit "log")row).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & t & Args & Look & Exec & _ & ->).
unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply seq_work_after.
- apply(block_topic_walk _ hp out st pad front row);[| | |exact Safe].
+ destruct Su as(M1 & O & Rest);split;[exact M1|split;[|exact Rest]].
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
+ unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(mapped_preserved _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _ (B r t j E Good W) _);vm_compute;discriminate.
Qed.
End QdOZ.

Module QdO0.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.

Import QaQD Qbhv QaMU Qayq Qati QaD6.


Import QaqF QaUc Qaob QbfK Qau.


Import Qa6r Qgz.
Import QbO2 QcE Qhx QaM QdV QcM QaF QaN.
Local Abbreviation row:=Qapg.bloom_log_row.
Local Abbreviation rows:=Qapg.bloom_rows.
Import QbFS QdOZ.
Definition block_row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
bloom_setup s hp out st pad front /\ block_bloom_layout s logs(receipt_source front out) /\
log_count_at s logs=n /\ has_word s(strlit "p")(log_data_at s logs) /\
has_word s(strlit "n")(n2w n) /\ exists i,i<=n /\has_word s(strlit "i")(n2w i) /\fuel=n-i.
Lemma block_rows_work {F}(s:state 64 F)hp out st pad front logs n:
block_row_inv s hp out st pad front logs n n ->
Qfz.work_at s rows (statement_steps rows+(statement_steps rows+68000000000000)*n).
Proof.
intros Init r t k E Good W.
eapply (ranked_fine_work statement_steps (Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n"))) row
(fun s fuel=>block_row_inv s hp out st pad front logs n fuel) 68000000000000);
[|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u (Setup & Layout & Len & P & Nn & i & Le & I & ->) G NZ Live B Ok.
pose proof Layout as(D & C & Bounds & Cells);rewrite Len in Bounds,Cells;pose proof Bounds as Lim.
pose proof(eval_cmp_less x (Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n) I Nn)as Guard.
rewrite small_lt_warm in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as <-;contradiction].
split.
- intros h Work;exact(one_block_row (dec_clock x) hp out st pad front (log_data_at x logs) i Setup P I (proj2(Cells i L)) res u h B Ok Work).
- destruct res as[v|];[pose proof(byte_flow_sound row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(row_step_frame (dec_clock x) u hp out st pad front Setup B)as(Su & Keep).
pose proof(block_bloom_layout_frame x u logs _ Layout Keep)as LayoutU.
assert(Cn:log_count_at u logs=log_count_at x logs)by(unfold log_count_at,QbE.load_table;rewrite Keep by exact C;reflexivity).
assert(Cp:log_data_at u logs=log_data_at x logs)by(unfold log_data_at,QbE.load_table;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold block_row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold has_word;rewrite(framed_sound (strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold has_word;rewrite(framed_sound (strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(nested_stride_sound (strlit "i")row 1 eq_refl (dec_clock x)(n2w i) I)as Next.
rewrite B in Next;rewrite <-word_add_n2w;exact Next.
Qed.
End QdO0.

Module QdO1.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.

Import QaQD Qbhv QaMU Qayq Qati QaD6.


Import QaqF QaUc Qaob QbfK Qau.


Import Qa6r Qgz.
Import QbO2 QcE Qhx QaM QdV QcM QaF QaN.
Local Abbreviation row:=Qapg.bloom_log_row.
Local Abbreviation rows:=Qapg.bloom_rows.

Import Qb7U Q0T Qfz QD9 QKx Q0H Qaza QboW QtR.
Import QbFS QdO0 QcsK.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
bloom_setup s hp out st pad front ->has_word s(strlit "logs")logs ->block_bloom_layout s logs(receipt_source front out) ->
log_count_at s logs<=31457280 ->
Qfz.work_at s (function_body guestFn_logs_bloom) 2150000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=2150000000000000000000-2000000).
assert(Q:Qfz.work_at s (Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply seq_work_after;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Lu:has_word u(strlit "logs")logs)by(unfold has_word;rewrite L;exact Logs).
assert(Layout:block_bloom_layout u logs(receipt_source front out)).
{ refine(block_bloom_layout_frame s u _ _ Data _);intros a (_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:log_count_at u logs<=31457280).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_ & (_ & [Lo|Lo]) & _);apply Keep;[left;exact Lo|right;lia]. }
unfold log_count_at,QbE.load_table in Count|-*;rewrite Q;exact Count. }
apply declaration_work_sound;intros n Nv p Pv i [= <-].
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 8) Lu)(QbE.loaded_word _ _) Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:has_word d(strlit "logs")logs)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval d _ _ (n2w 0) Ld)(QbE.loaded_word _ _) Pv)as PE.
change(p=ValWord(log_data_at u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(log_data_at u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs (log_count_at u logs)(log_count_at u logs)).
{ assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Su:keccak_scratch_layout u st pad front)by(unfold keccak_scratch_layout;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold log_count_at;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(seq_work_after rows (panLang.Return(Const(n2w 0))) head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(statement_steps rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(mapped_preserved _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _ (Q r t j E Good W) _);vm_compute;discriminate.
Qed.
End QdO1.

Module QdO2.
Import Q9o.
Import QWM QBL.
Import QUA.
Import Qac.
Import QvG.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qbj Qcx QBL Qby Qd0 Qas Qup QT Qah Qcg Qbn Qaa2 QQ Qacm Qaf QJ Qu7 Qhz QG Qavh Qaz QpS QqS Qpm Qok Q7k Qgo.
Import QWt.
Import QXz Qauu Ql2 QlV Qnt Qad.
Import QTb QaX QWM.
Import QaEz Q9d Qaw Qae Qse Qagq Qsg.
Import QK1 QT6 QTn QTU Qr9 Qj1 Qlg QM1 QMk QPt Q2j QD7 QqE QF1.
Import Qa3 QIp Qa2 QtZ QNE QN QKa Qamk QaJ QbV QbL.
Import Qad8 QU8 QxV Qtp Qtd Qth Q2i Qdq QdI QaQ Qar.
Import Qcw.
Import Qyq.
Import QqP Qazn QaAu QaqE QaBh QaHg Qaxu QrL Q9N QOL Qah8 Q0V Qavq QayU QafS QaYo Qanu.
Import QHS QF2 Qov Qii Qh1 Quk.
Import Qxg.
Import Qgk.
Import Quu.
Import Qwv.
Import Qq9.
Import QY QZ Qam.
Import HostMemory.
Import QJn QJe.
Import QRj QIf.
Import QlV.
Import Qre.
Import QlN QHo Qv4 Qnt QvF.
Import QP2 QOV Qu7 Qyq Qse QHx QbE.
Import QPl.
Import QQ4 QQ5 Qtp QxV.
Import QF2.
Import QQE QnH.
Import QFK.
Import Qq9 Qn4 Qdh Qkf Qxg QpF Qub Qqz Qum QvV Qtd Qok.



Import QIW QOB QPU Qhz QnZ QdI.


Import QDn QPM QQo QPe.
Import QPw QRJ.
Import QOC.
Import QLt QLH QPu QM2 QOI.
Import Qaw QMw QBL QQC Qup Qbn QBq QrB QvG Qth Qa6 QkC Qy8 QQW QzX QpS QqS Qpm Qsg QdJ.
Import QKW QE0 QFL.
Import QOK.
Import QR4 Qim QQX QQY QPF QRq QQi QRX QQu QSe QSq QQv QS2 QTW.
Import QXz.


Import Quk.
Import QYR.

Import QIp.
Import Qgk.

Import Q0a.
Import QZ9 QKa.

Import QtZ.
Import QrA QBp QaQ.
Import Q0b QVe QTw Qik.
Import Q0n.
Import QTb QaaE Qaco QQh QFT Q2j QD7 Qh1.
Import Qamb Q9o Qanq QalF Qam1 Q9d QL0.
Import QQ7 QHq QajQ Q53 Qep QWM.
Import QbB QbZ Qh2 QyC Qh8 QVR QPC QdL QVI QwB QvQ QGi QqA QUX QVS QNl QVT QIz QfI QR5 QVZ Qdj QuJ QeS Qb8 Qrj Qnm QMS QbI Qhn Qdu QD1 QoA Qj3 QTj Qlq QPB QTr Qhy Qb7 Qe4 Qfk QSu QTI QTs Qrx QFI QVJ Qql Qag QOr QHa QVk QR6 QiB Qxw QPR QRc Qfs QeF QfY QfM QaL Qdz Qcd Qd8 Qem Qch QcN Qbi Qda QcK Qck ProtectedGlobal Qe7 Qbm QbJ QeD Qaj QbH QeA Qfb QcI QdY Qbq Qa0 Qa5 Qan QbR QcG QdH Qdn QcH Qcs QdO Qb9 QdB Qat QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qay Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy Qf9 Qfw QgJ Qb0 QgA Qgm QgG QfV QgI QgL QgB QeI Qgx QeG Qev Qd3 QdE QcU QeE QgC Qiq Qe6 QcC Qc2 Qic Qi1 Qa9 Qfy QiJ QkV QV3 QWD QW6 QX2 QA7 QKp QJ7 Qlg QHl Qzz Qtj QpB Qil Qby Qfq QXU QaB Qce QaM QbP QaC QfS QeY QcD QaI Qbs Qjd Qf3 Qga QfH QjF Qj7 Qj8 QhE Qe9 Qcg QcF QcV QjG Qg9 Qie Qft QhO Qg5 QeQ Qj9 Qg4 QdT QjO Qkg Qeb Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP Qg7 Qln QmP QkQ Qj4 Qva Qjb Qt3 Qo9 Qri QYa Qhw.
Import Qba.
Import Qaz.

Import Qbv.
Import Qa1.
Import QaV.
Import Qak.
Import Qav.
Import QaA.


Import Qcb.
Import QfB.


Import Qcc.


Import QFD.
Import QfE.
Import QBZ.



Import QLE.
Import QUh.
Import QcM.
Import QVo.
Import QVc.
Import Qn2.
Import QPc.
Import QWc.
Import QR2 Qd0.
Import QH5 QWd.
Import Qpz QVK.
Import QUI.
Import QMB.

Import QWy.

Import QVd QRE QRt QVy QG9.
Import QWW QWx Qhc Qfe QXg.
Import QSJ Qd1 QtE QpU Qb3 Qao Qcj Qab QaO QaY QdX Qdr Qcw Qng Qac QLz Qbx QcA Qbc QcR QdN Qc4.
Import Qka QfO QaG.
Import QrQ QT Qah QU Qap QlE QQ Qaf QcB QJ QN Qdi QiX Qau.
Import Qyg Qar Qam Qcr QaS Qa3 Qa2 QaD Qfx QaE Qb4 QY QZ QbG Qas QG Qaa.
Import Qc9 Qdo QhU Qad Qai QaJ QoP Qbw.
Import QcJ QGq Qax Qbb Qbj QbU Qbd QhX Qae QkW Qs1 Qsb QaP Qcv Qw7 QrY QXh QXq QjK Qbr.
Import QWu.
Import QdK QKl.
Import QT7 QWE Qd4 Qh6 Qbh.
Import QcO QS3 Qii Qj1 Qmf Qde Qd9 QgF Qgo QXe Qfl QLd QL1 QW7.
Import QUR QZE.
Import QqT QZP QhT QrE Qcx Qk1 QiI Qds QaX Qhh.

Import QJH QMz Qaor Qaih Qms Qe3 QaFo Qaoq Qdq Qbe QbX QmF QmB QTa QjV.

Import Qaec Qavn Qath Qavm.

Import Qayp.
Import QaNM QaF6 QaIi QaEB Qasl QNi QJU QBB QQ6.
Import QaOB QWt Qajz.
Import QanJ QalS QMk QM1 QqE QaeO Qui Ql2 QaH QF1.
Import QSP.
Import QU8.
Import QaBh QaU4 QaUb QaWU QaPq QZl QYW Qay8 Qew QLe QoF Qgn.
Import Qaeu.
Import Qaxu QaqE QaAu Qazn QqP Q55 QSr QCN QpC Qov QK1 QT6 Qpi Q2i QHP QUA QbN.
Import QHG.
Import QTn.
Import Qa4J.
Import QPt.
Import Qr9.
Import Qad8 QTU.
Import QoX Q4k QhY QbL QbV.
Import QlR.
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
Import Qcx QmB Qa3 Qb8 QY QT Qah QU QmF Qax Qap QZ Qc2 Q0l QKq Qa1 Qdh QQ Qa2 Qai Qaf QJ QaY Qac Qew QkL Qaa Qbh QaQ Qam Qu6 Qar QG QkW QaNv Q7k QbB Qad QaX Qbe QbV Qdo.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import Qw7 Qa0V QTP Qbj Qab Qde Qby.
Local Opaque evaluate guestAst.
Import Qw7 Qew Qd0 Qtw QQ Qae QqP QYe QamC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw Qby QhT Qde Qdq QjS QpC Qhh Qb4 QI9 QEw QkJ QJ Qad QZ Qav QaO Qai Qac QdB QaI Qap QQ QG QN QT Qaf Qab Qdv Qae Qay QcO Qah Qbv Qdr QaP QoP Qi1 QG1.
Import Qaz.
Import Qil.
Import QbR.
Import Qcv.
Import QgR.
Import Qf2.
Import Qpi.
Import Qrp.
Import Qcf.
Import Qcs.
Import Qfe.
Import Qco.
Import Qs9.
Import QfE.
Import Qd0.
Import QgZ.
Import Qb0.
Import QeI.
Import QXx.
Import QIK.
Import QIJ.
Import Qoo.
Open Scope N_scope.
Import Qam Qaj QY QbX QJH QMz.
Import QS7 Qcp QES QhZ QsV QiT Qt5.
Import QUc QoP Qi1 Qms.
Import QUb Qbj QaX Qar QiI Qk1 Qbd QE6 QaJ Qa2 Qa3 Qds Qby.
Import QUp Qbe QbV QbL Qdq.
Import Qtx QAx.
Import QBr QVq QfO Qka Qfq.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI.
Import QB9 Qbm QbY QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Import QRo QOS QJG Qo4 Qfq QJO Qof QNL.
Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ QbQ.
Import QJk QcM Qci Qax.
Import Qbq.
Import QSo QUk QBr QFb QaG.
Import QQ1 QQT QPf QUM QlG.
Import QHD QQH QS1 QyQ QSn QiT Qbu ProtectedGlobal QaW Qbi QT3 QUB Qbg QbX.
Import QQK QHN.
Import HostMemory.
Import QSx Qah.
Import QUN.
Import QTV QVN Qam Qar Qew Qdo Qtx QBo QVp QkV Qng QmF QyQ QTT QiJ.
Import Qaw QRy Qc1 QPr Qas Qzy QyY QaE QRa QhL QGh QVC QWs QP3 QsS Qhq Qhr QS9 QaH QMq Qs0 QaS Qb2 Qag QXs QWO QGw QEh QbP QaA Qh4 QcP QpR QXD QGT Qey Qbx Qbk QsN QTO QLr QRz QuW Qdh Qcy QHY Qg2 Qpa QaQ Qmk QEx QGS QXE QXi QjU QJK QXF QWi Qa5 QXt QXG ReceiptHistoryRelocationStep QVf ReceiptHistoryCoveredDestroy Qa6 QN2 QE8 QOH QkH Qbh Qxu QNU Qbb QrJ QlA Qd5 Qbn QaT Qer QaY QWf QP7 QQR QVB Qqt QWr Qdw QgP QjX QdJ Qdp Qjw Qim QbI QcT Qit Qwm QUP Qhg QRV Qwx Qfy QL9 QcS QR9 QWN Qq7 QWZ QWA QR3 QT5 QW4 QW0 QW8 QOi QYf Qvo Qsa Qvz QTy QK0 Qsb.
Import alignment.
Import panLang.
Import QH8.

Open Scope N_scope.
Import QXY QX3 QXW QXB QVg QwV QXp Qv9 QK4 QSL QXX QTv QXo QM6 QvS QXC QUq QeR Qbt QbC Qa4 Qbl Qbo QHd QV2 QzK.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QYB QYX QJT QV9 QvC QnM QyS Qda Qbr QxN Qzm QpY.
Import panLang.
Import QY4 QX1.
Import panLang.
Import Qs1 Qdx QXA Qcx QNc QMM QHW QJ1 QXV QxB QIt QbS QO7 QIa Qrq QI2 QMF QQS QMT Qyk QoC Qhu QuX QEF QGr Qli QWB QMW Qhx QLR Qk0 QM8 QJ8 QKZ QEG QRI QFc QzL QoJ QDv QuS QX4 QTf QDU QXH QTg QOn QNI QU1 QZ2 QbU.
Import QD8 Qru QFy QJm QYq Qev QeG Qcb Qkm Qbd Qc4 QST QrY QqT QiX Qdi QcB QrQ QlE QqV Quh QJF QFj.
Import alist.
Import QdC Qau QcA QcR QdN QkW QlX QIM QNg QHt Qni.
Import panLang.
Open Scope N_scope.
Import QzE Qrp Qvz Qsa Qvo QahM QatW Qew Qcx Qgk QHP Qcb QKN QmF.
Open Scope N_scope.
Import Qru QeI Qd3 QdE.
Local Opaque evaluate guest_table guestAst.
Import QapD.
Import QkL.
Import QvP QbL Qar QbV Qdh.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q2g Qik QkF Qcx QkM QhU Q3O Qvb Q3D Qb7 QY QT Qah QU QZM Qap QaT Qak QQ QcP Qtl Qp3 QNF Qab Qai QjS Qaf QJ Qc9 Qpa Qaa QFH QaH QaQ QFw QN Qam QG Qad QsN.
Import QcJ Qcc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QYd QT1 Qew Qa5 Qcb Qbb Qbr QaV QbY QjU QiT QkX QZU Qhc QhX QjK QdW Qau QaL.
Import Q5P Q5F Qdo QmB QhY QhL Qha QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qgo Qg0 Qae Qpa Qhq Q3P Qag Qik QE7 Qac.
Import QVV.
Import Qbj.
Import Qax Qbq Qbc QHD.
Import Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabE QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70 Q4U Qaos QarY Q1Q.
Import QaZ QJk.
Import QbT QaY Qak8 QaL QlG.

Import Q1Q QadR Qars Qaw0 QnR QaD QFb Qfq QcK Qac.
Import QaLI QaMf QaMV.
Import Qav QaNN.
Import QfO.
Import QkL QkF Qsa Qvo Qvz Qrp QOi Qdw Qaw QkC QbE Qa2 QN.
Import Qim QbU Qau0 Qbd.
Import Qd0.
Import Qbn Qn4.
Import Qdh QYL.
Import QHH Qqz QapQ QHd QWP Qart QIR Qaim QaaV QafR Qaga Qsg Qpm.
Import Qarf QgZ Qr2 QaQ QjV Qad.
Import Qbh QiB QYw QaH Qar Qacg Qby.
Import QdI QnZ QfI Qhg.
Import Qui Qhz QlV Qnt.
Import QEx.
Import QOo Qae3.
Import Qakj.
Import Q2H.
Import Qazo Qgo QaS QaJ QqS QbT Qap.
Import QagN Qakk QiT.
Import Qbs Qa5.
Import QVD.
Import QanX QJ6 QbX Qhh QaO.
Import QanI Q29 QD7.
Import QalT.
Import QacY QUA.
Import Qj1.
Import QamP Qmf Qlg Qbg Qao Qab.
Import QF9 QL0.
Import QrA QBp QZ Qfe QKD.
Import Q55 QhY Qag.
Import QQ QQL QQw QOv QaY QnM Qh4.
Import Qr9 QabD QamQ QOW QqP Qgk Qov.
Import QQ7 QakF.
Import QHS QF2 Qii Qh1 Quk.
Import Qxg.
Import Quu.
Import Qwv.
Import Qq9.
Import QY Qam.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qaw Qcx Ql2 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import QJE QFA QF4 QaV Qax QBm Qa0 QabL.
Import extra.
Import QRj.
Import Qre.
Import QlR Qri Qil Qde QlN QHo Qv4 QvF.
Import QP2 QOV Qu7 QHx QbE.
Import QKW QPl.
Import QQ4 QQ5 QaX QbV.
Import QF1.
Import QOK QQE.
Import Qik QPu.
Import QwB.
Import Qcw QbL QiB.
Import QIW Qpi QOB QPU Qdq QnZ QdI Qds Qdo.
Import QjV.
Import Qzz Qbj QrE Qd9 QfI QiJ QBB.
Import QDn QPM QQo QPe.
Import QPw QNi QRJ QOC.
Import QLt Qim.
Import QLH QM2 QOI.
Import QMw QBL QQC QQW.
Import QFL Qa3 Qbe QaJ QaH.
Import QQX QQY QPF QRq QQi QRX QQu QSe QSq QQv QS2.
Import QR4 Qbh QTW.
Import QZb QcJ.
Import QTF QRk QsH QlO QhY QpF.
Import QHR QaiR Ql9 Qah Qbc QbJ Qaf Qaa QaQ.
Import QM4 QK1 QYL Q2v Qhq Qh1 QF9 Qov QqP QWt.
Import Qha Qgn QhL.
Import Qaew Qac.
Import QIR.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import QM4 QHH Qae3.
Import Qakj QTF QF9 Qad.
Import QaDq.
Import Q2H.
Import QyS Qap QbT.
Import QagN Qakk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QrQ Qcx QmB QY QT Qah QU QbX Qap QrY QlE QpC QQ Qai Qaf QcB QJ Qs1 Qew QN Qar QG Qdi QiX Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA QkD QY QtU QaL QQ QcP Qbi Qab Q7a QJ QtY QsS Qey Qa5 QN QG QoR Qkc Qao QvP Q7I.
Open Scope N_scope.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc QzE Qacp QD8 QWP Qsa QaaG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QacG QadS Qaga QaaV QafR Qanr Q2k Q9y Q9O QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw Qby QhT Qde Qdq QjS QpC Qhh Qb4 QI9 QEw QkJ QJ Qad QZ Qav QaO Qai Qac QdB QaI Qap QQ QG QN QT Qaf Qab Qdv Qae Qay QcO Qah Qbv Qdr QaP QoP Qi1 QG1.
Import Qaz.
Import Qil.
Import QbR.
Import Qcv.
Import QgR.
Import Qf2.
Import Qpi.
Import Qrp.
Import Qcf.
Import Qcs.
Import Qfe.
Import Qco.
Import Qs9.
Import QfE.
Import Qd0.
Import QgZ.
Import Qb0.
Import QeI.
Import QXx.
Import QIK.
Import QIJ.
Import Qoo.
Import QbB.
Import Qh1.
Open Scope N_scope.
Import Qam Qaj QY QbX QJH QMz.
Import QS7 Qcp QES QhZ QsV QiT Qt5.
Import QUc QoP Qi1 Qms.
Import QUb Qbj QaX Qar QiI Qk1 Qbd QE6 QaJ Qa2 Qa3 Qds Qby.
Import QUp Qbe QbV QbL Qdq.
Import Qtx QAx.
Import QBr QVq QfO Qka Qfq.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI.
Import QB9 Qbm QbY QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Import QRo QOS QJG Qo4 Qfq QJO Qof QNL.
Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ QbQ.
Import QJk QcM Qci Qax.
Import Qbq.
Import QSo QUk QBr QFb QaG.
Import QQ1 QQT QPf QUM QlG.
Import QHD QQH QS1 QyQ QSn QiT Qbu ProtectedGlobal QaW Qbi QT3 QUB Qbg QbX.
Import QQK QHN.
Import HostMemory.
Import QSx Qah.
Import QUN.
Import QTV QVN Qam Qar Qew Qdo Qtx QBo QVp QkV Qng QmF QyQ QTT QiJ.
Import Qaw QRy Qc1 QPr Qas Qzy QyY QaE QRa QhL QGh QVC QWs QP3 QsS Qhq Qhr QS9 QaH QMq Qs0 QaS Qb2 Qag QXs QWO QGw QEh QbP QaA Qh4 QcP QpR QXD QGT Qey Qbx Qbk QsN QTO QLr QRz QuW Qdh Qcy QHY Qg2 Qpa QaQ Qmk QEx QGS QXE QXi QjU QJK QXF QWi Qa5 QXt QXG ReceiptHistoryRelocationStep QVf ReceiptHistoryCoveredDestroy Qa6 QN2 QE8 QOH QkH Qbh Qxu QNU Qbb QrJ QlA Qd5 Qbn QaT Qer QaY QWf QP7 QQR QVB Qqt QWr Qdw QgP QjX QdJ Qdp Qjw Qim QbI QcT Qit Qwm QUP Qhg QRV Qwx Qfy QL9 QcS QR9 QWN Qq7 QWZ QWA QR3 QT5 QW4 QW0 QW8 QOi QYf Qvo Qsa Qvz QTy QK0 Qsb.
Import alignment.
Import panLang.
Import QH8.

Open Scope N_scope.
Import QXY QX3 QXW QXB QVg QwV QXp Qv9 QK4 QSL QXX QTv QXo QM6 QvS QXC QUq QeR Qbt QbC Qa4 Qbl Qbo QHd QV2 QzK.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QYB QYX QJT QV9 QvC QnM QyS Qda Qbr QxN Qzm QpY.
Import panLang.
Import QY4 QX1.
Import panLang.
Import Qs1 Qdx QXA Qcx QNc QMM QHW QJ1 QXV QxB QIt QbS QO7 QIa Qrq QI2 QMF QQS QMT Qyk QoC Qhu QuX QEF QGr Qli QWB QMW Qhx QLR Qk0 QM8 QJ8 QKZ QEG QRI QFc QzL QoJ QDv QuS QX4 QTf QDU QXH QTg QOn QNI QU1 QZ2 QbU.
Import QD8 Qru QFy QJm QYq Qev QeG Qcb Qkm Qbd Qc4 QST QrY QqT QiX Qdi QcB QrQ QlE QqV Quh QJF QFj.
Import alist.
Import QdC Qau QcA QcR QdN QkW QlX QIM QNg QHt Qni.
Import panLang.
Open Scope N_scope.
Import QzE Qrp Qvz Qsa Qvo QahM QatW Qew Qcx Qgk QHP Qcb QKN QmF.
Open Scope N_scope.
Import Qru QeI Qd3 QdE.
Import QajU QaF7 QUu QlO QrL QOL Q0V Qcf QKq Qdx.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QayG QzE Qrp QST QajU.
Import QahL QSz QlO QMG QPv QIM QaHz QcR Qkm QQV Qni QJm Qd0 Qdx QHt Qaca Qab9 Qru QsH QrL Qc4 QdN QaV QbX Qab QQ.
Import QbB QbZ Qh2 QyC Qh8 QVR QPC QdL QVI QwB QvQ QGi QqA QUX QVS QNl QVT QIz QfI QR5 QVZ Qdj QuJ QeS Qb8 Qrj Qnm QMS QbI Qhn Qdu QD1 QoA Qj3 QTj Qlq QPB QTr Qhy Qb7 Qe4 Qfk QSu QTI QTs Qrx QFI QVJ Qql Qag QOr QHa QVk QR6 QiB Qxw QPR QRc Qfs QeF QfY QfM QaL Qdz Qcd Qd8 Qem Qch QcN Qbi Qda QcK Qck ProtectedGlobal Qe7 Qbm QbJ QeD Qaj QbH QeA Qfb QcI QdY Qbq Qa0 Qa5 Qan QbR QcG QdH Qdn QcH Qcs QdO Qb9 QdB Qat QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qay Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy Qf9 Qfw QgJ Qb0 QgA Qgm QgG QfV QgI QgL QgB QeI Qgx QeG Qev Qd3 QdE Qe3 QcU QeE QgC Qiq Qe6 QcC Qc2 Qic Qi1 Qa9 Qfy QiJ QkV QJU QV3 QWD QW6 QX2 QA7 Ql2 QKp QJ7 QlR Qlg QHl Qzz Qtj QpB Qil Qby Qfq QXU QaB Qce QaM QbP QaC QfS QeY QcD QaI Qbs Qjd Qf3 Qga QfH QjF Qj7 Qj8 QhE Qe9 Qcg QcF QcV QjG Qg9 Qie Qft QhO Qg5 QeQ Qj9 Qg4 QdT QjO Qkg Qeb Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP Qg7 Qln QmP QkQ Qj4 Qva Qjb Qt3 Qo9 Qri QYa Qhw QLe.
Import Qba.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qbv.
Import Qbb Qbr QG Qau QQ Qa1.
Import Qaa QaV QcA.
Import SourceSemantics.
Import Qab Qak.
Import lemmas.
Import Qav QY Qap.
Import QaA.
Import Qdr.
Import Qb4.
Import Qcb.
Import alignment.
Import QfB.
Import extra.
Import option.
Import QbX Qas.
Import QoF.
Import asm.
Import list.
Import alist.
Import Qcc Qhc.
Import ffi.


Import QFD.
Import QfE.
Import QBZ.

Import QgF.

Import QLE.
Import QUh.
Import QcM.
Import QVo.
Import QVc.
Import Qn2.
Import QPc.
Import QWc.
Import QR2 Qd0.
Import QH5 QWd.
Import Qpz QVK.
Import QUI.
Import QMB.

Import QWy.

Import QKl QVd QRE QRt QVy QG9.
Import QWW QWx Qhc Qfe QXg.
Import QSJ Qd1 QtE QpU Qb3 Qao Qcj Qab QaO QaY QdX Qdr Qds Qcw Qng Qac QLz Qbx QcA Qbc QcR QdN Qc4.
Import Qka QfO Qbe Qk1 Qhh QaG.
Import QrQ QT Qah QU QbX Qap QlE QQ Qaf QcB QJ QN Qdi QiX Qau.
Import Qfl Qyg Qar Qam Qcr QbV QbN QaS Qa3 Qa2 QaD Qfx QaE Qb4 QY QZ QbG Qas QG Qaa.
Import Qc9 Qdo QhU QTa Qew QmF QaX Qad Qai QaJ QoP Qbw.
Import QcJ QGq Qax Qbb Qbj Qcx QmB QbU Qbd QhX Qae QkW QqT Qs1 Qsb QaP Qcv Qw7 QpC QrY QXh QXq QjK Qbr.
Import HostMemory.
Import QLd QWu QL1.

Import QdK QoF QKl.
Import QT7 QWE Qd4 Qh6 Qbh.
Import QcO QS3 QqE QbV Qii QjV Qj1 Qmf Qde Qd9 QgF Qdq QbL Qgo QXe Qfl QLd QL1 QW7 QQ6.
Import Qgn QJU QLe QBB QUR QYW QZl QZE.
Import QCN QqT QZP Qpi QhT QrE Qew Qcx Qk1 QiI Qds QaX QpC Qhh.
Import QSr Qaxb Qauw QaE Qb4.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaO Qao QcR Qb3 QpU QlE QcB QbX QtE QEN Qms QY Qad Qae QdX Qax.
Import QsV QhZ Qaqn Qaxa QG3.

Import QOL QcJ.
Import QbX QI9 QkJ QiX QcB QEN QtE QrQ QIj QpU QqV.
Import QrL QYe Qah8.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw Qby QhT Qde Qdq QjS QpC Qhh Qb4 QI9 QEw QkJ QJ Qad QZ Qav QaO Qai Qac QdB QaI Qap QQ QG QN QT Qaf Qab Qdv Qae Qay QcO Qah Qbv Qdr QaP QoP Qi1 QG1.
Import Qaz.
Import Qil.
Import QbR.
Import Qcv.
Import QgR.
Import Qf2.
Import Qpi.
Import Qrp.
Import Qcf.
Import Qcs.
Import Qfe.
Import Qco.
Import Qs9.
Import QfE.
Import Qd0.
Import QgZ.
Import Qb0.
Import QeI.
Import QXx.
Import QIK.
Import QIJ.
Import Qoo.
Open Scope N_scope.
Import Qam Qaj QY QbX QJH QMz.
Import QS7 Qcp QES QhZ QsV QiT Qt5.
Import QUc QoP Qi1 Qms.
Import QUb Qbj QaX Qar QiI Qk1 Qbd QE6 QaJ Qa2 Qa3 Qds Qby.
Import QUp Qbe QbV QbL Qdq.
Import Qtx QAx.
Import QBr QVq QfO Qka Qfq.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI.
Import QB9 Qbm QbY QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Import QRo QOS QJG Qo4 Qfq QJO Qof QNL.
Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ QbQ.
Import QJk QcM Qci Qax.
Import Qbq.
Import QSo QUk QBr QFb QaG.
Import QQ1 QQT QPf QUM QlG.
Import QHD QQH QS1 QyQ QSn QiT Qbu ProtectedGlobal QaW Qbi QT3 QUB Qbg QbX.
Import QQK QHN.
Import HostMemory.
Import QSx Qah.
Import QUN.
Import QTV QVN Qam Qar Qew Qdo Qtx QBo QVp QkV Qng QmF QyQ QTT QiJ.
Import Qaw QRy Qc1 QPr Qas Qzy QyY QaE QRa QhL QGh QVC QWs QP3 QsS Qhq Qhr QS9 QaH QMq Qs0 QaS Qb2 Qag QXs QWO QGw QEh QbP QaA Qh4 QcP QpR QXD QGT Qey Qbx Qbk QsN QTO QLr QRz QuW Qdh Qcy QHY Qg2 Qpa QaQ Qmk QEx QGS QXE QXi QjU QJK QXF QWi Qa5 QXt QXG ReceiptHistoryRelocationStep QVf ReceiptHistoryCoveredDestroy Qa6 QN2 QE8 QOH QkH Qbh Qxu QNU Qbb QrJ QlA Qd5 Qbn QaT Qer QaY QWf QP7 QQR QVB Qqt QWr Qdw QgP QjX QdJ Qdp Qjw Qim QbI QcT Qit Qwm QUP Qhg QRV Qwx Qfy QL9 QcS QR9 QWN Qq7 QWZ QWA QR3 QT5 QW4 QW0 QW8 QOi QYf Qvo Qsa Qvz QTy QK0 Qsb.
Import alignment.
Import panLang.
Import QH8.

Open Scope N_scope.
Import QXY QX3 QXW QXB QVg QwV QXp Qv9 QK4 QSL QXX QTv QXo QM6 QvS QXC QUq QeR Qbt QbC Qa4 Qbl Qbo QHd QV2 QzK.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QYB QYX QJT QV9 QvC QnM QyS Qda Qbr QxN Qzm QpY.
Import panLang.
Import QY4 QX1.
Import panLang.
Import Qs1 Qdx QXA Qcx QNc QMM QHW QJ1 QXV QxB QIt QbS QO7 QIa Qrq QI2 QMF QQS QMT Qyk QoC Qhu QuX QEF QGr Qli QWB QMW Qhx QLR Qk0 QM8 QJ8 QKZ QEG QRI QFc QzL QoJ QDv QuS QX4 QTf QDU QXH QTg QOn QNI QU1 QZ2 QbU.
Import QD8 Qru QFy QJm QYq Qev QeG Qcb Qkm Qbd Qc4 QST QrY QqT QiX Qdi QcB QrQ QlE QqV Quh QJF QFj.
Import alist.
Import QdC Qau QcA QcR QdN QkW QlX QIM QNg QHt Qni.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadS Qart Qrp Qvz Qd0 Qfq.
Import Qm7.
Import QacG Q9O QaIk QzE QIR QlO QsH QSz QHH Qhu.

Import Qbam QaaV QaU5 Qaot QaIj Qae4 QayG Q2k Q9y Qag3 QajU Qsa Qvo QahM Q9N Qahs.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QaVY Qa4R QaMY QbjH.
Import Qa6d.
Import QaOG.

Import Qa4M Qag3 Qvo QhT Qpi QNI QU1 QHP Qvz Qbb9 Qae4.
Import QafS QaAY QaEE Qas6 QaLK.
Import Qnl QbbM QaXv QkW Qm0 Qm1 Qhc Qah8.


Import QN QT QJ Qaf QaL Qdz Qah Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qau QQ.
Import Qaa QbH QcA Qfb QcI QdY Qbq Qa5 Qae Qan QbR.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import Qfr Qa0 Q00.
Import Qfw QdX.
Import Qc4 QdN Qac.
Import QcR Q5T QoP QLz QcB QaO Qai QaY.
Import Qazu QaoG QaDH QlE.

Import Qao0 QpU Qay.
Import QaL8.

Import QaPd.

Import QaPe.
Import Qaj0.
Import QaH4 QaMH QaIy Qgm Qacf Qad Qba Qdr.
Import QaOn QaOm.

Import Qaoj.
Import Qcu QaB QXL QaFW.
Import Qms QG3 QaJA QaKM QaG8.
Import Qaoq.
Import QaLn Qap QY.
Import QgY QhN Qcd QqV QaPf Qb4.

Import Qkm QcM Qey Qatb QaA QJH Qaak Qlf QaE QKq QsV QaDf Qaor Qaih QlO Qahs Q0V QamS QOL QaDo Qhu QCB Qa2p QaZK QUu.
Import QeA QfZ Qbr QaV.
Import Qa1a Qa2q QboU.
Import Qaxu QCN QpC.
Import Qb0 Qnv QhX Qxn QaVS.

Import Qcw Qit QhY QbG Qd0 QvE QaH6 QaFB QaH5 QaVp Qa3h QbX QaPi QaiR QI5 QcJ Qa1 Qcc Qa7t QUR Qs1 Qew Qa3n Qlg Qj1 QaYa QiX QbV Qdp QSr.
Import QrL QqP QYe QbgX QaNG Qgk Qov QaNH.
Import Qa0P.
Import Qa4G.
Import Qbjw.

Import QaIn QaHg QaqE QaW7 QbuR Qbo3 QbCa Qbyn QbFQ QbPe.
Local Opaque evaluate guest_table guestAst.

Import QaK7 Qat Qaa8.
Import QaOG QaMY Qa7 QaBU Qb3 QpU.

Import Qbkt QJN Qau3 QaMv QCF Qbr QaV Qoq QzC Qyw QgO Qbaw Qdg QaP.

Import QbFR QbhO QMe Qba8 Qid Qb5 QJE Qax Qch Qdz Qck QcK Qcd.


Import Qa36.
Import QafB.












Import Qaf.
Import QdF QbJ QbH.
Import QqB QSm.
Import QiS Qabc.
Import QbA QaK QcX Qqb Qaq Qb1 Qcm Qa0 QWe QAH.
Import QblA.
Import QeB.




Import QSX.
Import QRC QuP.
Import Qba2 Qbih Qan QU Qac.
Import QaWj QaDJ Qbgh Qvh Qbii.
Import Qa6O.


Import Qa2L.
Import Qbng Qbgi.


Import Qbkz Qmh Qx0.
Import QhK QmZ QNJ Q93.

Import QavI.
Import QaRr Qav QeP Qdv Qay QbF QaN3 Qmw QmW QaTr Qzi QzG QaTq.

Import QY5 QaVr QoS Qvd QxL Qai QaR QbS.
Import QuI Qdl Qec QbD.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.

Import QBJ QnS Qu2.
Import Qafc Qn7 QaTy.
Import QbcP Qa7U QaUC.
Import QaMv.
Import Qj5 Qbsp Qa0d Qbij.
Import QAA Qq6 Qrg Qagv Qt4 QC1 Qvt QatH QaO QBb Qaa Qa7 QbWj QbWg QbWh QbdX.
Import QaqF QaUc Qaob QbT Qa6r QbFS Qb75 Qb76 Qb77.
Import QaN QaF.

Local Opaque evaluate guest_table guestAst source_work.
 
Import QdO1.
Definition bloom_price:N:=2150000000000000000000.
Lemma bloom_lookup:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(block_bloom_mark(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Lemma no_bloom_body f ps p sh:FLOOKUP guest_table f=Some(ps,(p,sh)) ->block_bloom_mark p=false.
Proof.
intro D;unfold guest_table in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque guest_table.
 
Definition at_call (s:S)(p:prog 64)(u:S):=(p=block_bloom_call /\u=s) \/
exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt /\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom") then Some bloom_price else None.
Definition bloom_call_price:N:=statement_steps block_bloom_call+bloom_price.
Lemma call_quote:QdD.normal_quote_using(fun _ _=>None)bloom_only block_bloom_call=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work (s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->
Qfz.work_at(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qfz.work_at s block_bloom_call bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.contextual_quote(at_call s)block_bloom_mark _ (fun _ _=>None)bloom_only _ block_bloom_call bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _ [(-> & ->)|(ls & rt & En & ->)]Step.
+ right;unfold block_bloom_call,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+ exfalso;destruct En as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as <-|discriminate Q].
destruct V as[(-> & ->)|(ls & rt & En & ->)].
+ exfalso.
pose proof(no_bloom_body f ps block_bloom_call sh D)as X;clear -X;vm_compute in X;discriminate X.
+ exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value (s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as <-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(block_bloom_mark p))(Qc8.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order (t:S) raw safe:block_log_layout t raw safe ->block_bloom_layout t raw safe.
Proof.
intros(A & B & C & R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
 
Theorem bloom_call_entry (start e s:S) he bo raw data m cap:
mapped start ->base_addr start=n2w 2701131776 ->
reached QG.entry_call start bloom_allocation e ->reached QG.entry_call start block_bloom_call s ->
heap_ptr_at e he ->w2n he<=w2n heap_limit ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->block_log_rows e bo raw data m cap ->
lreach bloom_allocation e block_bloom_call s ->Qfz.work_at s block_bloom_call bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(reached_bloom_layout start s block_bloom_call M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(QdS.lreach_deccall _ _ _ _ _ _ _ _ R)as[(Bad & _)|(pc & ls & sh & val & z & (vs & Args & Look & _) & Call & _ & Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Me),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 256) val(proj1 Me)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at e p)in Hp;unfold heap_ptr_at in He,Hp;rewrite He in Hp;injection Hp as <-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in * end.
assert(Sb:s=b).
{ destruct(QdS.lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(w & _ & Right)]];[discriminate Bad| |].
- destruct(QdS.lreach_first _ _ _ _ Left)as[(_ & E)|(q & u & E & _)];[exact E|inversion E].
- exfalso;pose proof(Qc8.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in *;clear Sb s.
assert(Lb:has_word b(strlit "bloom")he)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e |+(strlit "heap_ptr",ValWord(heap_next he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h & _ & X & _);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs & Vals & Look & _).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as <-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qfz.work_at ?x _ _=>set(entry:=x)end.
assert(O:has_word entry(strlit "out")he)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:has_word entry(strlit "logs")raw)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:heap_ptr_at entry(heap_next he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(heap_next he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:bloom_setup entry(heap_next he(n2w 256))he sponge_state_address sponge_pad_address sponge_frontier).
{ unfold bloom_setup;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(block_log_rows_layout e entry bo raw data m cap he He Rows
(fun a _ _=>eq_trans (eq_refl:memory entry a=memory b a) (f_equal (fun mem=>mem a) Mb))) as(Count & _ & Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L (layout_order _ _ _ Cells) _).
rewrite Count.
destruct Rows as(h & _ & _ & Front & (_ & _ & Fits & Low & High & Top) & _).
change(w2n heap_limit)with 2952790016 in Top.
change(w2n sponge_frontier)with 2701132496 in Front;lia.
Qed.

Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>ends_late d s0 k ->loop_exit_facts(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->covered_budget block_bloom_call bloom_call_price.
Proof.
intros Two Exits;refine(covered_budget_late d _ _ _).
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ literal_indexed(covered_both _ _ covered_histories Exits)))).
intros input ctxt s0 k (D & (Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout) & (Meter & _) & Exit) Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0) in *.
assert(Roots:timed_driver_meter start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(seeded_executing_records input ctxt s0 k D Roots Next)as Records.
destruct(above_heads_supply_inputs input ctxt s0 k D Output Layout Records)as(Sites & Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:execution_index_entries start).
{ apply(execution_entries_from_prefix input ctxt s0 k D Sites (Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(all_indexed_descriptor_inputs input ctxt s0 k D Sites Entries)as Inputs.
destruct(checked_pair_order start M B(live_saved_pairs_sound _(proj1 M)Sites))as(U & P).
destruct(raised_transaction_cut QG.entry_call start 0 U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _);destruct(Inside(N.le_0_l _))as((Seeds & _) & _).
destruct(bloom_call_path start s M As)as(b & last & e & Rb & Tail & Way & Rest).
assert(Ce:1+1<=clock e).
{ pose proof(late_exit d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Rest))as Z;lia. }
destruct(rows_at_bloom input ctxt s0 k 1 b last e D U1 P1 Seeds(withdrawal_vectors input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>list_checked_vectors start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late) Rb Tail Way Ce)as(bo & raw & data & m & cap & he & Ae & He & Le & Bo & Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Rows Rest r t j E Ok W).
Qed.
End QdO2.

Module Qb8U.

Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QbjL.
Import QaV Qaa QOY Qa1b QaUk QaYr Qa1c Qbcf Qcio QYt QXj QaM.
Import Qvr QKe QaKV QaRc QRA QUS Q19 Qvt QBM Qar0 QaR8 Qa6s Qao Qb3 QdD.
Import Qaqq QaYu QaIp QbfP QbuS.
Import QbKs QchL.
Import QbUU Qctf Qb8p Qau1.
Import Qb03 QbFX Qxa Qa4Z QaBL Q6H.
Import Qcth Qcti Qctj QOX.
Import Qb1z Qctl QaGc.
Import QbUN QaOI QbFY QchQ QakG Qaov QayV.
Import QctJ QcKJ QcKK.
Import QcKL QcKP.
Import QbKH Qb8R.
Import Qb8S QcKX QcKY.
Import QcK0 Qct7 Qaws Qcis QdOE.
Import Qct8 QcK1.
Import QcK2 QcK3.
Import Qcit QcK5 QcK6 QcK7.
Import Qb8q.
Import QcLc Qc81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QVF QdOU Qciu Qb1x Qc8N QcKE QbyB Qb79 QbdX QbKM QaBL Qb0 QbdV Qxa Qvt Qrg Qt4 QC1 QFU.
Import QcLd Qc82 Qvr.
Import Classical_Prop.
Import QIx.

Definition fixed:N:=22963823575317701675858.
Definition last p:=QcLe.allowance fixed (block_cost p).
Theorem pool_block (p:prices) rate a b d k k0 total:
(forall cost,region_quote Qcub.cheaper_marks silent (known_env cost) QbPw.final_part=Some(open_value cost(fixed,QcLe.final_sites))) ->
420000000000000<=rate -> covered_paid rate system_program a -> covered_paid rate tx_iteration b -> covered_paid rate request_program d ->
QbVf.pool (last p) (block_cost p) a (4+floor_loop_price b) d 15%nat beacon_call_site=Some k ->
QbVf.pool (last p) (block_cost p) 0 (4+floor_loop_price b) d 15%nat beacon_call_site=Some k0 ->
k0+rate*251658241<=k+rate*234880305 ->
region_quote (from_beacon (k+rate*234880305)) silent block_known block_body=Some total ->
joined_block p total.
Proof.
intros Final Big S T Req Price Free Gap Head.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts)
(covered_both _ _ (QdO2.covered_bloom_call_late 17 ltac:(lia) (Qb79.covered_exit_facts_hold covered_facts covered_histories)) (covered_both _ _ S (covered_both _ _ T (covered_both _ _ Req (covered_both _ _ QajB.sharp_set (covered_both _ _ QajB.sharp_root Qb1y.state_root_low)))))))).
intros input ctxt s0 r ((D & Facts) & CheapBloom & System & Rows & Request & SetCost & RootCost & Z) Calls.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
assert(Bloom:reached_budget QG.entry_call (set_clock r s0) block_bloom_call bloom_call_price).
{ intros a0 z v j At Map E Nt W;refine(N.le_trans _ _ _ (CheapBloom a0 z v j At Map E Nt W) _);vm_compute;discriminate. }
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock r s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
refine(priced_head _ _ _ _ Head).
intros u z v j At Mu E Nt W.
destruct(beacon_room (set_clock r s0) u M B U P At)as(H & Cap).
pose proof(QcLd.priced_live_loop input ctxt s0 r rate b D M B U P Rows)as Loop.
pose proof(QcLe.final_paid fixed Final (set_clock r s0) (block_cost p) M CheapBloom Calls SetCost RootCost Z rate Big)as Done.
destruct(classic(exists sys,reached QG.entry_call (set_clock r s0) system_program sys))as[(sys & Reach)|Absent].
2:{ assert(Empty:returns_paid rate QG.entry_call (set_clock r s0) system_program 0).
{ intros sys Reach;exfalso;apply Absent;exists sys;exact Reach. }
pose proof(QbVf.pool_ok (last p) (set_clock r s0) (block_cost p) rate 0 (4+floor_loop_price b) d M Bloom Calls Empty Request Loop Done k0 Free)as Cheap.
pose proof(Cheap u At Mu H z v j E Nt W)as X.
exact(N.le_trans _ _ _ (N.le_trans _ _ _ X (proj1(N.add_le_mono_l _ _ k0) (N.mul_le_mono_l _ _ rate Cap))) Gap). }
destruct(journal_floor input ctxt s0 r sys 0 D Reach (N.le_0_l _) U P u At)as(hp & Ph & Low & High).
assert(Reduced:room u<=234880305).
{ rewrite(room_at u hp Ph High);change(w2n heap_limit)with 2952790016;lia. }
pose proof(QbVf.pool_ok (last p) (set_clock r s0) (block_cost p) rate a (4+floor_loop_price b) d M Bloom Calls System Request Loop Done k Price)as Run.
pose proof(Run u At Mu H z v j E Nt W)as X.
exact(N.le_trans _ _ _ X (proj1(N.add_le_mono_l _ _ k) (N.mul_le_mono_l _ _ rate Reduced))).
Qed.
End Qb8U.

Module Qc83.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Import QbjL.
Import QaV Qaa QOY Qa1b QaUk QaYr Qa1c Qbcf Qcio QYt QXj QaM.
Import Qvr QKe QaKV QaRc QRA QUS Q19 Qvt QBM Qar0 QaR8 Qa6s Qao Qb3 QdD.
Import Qaqq QaYu QaIp QbfP QbuS.
Import QbKs QchL.
Import QbUU Qctf Qb8p Qau1.
Import Qb03 QbFX Qxa Qa4Z QaBL Q6H.
Import Qcth Qcti Qctj QOX.
Import Qb1z Qctl QaGc.
Import QbUN QaOI QbFY QchQ QakG Qaov QayV.
Import QctJ QcKJ QcKK.
Import QcKL QcKP.
Import QbKH Qb8R.
Import Qb8S QcKX QcKY.
Import QcK0 Qct7 Qaws Qcis Qc8Z.
Import Qct8 QcK1.
Import QcK2 QcK3.
Import Qcit QcK5 QcK6 QcK7.
Import Qb8q.
Import QcLc Qct9 Qc81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QeP Qdg QaM2 Qrg.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.


Theorem warm_tx_paid:covered_budget destroy_program destroy_given ->blob_price_fine ->covered_paid both_rate tx_iteration both_iteration_flat.
Proof.
intros G Bl;
assert(D:deletions_bounded) by(refine(covered_map _ _ _ (deletion_counts covered_facts covered_histories));intros input ctxt s0 k H u R _;exact(H u R)).

refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts) marked_transactions) (raw_vector_budget covered_facts covered_histories))(covered_both _ _ (covered_lists G Bl)(covered_both _ _ covered_row_counts(covered_both _ _ (covered_both _ _ covered_receipt QcK9.state_restore_covered)(covered_both _ _ (transaction_merge_work covered_facts covered_histories)(covered_both _ _ (low_heap_at covered_facts covered_histories band_tx_rate ltac:(vm_compute;discriminate))(covered_both _ _ (covered_both _ _ (transaction_merge_delta covered_facts covered_histories) D)(covered_both _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k ((((Setup & Facts) & Destroy) & Log) & (L & _) & Counts & (Receipt & Undo) & Merge & Bld & (Mrg & Dels) & (Frames & Rows) & Sweep).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
unfold start_setup in Setup;pose proof(declaration_base _ _ _ Setup)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(exchange_both band_tx_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M (hot_here _ M B U P) (fun x R=>cut_entry_arenas _ x 0 M B U P (N.le_0_l _) R) L Rows Counts (tx_loops_ok _ M Counts Dels L Log) Receipt Undo Merge Frames Sweep x Rx Mx Hx (Destroy x Rx) d (Bld x Rx d _ _) _).
- intros z Rz;exact(Acc(more_clock 1 z)(more_reached 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(more_clock 1 z)(more_reached 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.


Print warm_tx_bound.
End Qc83.

Module QdO3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Import QbyB QbPw Qb1x.
Definition new_bloom_price:N:=statement_steps block_bloom_call+2150000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if block_bloom_mark p then Some new_bloom_price else None.
Definition final_sites:=List.map strlit ["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition final_fixed:N:=22963823575317701675858.
Print final_fixed.
Lemma final_structure:marked_open cheaper_marks (fun _ _=>None) known_symbol final_part=Some(final_fixed,final_sites).
Proof. vm_compute;reflexivity. Qed.
Theorem final_calculation cost:region_quote cheaper_marks silent (known_env cost) final_part=Some(open_value cost(final_fixed,final_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ final_structure).
- intros g b t H;discriminate H.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply static_quoted].
Qed.
End QdO3.

Module Qbd3.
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
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import QmT Qap Qij QcG QbT.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(f=strlit "nodedb_build") && bool_decide(k=strlit "nodedb")|_=>false end.
Example early_array_exclusion:forallb(excluded_entry transaction_array_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site transaction_array_mark early_calls a=true ->transaction_array_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.


Example array_writers_exclusion:forallb(excluded_entry transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(excluded_entry transaction_array_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
transaction_array_mark p=true ->reached QG.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach transaction_array_mark init_only array_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.
End Qbd3.

Module QbKN.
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
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import Qbd3 Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import Qbd3.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(excluded_entry transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder (q:prog 64):=forall F root(start s u:state 64 F) p,
mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->
exists d c,reached root start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ array_excluded_callers _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) X Tail);congruence.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At)) as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq input_call after_decode).
Proof.
intros F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ array_excluded_callers input_call _ p u (proj1(path_mapped _ _ _ _ M At)) eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(function_body guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QbKN.

Module QcLf.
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
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import Qbd3 Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly QbKN Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call verify_call.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F) p si low:
mapped c ->has_word c(strlit "si")si ->allocated_through low(globals c) ->
reached after_decode c p u ->transaction_array_mark p=true ->
exists h t root,has_word h(strlit "si")si /\has_word h(strlit "root")root /\memory h=memory c /\
low<=w2n root /\heap_ptr_at h(heap_next root(n2w 32)) /\w2n root+32<=w2n(heap_next root(n2w 32)) /\
w2n(heap_next root(n2w 32))<=w2n heap_limit /\reached after_decode c payload_hash_call h /\
evaluate(payload_hash_call,h)=(None,t) /\reached verify_call t p u.
Proof.
intros M Si (root & Ptr & Low & Fit) Path Mark;pose proof(proj1 M) as C.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
unfold after_decode in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl) as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(excluded_reach _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & Tick) end.
injection Args as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as B S T;rewrite <- B,<- S in *|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 32) v C eq_refl Run) as(r & Hp & Room & Ceiling & -> & Mem & G) end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r)) in Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Fit);change(w2n root+32<=w2n(heap_next root(n2w 32))) in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st) in * end.
assert(Here:reached after_decode c hash_then_verify h) by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u) in Tail.
assert(Ch:code h=guest_table) by exact(path_code _ _ C _ _ Here).
destruct(reach_first _ _ _ _ Tail) as[(<- & _)|(q & v & Step & More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+ lazymatch type of More with reached ?body ?st _ _=>pose proof(excluded_reach _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+ exists h,v,root;split;[unfold h,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply bind_same|];split;[exact Mem|];split;[exact Low|];split.
* unfold h,heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
* split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QcLf.

Module QcLg.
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
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import Qbd3 Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly QbKN Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Example post_decoder_floor_checks:
excludes_site mem_init_mark after_memory_init after_decode=true /\
check_marks [] after_decode=true /\writes_other_heap after_decode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F) p low:code c=guest_table ->
allocated_through low(globals c) ->reached after_decode c p u ->transaction_array_mark p=true ->
allocated_through low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit & Marks & Pure).
refine(runtime_heap_floor after_decode c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_decode c q y C NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->heap_ptr_at u array ->
exists d c base,reached QG.entry_call(set_clock k s0) input_call d /\evaluate(input_call,d)=(None,c) /\
reached after_decode c p u /\ heap_ptr_at d base /\ let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word c(strlit "si")si /\memory c si=panSem.Word(heap_next si(n2w 96)) /\
memory c(heap_next si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n array /\
w2n si+96<=w2n array /\w2n(heap_next si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark) as(d & c & At & Run & Suffix).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Run) as(base & Ptr & Local & Obj & Raw & Gap).
destruct(installed_decoder_reservation input ctxt s0 k d c D At Run) as(other & Ptr2 & Floor).
unfold heap_ptr_at in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as <-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At))) as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark) as(hp & H & Bound & _).
unfold heap_ptr_at in Arr;rewrite Arr in H;injection H as <-.
unfold decoded_object_end in Bound;apply N.max_lub_iff in Bound as(B1 & B2);unfold input_heap_floor in B2.
exists d,c,base;repeat split;assumption || lia.
Qed.
End QcLg.

Module Qc84.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6q Qag QaIs Q8D QaIt QaL QgX Qau QaU QaB.
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaYN Qae9 QadE Qly Q9A Qaed Qzg QoH.
Import QaBp Qagw Qafo Qafn QadT Qae5 Qk2 QkZ QmS Qnk.
Import Qa3Y QajD Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc Qaqr Qaq8 Qah QaW QaZ.
Import Qa5h Qa5i QcLf Qbd3 QaDG Qara QaoW QcLg QbW QaP.
Local Opaque guestAst evaluate_decls.
Import Qa6K Qaly QalG Qalc.
Import Qa6L QbT Qap Qay.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)input_call d ->evaluate(input_call,d)=(None,c) ->
reached after_decode c p u ->transaction_array_mark p=true ->heap_ptr_at d base ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in let pl:=heap_next si(n2w 96) in
memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->
exists t,reached verify_call t p u /\mapped t /\guest_arenas t /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\w2n sponge_frontier<=w2n si /\w2n si<=w2n pl /\allocated_through (N.max (w2n si+96)(w2n pl+136))(globals t) /\has_word t(strlit "si")si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word(base+n2w 62)%w /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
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
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G',Hfin;rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qav.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & Front & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
exists t;split;[exact Rt|];split;[exact(mapped_preserved _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End Qc84.

Module QbPx.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbKN Qbd3 Qax Qaa Qk2 Qab QoH Qbc Qbq.
Definition attempt_body:=function_body guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F) p si,code s=guest_table ->has_word s(strlit "si")si ->
reached q s p u ->transaction_array_mark p=true ->
exists b,reached attempt_body b p u /\has_word b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply bind_other;assumption) Tail Mark) end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->
forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(excluded_reach _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh (s u:state 64 F) si pc ls rt p:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->
code s=guest_table ->has_word s(strlit "si")si ->QJ.entry_call s f [loc "si"] pc ls rt ->
reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->
exists b,reached attempt_body b p u /\has_word b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si (vs & Args & Look & _) Tail Mark;cbn [extra.OPT_MMAP loc eval] in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark) end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->
excludes_site transaction_array_mark outside_array_callers handler=true ->
forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler)))) f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(excluded_reach _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->
transaction_array_mark(DecCall key sh f [loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->
forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(excluded_reach _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End QbPx.

Module Qc85.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbKN Qbd3 Qax Qaa Qk2 Qab QoH Qbc Qbq.
Import QbPx.
Local Transparent guest_table.
Lemma forwards_attempt_l1:forwards_attempt_input(function_body guestFn_attempt_l1).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with (child:=function_body guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_here|reflexivity].
Qed.
Lemma forwards_attempt_l2:forwards_attempt_input(function_body guestFn_attempt_l2).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with (child:=function_body guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l1|reflexivity].
Qed.
Lemma forwards_attempt_l3:forwards_attempt_input(function_body guestFn_attempt_l3).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with (child:=function_body guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l2|reflexivity].
Qed.
Lemma forwards_attempt_l4:forwards_attempt_input(function_body guestFn_attempt_l4).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with (child:=function_body guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l3|reflexivity].
Qed.
Lemma forwards_attempt_l5:forwards_attempt_input(function_body guestFn_attempt_l5).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with (child:=function_body guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l4|reflexivity].
Qed.
Lemma forwards_attempt_l6:forwards_attempt_input(function_body guestFn_attempt_l6).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with (child:=function_body guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l5|reflexivity].
Qed.
Lemma forwards_attempt_l7:forwards_attempt_input(function_body guestFn_attempt_l7).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with (child:=function_body guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l6|reflexivity].
Qed.
Lemma forwards_verify_stateless_new_payload:forwards_attempt_input(function_body guestFn_verify_stateless_new_payload).
Proof.
do 2 (apply forwards_decl;[discriminate|]).
apply forwards_left;[reflexivity|].
eapply forwards_handler with (child:=function_body guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l7|reflexivity].
Qed.
Lemma forwards_verify_call:forwards_attempt_input verify_call.
Proof.
eapply forwards_binding with(child:=function_body guestFn_verify_stateless_new_payload)(rt:=One);
[vm_compute;reflexivity|exact forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End Qc85.

Module Qb8V.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbKN Qbd3 Qax Qaa Qk2 Qab QoH Qbc Qbq.
Import QbPx QY Qci QJD Qdb.
Definition attempt_validation:=match attempt_body with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:
attempt_body=Dec(strlit "pl") One(header_load(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F) p si pl:
reached attempt_body s p u ->transaction_array_mark p=true ->
has_word s(strlit "si")si ->memory s si=panSem.Word pl ->
let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u /\has_word v(strlit "pl")pl /\has_word v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>
destruct(scalar_load_word _ _ _ H) as(ptr & ->);
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 0) Si) H) as X;
rewrite(proj1 WORD_ADD_0),M in X;injection X as <- end.
split;[|split;[apply bind_same|apply bind_other;[discriminate|exact Si]]].
destruct(reach_first _ _ _ _ Tail) as[(<- & _)|(a & t & Step & More)];[discriminate Mark|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ More) as[(<- & _)|(q & z & Impossible & _)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn [evaluate_body] in H;injection H as <- end;exact More.
Qed.
End Qb8V.

Module Qb1A.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbKN Qbd3 Qax Qaa Qk2 Qab QoH Qbc Qbq.
Import QbPx QY Qci QJD Qdb.
Import Qb8V QlI.
Definition headers_body:=function_body guestFn_validate_headers.
Definition headers_result_shape:=Comb [One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh") headers_result_shape (strlit "validate_headers")
[header_load(strlit "si")72;header_load(strlit "si")80] headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F) ret:
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists n,has_word s(strlit "n")n /\w2n n<=256.
Proof.
intro E;destruct(after_raise_guard _ _ _ _ _ _ _ E) as(Test & _).
destruct(cmp_lower_false _ _ _ Test) as(x & n & X & N & Le).
cbn [eval] in X;injection X as <-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup (arr n:word 64) pc ls rt:
lookup_code guest_table(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->
pc=headers_body /\ls=(FEMPTY |+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape))) by(vm_compute;reflexivity).
rewrite H;destruct(_ && _)%bool;[intros E;injection E as <- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F) p si:
code s=guest_table ->has_word s(strlit "si")si ->
reached attempt_validation s p u ->transaction_array_mark p=true ->
exists arr n en mid ret,
gas_cell s si 72=panSem.Word arr /\gas_cell s si 80=panSem.Word n /\w2n n<=256 /\
code en=code s /\memaddrs en=memaddrs s /\memory en=memory s /\globals en=globals s /\has_word en(strlit "arr")arr /\has_word en(strlit "n")n /\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl) as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & _) end.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")72)) as[a|] eqn:A;[|discriminate Args].
destruct(eval s(header_load(strlit "si")80)) as[b|] eqn:B;[|discriminate Args].
destruct(scalar_load_word _ _ _ A) as(arr & ->);destruct(scalar_load_word _ _ _ B) as(n & ->);injection Args as <-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> & Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;
destruct(returning_header_count _ _ _ E) as(v & V & Le);
change(Some(ValWord n)=Some(ValWord v)) in V;injection V as <- end.
split;[exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Si) A)|].
split;[exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Si) B)|].
repeat split;assumption || reflexivity.
Qed.
End Qb1A.

Module Qc86.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbKN Qbd3 Qax Qaa Qk2 Qab QoH Qbc Qbq.
Import QbPx QY Qci QJD Qdb.
Import Qb1A Qad.
Import QlB QcD QaC Qag Qbl QaM QQ QaI QuF.
Import QaaI Qcp QkJ.
Import QpG Qau Qce.
Import QbmJ QiV QMd.
Import Qbpr.
Import Qa2B QgQ Q2l QaFg QaA QaU Qazb Qay Qat.
Import Parameters.
Import Qbvn QZ.
Import Qaee QbyR Qa6E Qcy QeJ QaA Qf8 QaW ProtectedGlobal QaM Qau Qy9 Qab Qa1 Qao.
Import alignment.
Import Qa7L QOM.
Import QbGs Qxz QdQ.
Import QbaS QaB Qag.
Import QbcC.
Import Qb8V Qb1A QcjT QZ QaP.
Import Qap Qij Qah QbT.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys :
keeps_key (strlit "keccak_st") after_keccak_init headers_body &&
keeps_key (strlit "keccak_pad") after_keccak_init headers_body = true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_continuation_input {F}(s u:state 64 F) p si pl raw st pad:
mapped s ->guest_arenas s ->allocated_through(N.max(w2n si+96)(w2n pl+136))(globals s) ->
has_word s(strlit "si")si ->has_word s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->
reached Qb8V.attempt_validation s p u ->transaction_array_mark p=true ->
exists v,reached headers_after v p u /\mapped v /\guest_arenas v /\
has_word v(strlit "si")si /\has_word v(strlit "pl")pl /\memory v si=panSem.Word pl /\memory v pl=panSem.Word raw /\
allocated_through(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory s a).
Proof.
intros M (hp & fp & sp & P & O) (other & Ptr & Floor & Cap) Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P) in Ptr;injection Ptr as <-.
destruct(attempt_passes_headers s u p si (proj1 M) Si Path Mark) as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en) by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:arena_pointers en hp fp sp) by(unfold arena_pointers;rewrite G;exact P).
pose proof(fun a L R Top=>validated_headers_preserve_cell en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) As Ap L R Top Run) as Keep.
destruct(Keep si S B ltac:(lia)) as(fin & Grow & Pf & Of & SiMem).
destruct(Keep pl ltac:(lia) ltac:(lia) ltac:(lia)) as(_ & _ & _ & _ & PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(mapped_preserved _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply bind_other;[discriminate|exact Si]|];split;[apply bind_other;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart) in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _) headers_scratch_keys) as(Ks & Kp).
destruct(proj1(andb_true_iff _ _) checked_scratch_keys) as(Ts & Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st)) by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad)) by(rewrite G;exact Pad).
split;[exact(eq_trans(run_keeps_key _ _ Ts (headers_body,en) (proj1 Me) Ks _ _ Run) EnSt)|
split;[exact(eq_trans(run_keeps_key _ _ Tp (headers_body,en) (proj1 Me) Kp _ _ Run) EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia) ltac:(lia) ltac:(lia)) as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qc86.

Module QdO4.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6q Qag QaIs Q8D QaIt QaL QgX Qau QaU QaB.
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaYN Qae9 QadE Qly Q9A Qaed Qzg QoH.
Import QaBp Qagw Qafo Qafn QadT Qae5 Qk2 QkZ QmS Qnk.
Import Qa3Y QajD Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc Qaqr Qaq8 Qah QaW QaZ.
Import Qa5h Qa5i QcLf Qbd3 QaDG Qara QaoW QcLg QbW QaP.
Local Opaque guestAst evaluate_decls.
Import Qa6K Qaly QalG Qalc.
Import Qa6L QbT Qap Qay.
Import Qc84 QbPx Qc85 Qb8V Qb1A Qc86.
Theorem installed_after_headers input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->heap_ptr_at u array ->
exists base v,let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in let pl:=heap_next si(n2w 96) in
reached headers_after v p u /\mapped v /\guest_arenas v /\has_word v(strlit "si")si /\has_word v(strlit "pl")pl /\
memory v si=panSem.Word pl /\memory v pl=panSem.Word(base+n2w 62)%w /\allocated_through(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord sponge_state_address) /\
FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord sponge_pad_address) /\ w2n sponge_frontier<=w2n si<=w2n pl /\
exists d c,reached QG.entry_call(set_clock k s0)input_call d /\evaluate(input_call,d)=(None,c) /\heap_ptr_at d base /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr) as(d & c & base & At & Dec & Suffix & Hp & _ & Obj & Raw & _).
destruct(verify_inherits_input_layout input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)
as(t & Rt & Mt & Arena & (St & Pad & As & Ap & Pads & Top) & Front & Order & Floor & Si & O & R & Before).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *;set(pl:=heap_next si(n2w 96)) in *.
destruct(forwards_verify_call _ t u p si (proj1 Mt) Si Rt Mark) as(b & Rb & Sib & Mem & Gl & Cb & Db).
assert(Mb:mapped b) by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:guest_arenas b) by(destruct Arena as(h & fp & sp & P & Or);exists h,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl) by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob) as(V & Plb & Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en) in * end.
assert(Fb:allocated_through(N.max(w2n si+96)(w2n pl+136))(globals b)) by(rewrite Gl;exact Floor).
destruct(header_continuation_input entry u p si pl (base+n2w 62)%w sponge_state_address sponge_pad_address Mb Ab Fb Siv Plb Ob
ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)
ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord sponge_state_address));rewrite Gl;exact St)
ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord sponge_pad_address));rewrite Gl;exact Pad)
As Ap ltac:(lia) ltac:(lia) Order V Mark) as(v & Tail & Mv & Av & Sv & Pv & ObjV & RawV & Fv & Stv & Padv & After).
exists base,v;cbn zeta;repeat first [assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End QdO4.

Module QcLh.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbKN Qbd3 Qax Qaa Qk2 Qab QoH Qbc Qbq.
Import QbPx QY Qci QJD Qdb.
Import Qb1A Qbsd Qaj Qq3 QlI.


Definition payload_gas_suffix := match headers_after with
|Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))))=>tail|_=>panLang.Skip end.


Definition array_suffix {F}(a b:prog 64)(s:state 64 F) p u:
code s=guest_table -> excludes_site transaction_array_mark outside_array_callers a=true ->
reached(Seq a b)s p u -> transaction_array_mark p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.












Lemma guard_zero_on_fallthrough {F} g tag arg (s t:state 64 F):
evaluate(If g (Raise tag arg) panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn [negb] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_ && _)%bool;discriminate E.
Qed.
End QcLh.

Module QdO5.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbKN Qbd3 Qax Qaa Qk2 Qab QoH Qbc Qbq.
Import QbPx QY Qci QJD Qdb.
Import Qb1A Qbsd Qaj Qq3 QlI.
Import QcLh QaUz Qae.
Definition gas_limit_args:= [header_load(strlit "pl")88;header_load(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _ (Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
Theorem transaction_database_frame {F}(s u:state 64 F)p pl limit:
code s=guest_table ->has_word s(strlit "pl")pl ->gas_cell s pl 88=panSem.Word limit ->
reached payload_gas_suffix s p u ->transaction_array_mark p=true ->
exists v,reached db_bindings v p u /\memory v=memory s /\globals v=globals s /\has_word v(strlit "pl")pl /\5000<=w2n limit /\ memaddrs v=memaddrs s /\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Slot Path Mark;rewrite gas_limit_to_database in Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(b & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ array_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Clock) end.
cbn [gas_limit_args extra.OPT_MMAP] in Args;destruct(eval s(header_load(strlit "pl")88)) as[a|] eqn:A;[|discriminate Args];
destruct(eval s(header_load(strlit "parent")104)) as[b|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ A) as(lim & ->);destruct(scalar_load_word _ _ _ B) as(parent & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 88) P) A) as L;change(gas_cell s pl 88=panSem.Word lim) in L;rewrite Slot in L;injection L as <-.
assert(Fn:FLOOKUP guest_table(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(gas_check_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st) in * end.
match goal with Body:evaluate(gas_check_body,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(gas_check_frame en mid parent rv C eq_refl Body) as Data;
assert(Cb:code bound=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C));
assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv) by(unfold bound;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity) end.
destruct(array_suffix gas_ok_gate db_bindings bound p u Cb eq_refl Tail Mark) as(v & Passed & R).
pose proof(guard_zero_on_fallthrough _ _ _ _ _ Passed) as Test.
match goal with Body:evaluate(gas_check_body,?en)=(Some(panSem.Return ?rv),?mid)|-_=>assert(NZ:rv<>ValWord(n2w 0)) by
(intros Zero;rewrite Zero in Value;cbn [gas_ok_gate eval loc] in Test;rewrite Value in Test;discriminate Test);
pose proof(admitted_gas_minimum en mid limit rv eq_refl NZ Body) as Min end.
pose proof(fallthrough_raise_guard _ _ _ _ _ Passed) as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply bind_other;[discriminate|exact P]|split;[exact Min|]].
split;[match goal with Body:evaluate(gas_check_body,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body)) end|].
intros l Ne;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QdO5.

Module QdO6.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbKN Qbd3 Qax Qaa Qk2 Qab QoH Qbc Qbq.
Import QbPx QY Qci QJD Qdb.
Import Qb1A Qbsd Qaj Qq3 QlI.
Import QcLh.
Definition layout_view {F} (s:state 64 F) l g :=
(FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->
strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path (b:prog 64) :=forall F(s u:state 64 F)p,
code s=guest_table ->reached b s p u ->transaction_array_mark p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(reach_first _ _ _ _ R) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark) as(v & V & H) end.
exists v;split;[exact V|];intros l g N P B G;rewrite (H l g N P B G);destruct Ne as [->| ->];unfold layout_view;cbn [set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_prefix a b:excludes_site transaction_array_mark outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->
gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X Keep Next F s u p C R Mark;destruct(array_suffix _ _ _ _ _ C X R Mark) as(z & E & Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C) Tail Mark) as(v & V & H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans (H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma layout_global k e b:(k=strlit "block_hashes" \/ k=strlit "block_hashes_n") ->gas_layout_path b ->gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply layout_prefix;[reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as <-.
intros l g N Fresh B G;destruct Ne as [->| ->];unfold layout_view;cbn [set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_guard a b:excludes_site transaction_array_mark outside_array_callers a=true ->is_raise_guard a=true ->gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X G P;apply layout_prefix;[exact X| |exact P];intros F s t E;destruct(raise_guard_completed _ G _ _ _ E (or_introl eq_refl)) as(_ & ->);red;reflexivity.
Qed.
Theorem header_gas_layout:gas_layout_path headers_after.
Proof.
unfold headers_after,Qb8V.attempt_validation,attempt_body,function_body,guestFn_run_attempt;cbn iota.
apply layout_decl;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_decl;[auto|].
apply layout_global;[auto|];apply layout_global;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_guard;[reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End QdO6.

Module QcLi.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6q Qag QaIs Q8D QaIt QaL QgX Qau QaU QaB.
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaYN Qae9 QadE Qly Q9A Qaed Qzg QoH.
Import QaBp Qagw Qafo Qafn QadT Qae5 Qk2 QkZ QmS Qnk.
Import Qa3Y QajD Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc Qaqr Qaq8 Qah QaW QaZ.
Import Qa5h Qa5i QcLf Qbd3 QaDG Qara QaoW QcLg QbW QaP.
Local Opaque guestAst evaluate_decls.
Import Qa6K Qaly QalG Qalc.
Import Qa6L QbT Qap Qay.
Import Qc84 QbPx Qc85 Qb8V Qb1A Qc86.
Import QdO4 QcLh.
Import QcjW.
Import QdO5 QdO6.
Theorem installed_database_layout input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->
transaction_array_mark p=true ->heap_ptr_at u array ->
exists base b,let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in let pl:=heap_next si(n2w 96) in
reached db_bindings b p u /\mapped b /\guest_arenas b /\has_word b(strlit "si")si /\has_word b(strlit "pl")pl /\
allocated_through(N.max(w2n si+96)(w2n pl+136))(globals b) /\
FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord sponge_state_address) /\
FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord sponge_pad_address) /\w2n sponge_frontier<=w2n si<=w2n pl /\
gas_cell b pl 88=panSem.Word(n2w(declaredGasLimit input)) /\5000<=declaredGasLimit input /\
exists d c,reached QG.entry_call(set_clock k s0)input_call d /\evaluate(input_call,d)=(None,c) /\heap_ptr_at d base /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory b a=memory c a).
Proof.
intros D Cap Path Mark Arr;destruct(installed_after_headers input ctxt s0 k p u array D Path Mark Arr)
as(base & h & Rest & M & Arena & Si & Pl & Obj & Raw & Floor & St & Pad & Order & d & c & Site & Dec & Hp & Saved).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *;set(pl:=heap_next si(n2w 96)) in *.
destruct(header_gas_layout _ h u p (proj1 M) Rest Mark) as(v & R & View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal (fun x=>fst(fst(fst x))) (View l (strlit "heap_ptr") N P ltac:(discriminate) ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal (fun x=>snd(fst(fst x))) (View (strlit "si") g ltac:(discriminate) ltac:(discriminate) B N)). }
pose proof(View (strlit "si")(strlit "heap_ptr") ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)) as Fixed.
pose proof(f_equal (fun x=>snd(fst x)) Fixed) as Mem;change(memory v=memory h) in Mem.
pose proof(f_equal snd Fixed) as Dom;change(memaddrs v=memaddrs h) in Dom.
assert(Cv:code v=guest_table) by(rewrite <-(reached_code _ _ _ _ R),(reached_code _ _ _ _ Rest);apply M).
assert(Pv:has_word v(strlit "pl")pl) by(unfold has_word;rewrite L by discriminate;exact Pl).
pose proof(installed_decoded_gas input ctxt s0 k d c base D Site Dec Hp) as Gas;cbn zeta in Gas;fold si pl in Gas.
assert(Limit:gas_cell v pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ unfold gas_cell in *;rewrite Mem,Saved;[exact Gas| |];destruct Floor as(hp & _ & Span & Hi);
rewrite frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Hi;change(dimword 64) with 18446744073709551616;lia);lia. }
destruct(transaction_database_frame v u p pl _ Cv Pv Limit R Mark) as(b & Rb & Mb & Gb & Pb & Min & Db & Lb).
rewrite w2n_n2w,N.mod_small in Min by(change(declaredGasLimit input<18446744073709551616);lia).
exists base,b;cbn zeta;fold si pl;split;[exact Rb|].
assert(Cb:code b=guest_table) by(rewrite <-(reached_code _ _ _ _ Rb),(reached_code _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ destruct Arena as(hp & fp & sp & (H & Fp & Sp) & A);exists hp,fp,sp;split;[unfold arena_pointers;rewrite Gb;repeat rewrite G by discriminate;auto|exact A]. }
split;[unfold has_word;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|].
split;[destruct Floor as(hp & H & Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;split;[exact St|];split;[exact Pad|];split;[exact Order|].
split;[unfold gas_cell in *;rewrite Mb;exact Limit|];split;[exact Min|].
exists d,c;repeat first [assumption|split];intros a Lo Hi;rewrite Mb,Mem;apply Saved;assumption.
Qed.
End QcLi.

Module Qciw.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax Qbm.
Import QFA QaV.
Import QF4 QG Qc4 Qb0 Qbr.
Import QJE.
Import Qbd3 QbQe Qbc Qbq.
Definition db_marker:=Qbd3.transaction_array_mark.
Definition db_off:=outside_names(List.map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example db_unique_check:
forallb(excluded_entry db_marker db_off)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated db_marker db_off p)) QG.entry_call=[] /\
children_safe db_marker db_off db_bindings=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma db_unique {F}(start s t:state 64 F):code start=guest_table ->
reached QG.entry_call start db_bindings s ->reached QG.entry_call start db_bindings t ->s=t.
Proof.
intros C A B;destruct db_unique_check as(Closed & Static & _).
exact(unique_marked_state _ _ Closed QG.entry_call start db_bindings s t C Static eq_refl A B).
Qed.
Lemma db_self {F}(s t:state 64 F):code s=guest_table ->reached db_bindings s db_bindings t ->s=t.
Proof.
intros C Path;destruct db_unique_check as(Closed & _ & Safe).
destruct(reach_first _ _ _ _ Path)as[(_ & E)|(a & x & Child & Tail)];[exact E|].
pose proof(no_marked_child _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ C Child) Off Tail);discriminate.
Qed.
End Qciw.

Module QdO7.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.

Definition row_loop:=While(fst database_rows)(snd database_rows).
Definition counted_database_work n:=statement_steps row_loop+(statement_steps row_loop+QbVb.row_price)*N.min n(window_budget 16).
Theorem counted_database_rows {F}(s t:state 64 F) total r k:
mapped s ->has_word s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->
source_work statement_steps row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-ordered_index w2n st(strlit "i")).
assert(P:k<=statement_steps row_loop+(statement_steps row_loop+QbVb.row_price)*rank s).
{ refine(ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\has_word st(strlit "n")total /\j=rank st) QbVb.row_price
_ _ s r t (conj M(conj Len eq_refl)) E Nt k W).
intros st j v res u (Map & Size & ->) Test NZ Fuel Run Ok;split;[intros h;apply(QbVb.row_work F (dec_clock st) res u h Map Run Ok)|].
destruct(lower_true st (strlit "i")(Var Local(strlit "n")) v Test NZ) as(i & top & Ix & Top & Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top)) in Top;rewrite Size in Top;injection Top as <-.
pose proof(nested_stride_sound (strlit "n")(snd database_rows)0 eq_refl (dec_clock st)total Size) as Same.
pose proof(nested_stride_sound (strlit "i")(snd database_rows)1 eq_refl (dec_clock st)i Ix) as Step.
rewrite Run,(proj1 WORD_ADD_0) in Same;rewrite Run in Step.
unfold rank;rewrite(ordered_index_word _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite frame_slot_offset by(pose proof(w2n_lt total);lia);lia.
- split;[exact(mapped_preserved _ _ _ _ Run Map)|];split;[exact Same|rewrite(ordered_index_word _ _ _ _ Step);reflexivity]. }
pose proof(QbVb.rows_work F s r t k M E Nt W) as Window.
unfold counted_database_work;destruct(N.min_spec (w2n total)(window_budget 16)) as[(_ & ->)|(_ & ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End QdO7.

Module QbVg.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QdO7 QaYJ QaXf Qtv Qacr Qfz Q0T.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(doubling_work+(statement_steps db_tail+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->has_word s(strlit "n")total ->
work_at s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(fine_decl_at (strlit "i") One (panLang.Const(n2w 0)) (Seq row_loop db_result) s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(seq_work_after row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply bind_other;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@normal_quote_sound F database_constructor database_constructor_sound db_result 2 eq_refl u o t0 h (mapped_preserved _ en _ _ Pass M)).
Qed.
Theorem counted_database_price {F}(s:state 64 F)total:mapped s ->has_word s(strlit "n")total ->
work_at s (function_body guestFn_nodedb_build)(db_count_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_count_price;apply(fine_decl_at (strlit "cap") One (panLang.Const(n2w 4)) (Seq db_capacity db_tail) s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as <-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(seq_work_after db_capacity db_tail en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@database_doubling_work F en o u h M).
- intros mid Made;pose proof(mapped_preserved _ en _ _ Made M) as Mm.
assert(Fixed:has_word mid(strlit "n")total) by(unfold has_word;rewrite(QaM.framed_sound (strlit "n") db_capacity eq_refl en mid _ Made Logic.I);apply bind_other;[discriminate|exact N]).
apply(returned_binding_work_at _ _ _ _ db_iter _ _ mid (fun _ _=>True));[exact Mm| |].
+ intros ps b sh ls D;split;[|auto];intros o u h;exact(database_constructor_sound _ _ _ _ 163065 D eq_refl (set_locals ls(dec_clock mid)) o u h Mm).
+ intros u val Mu _;apply counted_database_iter;[exact Mu|apply bind_other;[discriminate|exact Fixed]].
Qed.
Lemma database_count_price_monotone a b:a<=b ->db_count_price a<=db_count_price b.
Proof.
intro Le;unfold db_count_price,db_iter_price,counted_database_work;repeat apply N.add_le_mono_l.
apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,Le.
Qed.
Definition returning_price:=Eval vm_compute in db_count_price 1750000.
Print returning_price.
End QbVg.

Module QdO8.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaNg Qad Qay.
Lemma database_limit {F}(s:state 64 F) tab keys nodes order cap n:
sourceBase<=w2n tab ->2*n+2<=cap ->
node_database_index s tab keys nodes order cap n ->n<=1750000.
Proof.
intros Low Enough Index.
destruct Index as[(-> & _)|(pos & next & ((((A & B & C) & D & E & _) & _) & _) & _)];[lia|].
change(w2n order+(cap+1)*8<=2952790016)in C.
change(2701131776<=w2n tab)in Low;lia.
Qed.
End QdO8.

Module QdO9.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI QbVg.
Import QY QJD Qci QJ Qai5.
Definition witness_database_args off:=[header_load(strlit "si")off;header_load(strlit "si")(off+8)].
Theorem stored_database_call_price {F}(s t:state 64 F)si off n p ls rt r k:
mapped s ->has_word s(strlit "si")si ->gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
QJ.entry_call s (strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->r<>Some panSem.TimeOut ->
source_work statement_steps p(set_locals ls(dec_clock s))=Some k ->k<=db_count_price n.
Proof.
intros M Si Cell Small (vs & Args & Look & Fuel) E Good W;cbn [witness_database_args extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")off)) as[a|] eqn:A;[|discriminate Args].
destruct(eval s(header_load(strlit "si")(off+8))) as[b|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ B) as(count & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(off+8)) Si) B) as Match.
change(gas_cell s si(off+8)=panSem.Word count) in Match;rewrite Cell in Match;injection Match as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations)) in Look;
destruct(_ && _)%bool in Look;[injection Look as P L T;subst p ls rt|discriminate].
lazymatch type of E with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Count:has_word en(strlit "n")(n2w n)) by reflexivity.
pose proof(counted_database_price en (n2w n) M Count r t k E Good W) as Bound.
rewrite w2n_n2w,N.mod_small in Bound by(change(n<18446744073709551616);lia);exact Bound.
Qed.
End QdO9.

Module Qc87.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Import QbvC.
Import Q2a QbW Qay Qho QjE QaP QdT QaW Qg3.
Import QaWe.
Import QdO8 QbVg.

Theorem database_return_price {F}(s t:state 64 F)si off n high st pad out p ls rt ret:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+8<=high ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
work_at (set_locals ls(dec_clock s)) p returning_price.
Proof.
intros M W Si V Small As Ap S P O L Site Run.
destruct W as((tab & fp & sp & (Hp & _) & Base & Limit & A & B & C & Al & _) & (hp & Ptr & End & Cap) & St & Pad & Out).
rewrite Hp in Ptr;injection Ptr as <-;apply aligned_iff in Al.
destruct(returned_stored_database s t si off n tab st pad out si p ls rt ret M Si V Small Hp
(conj Base Cap) Al St Pad Out As Ap S P O ltac:(lia) Site Run)as(_ & _ & c & keys & nodes & order & (Enough & _) & Idx).
pose proof(database_limit t tab keys nodes order c n Base Enough Idx)as N.
intros r u k E Good Work.
exact(N.le_trans _ _ _ (QdO9.stored_database_call_price s u si off n p ls rt r k M Si V Small Site E Good Work)
(QbVg.database_count_price_monotone _ _ N)).
Qed.
End Qc87.

Module Qcuc.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Import QbvC.
Import Q2a QbW Qay Qho QjE QaP QdT QaW Qg3.
Import QaWe.
Import Qby5 QAK Qez Qbc Qax.
Import Qfj QbVg Qc87.
Definition returned_priced {F}(s:state 64 F) off key (P:state 64 F->Prop):Prop:=
exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\
work_at (set_locals ls(dec_clock s)) pc returning_price /\ P(set_var key ret(set_locals(locals s)t)).
Definition pair_priced {F}(s:state 64 F):=returned_priced s 40 (strlit "nodedb")
(fun b=>returned_priced b 56 (strlit "codedb")(fun _=>True)).
End Qcuc.

Module Qc88.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Import QbvC.
Import Q2a QbW Qay Qho QjE QaP QdT QaW Qg3.
Import QaWe.
Import Qby5 QAK Qez Qbc Qax.
Import Qfj QbVg Qc87.
Import Qcuc Qb3.
Definition exec_seen(p:prog 64):=match p with
|Dec k _ _ (Dec j _ _ _)=>bool_decide(k=strlit "pl") && bool_decide(j=strlit "ntx")
|_=>false end.
Lemma exec_closed:List.forallb(excluded_entry exec_seen outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example exec_hit:exec_seen block_body=true.
Proof. reflexivity. Qed.
Lemma execute_database_binding {F}(s u:state 64 F)key off q p:
code s=guest_table ->exec_seen p=true ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->
exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q (set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(pc & b & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ exec_closed _ _ _ _ _ _ C H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ exec_closed _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem execute_pair_prices {F}(s u:state 64 F)si n m high st pad out p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 48=panSem.Word(n2w n) ->n<1073741824 ->gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->
w2n si+72<=high ->high<dimword 64 ->
reached(database_call_site(strlit "nodedb"))s p u ->exec_seen p=true ->
pair_priced s.
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(execute_database_binding s u (strlit "nodedb") 40 _ p (proj1 M) Mark Path) as(pc & ls & rt & ret & t & Site & Run & Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x) in * end.
destruct(database_record_frame s t si 40 n (w2n si) high st pad out (strlit "nodedb") pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Loc by discriminate;exact Si).
assert(Code:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Keep;[exact M0| |];rewrite frame_slot_offset by lia;lia. }
destruct(execute_database_binding b u (strlit "codedb") 56 _ p (proj1 Mb) Mark Rest) as(q & ls2 & rt2 & rv & last & Call & End & Tail).
exists pc,ls,rt,ret,t;split;[exact Site|];split;[exact Run|];split.
- exact(database_return_price s t si 40 n high st pad out pc ls rt ret M W Si N0 N1 As Ap S P O ltac:(lia) Site Run).
- change(returned_priced b 56 (strlit "codedb")(fun _=>True)).
exists q,ls2,rt2,rv,last;split;[exact Call|];split;[exact End|];split;[|exact Logic.I].
exact(database_return_price b last si 56 m high st pad out q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O ltac:(lia) Call End).
Qed.
End Qc88.

Module QcLj.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax Qbm.
Import QFA QaV.
Import QF4 QG Qc4 Qb0 Qbr.
Import QJE.
Import Qbd3 QbQe Qbc Qbq.
Import Qciw QAK.
Definition pre_tx f:=negb(bool_decide(f=strlit "execute_block" \/ f=strlit "process_transaction")).
Definition watch:=QAK.transaction_array_mark.
Lemma cut_ready:
forallb(cut_entry db_marker watch pre_tx)(functions guestAst)=true /\
before_cut db_marker watch pre_tx QG.entry_call=true /\
guest_sites db_marker QG.entry_call=[db_bindings].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QcLj.

Module Qc89.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax Qbm.
Import QFA QaV.
Import QF4 QG Qc4 Qb0 Qbr.
Import QJE.
Import Qbd3 QbQe Qbc Qbq.
Import Qciw QcLj Qfj.
Definition db_program:=function_body guestFn_nodedb_build.
Definition body_mark(p:prog 64):=match p with
|Dec k _ _ (Seq (While _ _) (DecCall t _ f _ _))=>bool_decide(k=strlit "cap") && bool_decide(f=strlit "htab_new")
|_=>false end.
Definition avoid_db f:=db_off f &&negb(bool_decide(f=strlit "nodedb_build")).
Definition until_db f:=negb(bool_decide(f=strlit "nodedb_build")).
Lemma body_check:
forallb(cut_entry db_marker body_mark until_db)(functions guestAst)=true /\
before_cut db_marker body_mark until_db QG.entry_call=true /\
before_cut db_marker body_mark until_db db_program=false /\
forallb(excluded_entry body_mark avoid_db)(functions guestAst)=true /\
children_safe body_mark avoid_db db_program=true /\
excludes_site body_mark avoid_db code_database_tail=true /\body_mark db_program=true.
Proof. repeat split;try(vm_compute;reflexivity). Qed.
Lemma body_self {F}(s t:state 64 F):code s=guest_table ->reached db_program s db_program t ->s=t.
Proof.
intros C Path;destruct body_check as(_ & _ & _ & Closed & Safe & _ & Hit).
destruct(reach_first _ _ _ _ Path)as[(_ & E)|(a & x & Child & Tail)];[exact E|].
pose proof(no_marked_child _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ C Child) Off Tail);congruence.
Qed.
Lemma db_before_body {F}(start u:state 64 F):
code start=guest_table ->reached QG.entry_call start db_program u ->
exists b,reached QG.entry_call start db_bindings b /\reached db_bindings b db_program u.
Proof.
intros C At;destruct body_check as(Check & Init & Bad & _).
destruct(reached_cut _ _ _ Check _ _ _ _ C Init Bad At)as(q & b & Mark & Seek & Next).
pose proof(reached_selected db_marker _ _ _ _ C Seek Mark)as Z;rewrite(proj2(proj2 cut_ready))in Z;destruct Z as[<-|[]].
exists b;auto.
Qed.
End Qc89.

Module QdPa.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6q Qag QaIs Q8D QaIt QaL QgX Qau QaU QaB.
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaYN Qae9 QadE Qly Q9A Qaed Qzg QoH.
Import QaBp Qagw Qafo Qafn QadT Qae5 Qk2 QkZ QmS Qnk.
Import Qa3Y QajD Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc Qaqr Qaq8 Qah QaW QaZ.
Import Qa5h Qa5i QasP QAK QaDG Qara QaoW Qaug QbW QaP.
Local Opaque guestAst evaluate_decls.
Import Qa6K Qaly QalG Qalc.
Import Qa6L QbT Qap Qay.
Import QcjU QaIu QcjV QaYI QaIv Qb2n.
Import Qcv6 QbaY.
Import QcjW.
Import Qbge QcLi Qciw QaWe Qfj QHT Qbvm Qak Qav QaWd Qk2 QajD.
Import Qcuc QbQe.
Import Qbr Qc88 QcJ Qb3 QcLj.
Lemma block_cut:
List.forallb(cut_entry db_marker exec_seen pre_tx)(functions guestAst)=true /\
before_cut db_marker exec_seen pre_tx QG.entry_call=true /\
before_cut db_marker exec_seen pre_tx block_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem executed_pair_prices input ctxt s0 k p u caller array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->
exec_seen p=true ->reached QG.entry_call(set_clock k s0)db_bindings caller ->
reached db_bindings caller p u ->heap_ptr_at caller array ->pair_priced caller.
Proof.
intros D Gas Path Mark Entry Next Arr.
destruct(QcLi.installed_database_layout input ctxt s0 k db_bindings caller array D Gas Entry eq_refl Arr)
as(base & b & Self & Mb & Ab & Sb & Pb & Floor & St & Pad & Order & Limit & Min & d & c & Site & Dec & Hp & Save).
pose proof(db_self b caller (proj1 Mb) Self)as <-;rename Next into Rest.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *;set(pl:=heap_next si(n2w 96)) in *.
set(high:=N.max(w2n si+96)(w2n pl+136)) in *.
assert(A:w2n si+96<=high) by apply N.le_max_l.
assert(B:w2n pl+136<=high) by apply N.le_max_r.
assert(Fit:high<dimword 64) by(destruct Floor as(h & _ & U & L);change(w2n heap_limit) with 2952790016 in L;change(high<18446744073709551616);lia).
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(installed_mpt_scratch (set_clock k s0) d input_call M (declaration_base _ _ _ D) eq_refl Site) as(out & Init & _ & hp & H & Below & _).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
destruct(installed_mpt_scratch (set_clock k s0) b db_bindings M (declaration_base _ _ _ D) eq_refl Entry) as(ptr & Same & Out & _).
rewrite Init in Same;injection Same as <-.
destruct(installed_decoder_bytes input ctxt s0 k d c D Site Dec) as(h & sc & Ptr & en & last & ret & _ & _ & _ & _ & _ & _ & _ & _ & _ & Span & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;fold si in Span.
assert(Counts:forall name off,((name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56)) ->
exists n,gas_cell b si(off+8)=panSem.Word(n2w n) /\n<1073741824).
{ intros name off Choice;destruct(installed_witness_count input ctxt s0 k d c base name off Choice D Site Dec Hp) as(n & H & Nn).
fold si in H;exists n;split;[|exact Nn];unfold gas_cell;rewrite Save;[exact H| |];
destruct Choice as[(_ & ->)|(_ & ->)];rewrite frame_slot_offset by lia;lia. }
destruct(Counts (strlit "st0")40 (or_introl(conj eq_refl eq_refl))) as(n & N0 & N1).
destruct(Counts (strlit "cd")56 (or_intror(conj eq_refl eq_refl))) as(m & M0 & M1).
assert(W:database_workspace b high sponge_state_address sponge_pad_address out) by(exact(conj Ab(conj Floor(conj St(conj Pad Out))))).

exact(execute_pair_prices b u si n m high sponge_state_address sponge_pad_address out p Mb W Sb N0 N1 M0 M1 eq_refl eq_refl
ltac:(change(2701132360<=w2n si);change(w2n sponge_frontier) with 2701132496 in Order;lia)
ltac:(change(2701132496<=w2n si);apply Order) ltac:(lia) ltac:(lia) Fit Rest Mark).
Qed.
End QdPa.

Module QdPb.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QH7 QauA QOe QaF QdD Qai5 QaEd Qhv.
Import QaNZ.
Import Parameters SourceSemantics.
Import QdQ Qg3 QQ QqU QtF QdV Qlj Qkv QSD QaB Qgr Qrv QcE QaM QaZ.
Import QaN QaVk QZ.
Import QaQA QaYJ QaXf Qtv Qacr Qfz Q0T.
Import QbcI Qbsc.
Import QY QJD Qci QJ Qai5.
Import QaWd.
Import alignment.
Import QbvB Qae Qad QaNg.
Import QbvC.
Import Q2a QbW Qay Qho QjE QaP QdT QaW Qg3.
Import QaWe.
Import Qby5 QAK Qez Qbc Qax.
Import Qc89 Qcuc QbVg Qciw QbQe Qfj Qbq Qaf.
Lemma identical_entry {F}(s:state 64 F) args b1 ls1 rt1 b2 ls2 rt2:
QJ.entry_call s(strlit "nodedb_build")args b1 ls1 rt1 ->QJ.entry_call s(strlit "nodedb_build")args b2 ls2 rt2 ->
b1=b2 /\ls1=ls2 /\rt1=rt2.
Proof. intros(v1 & A1 & L1 & _)(v2 & A2 & L2 & _);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma priced_step {F}(s u:state 64 F)off key q P:
code s=guest_table ->returned_priced s off key P ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s db_program u ->
work_at u db_program returning_price \/ exists b,code b=guest_table /\P b /\reached q b db_program u.
Proof.
intros C (pc & ls & rt & ret & t & Call & Run & Cost & Post) At.
assert(B:pc=db_program).
{ destruct Call as(v & A & Look & _);unfold lookup_code in Look;rewrite C,(proj2(proj2 database_declarations)) in Look;
destruct(_ && _)%bool in Look;[injection Look as <- _ _;reflexivity|discriminate]. }
subst pc;destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & x & Edge & Tail)];[discriminate Bad|].
pose proof(child_code _ _ _ _ C Edge)as Cx.
inversion Edge;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct(identical_entry _ _ _ _ _ _ _ _ Call H)as[Eq1 [Eq2 Eq3]];subst end.
- left;rewrite <-(body_self _ _ Cx Tail);exact Cost.
- right;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>rewrite Run in H;injection H as X Y;subst end.
eexists;exact(conj Cx(conj Post Tail)).
Qed.
Theorem priced_pair_body {F}(start b:state 64 F):
code start=guest_table ->reached QG.entry_call start db_bindings b ->pair_priced b ->
reached_budget QG.entry_call start db_program returning_price.
Proof.
intros C At Price u r t k Visit M E Good Work.
destruct(db_before_body start u C Visit)as(v & Sv & R);pose proof(db_unique _ _ _ C At Sv)as <-.
change(reached(database_call_site(strlit "nodedb"))b db_program u)in R;rewrite database_bindings_shape in R.
destruct(priced_step b u 40 (strlit "nodedb") _ _ (path_code _ _ C _ _ At) Price R)as[Paid|(a & Ca & Post & Next)];[exact(Paid _ _ _ E Good Work)|].
destruct(priced_step a u 56 (strlit "codedb") _ _ Ca Post Next)as[Paid|(z & Cz & _ & End)];[exact(Paid _ _ _ E Good Work)|].
destruct body_check as(_ & _ & _ & Closed & _ & Off & Hit).
pose proof(excluded_reach _ _ Closed _ _ _ _ Cz Off End);congruence.
Qed.
End QdPb.

Module QdPc.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6q Qag QaIs Q8D QaIt QaL QgX Qau QaU QaB.
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaYN Qae9 QadE Qly Q9A Qaed Qzg QoH.
Import QaBp Qagw Qafo Qafn QadT Qae5 Qk2 QkZ QmS Qnk.
Import Qa3Y QajD Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc Qaqr Qaq8 Qah QaW QaZ.
Import Qa5h Qa5i QasP QAK QaDG Qara QaoW Qaug QbW QaP.
Local Opaque guestAst evaluate_decls.
Import Qa6K Qaly QalG Qalc.
Import Qa6L QbT Qap Qay.
Import QcjU QaIu QcjV QaYI QaIv Qb2n.
Import Qcv6 QbaY.
Import QcjW.
Import Qbge QcLi Qciw QaWe Qfj QHT Qbvm Qak Qav QaWd Qk2 QajD.
Import Qcuc QbQe.
Import Qbr Qc88 QcJ Qb3 QcLj.
Import Qc89 QdPa QdPb QbVg QaV Qbd3.
Theorem executed_db_price input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)block_body u ->
reached_budget QG.entry_call(set_clock k s0)db_program returning_price.
Proof.
intros D Gas At;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct block_cut as(Check & Init & Bad).
destruct(reached_cut _ _ _ Check _ _ _ _ (proj1 M) Init Bad At)as(q & b & Mark & Seek & Next).
pose proof(reached_selected db_marker _ _ _ _ (proj1 M) Seek Mark)as Z;rewrite(proj2(proj2 cut_ready))in Z;destruct Z as[<-|[]].
destruct(Qbd3.transaction_array_heap start b db_bindings M (declaration_base _ _ _ D) eq_refl Seek)as(hp & H & _).
exact(priced_pair_body _ _ (proj1 M) Seek (executed_pair_prices input ctxt s0 k block_body u b hp D Gas At exec_hit Seek Next H)).
Qed.
End QdPc.

Module QcLk.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH Qain QasI QbjX QaUj.
Import QbaL.
Import Qbaz QaFf Qgw Qxh QauA QH7 Q65 QaXf Qai5 Qahu QIx QJ QvT.
Import Qbmo Qatk QLI QbcC QbaS QbQ Qba Qa6E QaM Qbl Qbr0 Qbef Qbeg Qa7L Q0T Qtv QaIv QaYI Qat Qfn Qfz QaNZ QaVk QaYJ QdD QrC.
Import Qaza QbB3 QaM1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QbaA.
Import Qx3 Qq6 Qrg Qvt QEz QBM QbFN.
Import QbB9.


Import QbVg.

Definition fast_static f:=if bool_decide(f=strlit "validate_headers") then Some QbVa.headers_price else if bool_decide(f=strlit "header_hash") then normal_lookup header_table f else if bool_decide(f=strlit "nodedb_build") then Some returning_price else blob_static f.
Definition fast_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") then Some vh else
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else fast_static f.
Definition fast_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init"))
then Some(0,[f]) else option_map static_cost (fast_static f).
Definition fast_pending vh si ph eb (f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes") then vh else pending_price si ph eb f.
 
Definition fast_attempt_rest:N:=1510889110705567744965936-1275040161062873765617921+QbVa.headers_price-2*QbB3.database_price+2*returning_price.
Example fast_attempt_structure:fine_open_quote fast_phase_open (function_body guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit ["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:quoted_by (fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:V,(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,fast_pending,pending_price;cbn [fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:normal_quote (fast_phase_prices vh si ph eb) (function_body guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (fast_phase_agree vh si ph eb) _ _ fast_attempt_structure) as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start:
@reached_budget F root start (function_body guestFn_nodedb_build) returning_price ->
@reached_env F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros [= <-].
apply everywhere_reached;assert(L:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(QbVa.headers_work F)as H;rewrite QbVa.headers_checked in H;exact H. }

destruct(bool_decide(f=strlit "header_hash")).
- intro H;apply everywhere_reached;exact(header_table_sound F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build")) eqn:G.
{ apply bool_decide_spec in G;subst f;intros [= <-];rewrite(proj2(proj2 database_declarations)) in D;injection D as _ <- _;exact Db. }
intro H;apply everywhere_reached;exact(blob_static_sound F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root (start:state 64 F) vh si ph eb:
reached_budget root start (function_body guestFn_nodedb_build) returning_price ->
reached_budget root start versioned_program vh ->
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Db Vh Si Ph Eb;refine(reached_quote_sound root start _ (fast_phase_prices vh si ph eb) _ _ _ (default_loops _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros [= <-];rewrite V in D;injection D as _ <- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End QcLk.

Module Qcud.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QbPE QMP QkZ QaYC Qwf QIx Q65 Qb3 QFU QHE.
Import Qx3 Qq6 Qrg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qvt.
Import Classical_Prop.
Import QcKE QdPc QcLk Qb8K.
Definition combined (p:prices) block:=N.max (p Attempt+p Init+p Header+0)
(QcLk.fast_attempt_rest+Qb8K.hashes_price+p Init+p Header+block).
Definition joint_work (p:prices) block:=N.max (p Oversized) (entry_total p (combined p block)).
Theorem joint_cover p n:phases_ok p ->joined_block p n ->covered_work (joint_work p n).
Proof.
intros H BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808 (guest_input_length input)) as[Big|Fits].
{ apply(work_budget_mono input out (p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(work_budget_mono input out (entry_total p (combined p n)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped (set_clock k s0)) by (split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Try:reached_budget QG.entry_call (set_clock k s0) (function_body guestFn_run_attempt) (combined p n)).
{ destruct(request_admitted input) eqn:Allowed.
2:{ intros u r v w Path;pose proof(installed_attempt_admitted input ctxt s0 k u D Path);congruence. }
unfold request_admitted in Allowed;apply andb_true_iff in Allowed as(Hdr & S);apply andb_true_iff in Hdr as(A & P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000) by(change(le64 input(payload_start input+412)<=200000000) in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k) by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
destruct(classic(exists u,reached QG.entry_call (set_clock k s0) block_body u)) as[(en & Seen)|Off].
2:{ assert(R:reached_budget QG.entry_call (set_clock k s0) (function_body guestFn_run_attempt) (p Attempt+p Init+p Header+0)).
{ apply(Use _ (H Attempt));[exact(Use _ (H Init))|exact(Use _ (H Header))|].
intros a x z l Reach;exfalso;apply Off;eauto. }
intros a x z l Reach M Ev Ok W;exact(N.le_trans _ _ _ (R a x z l Reach M Ev Ok W) (N.le_max_l _ _)). }
intros a x z l Reach M Ev Ok W;unfold combined;refine(N.le_trans _ _ _ _ (N.le_max_r _ _)).
refine(QcLk.fast_reached_attempt _ _ _ _ _ _ (executed_db_price input ctxt s0 k en D Gas Seen)
(Use _ Qb8K.hashes_covered) (Use _ (H Init)) (Use _ (H Header)) _ a x z l Reach M Ev Ok W).
apply(Use _ BlockReady).
- exact(block_costs_ok (set_clock k s0) p (Use _ (H PayloadTrie)) (Use _ (H SystemCall)) (Use _ (H Withdrawals)) (Use _ (H Requests))
(Use _ (H AccessList)) (Use _ (H AccessCheck)) (Use _ (H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (wrapper_chain_work _ _ _ Try)) as Whole.
exact(entry_from_main (set_clock k s0) _ Map Whole res t j Run ltac:(intros ->;exact Outcome) Work).
Qed.
End Qcud.

Module QdPd.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qbpe QLy Qpc Qvt Qx3 Qboa QbNw QbKl QbB9 QbUE QbUI QbFN QbUK QbfP QbPd QbFT QbPf QakG Qaqq QRA Qbf QJ Qq6 Qrg Qt4 QC1.
Open Scope N_scope.

Import QMP Qb0S Qb0U Qb0V Qbo4 QaLL Qb0W QbfQ Qa8T.
Import Qb0X QakH QdKO QcJi QbfL QbdV Qa4W QbO8.
Import Qb8h Qanv.
Import QchC QanL.

Import Qc6T Qc7g.
Import QdLz Qc7m Qc7n Qbo9 Qb04 QcJC.
Definition sys_phases:=replaced (replaced cache_phases
SystemCall small_system) Requests Qbo9.requests_price.
Lemma sys_phases_ok:phases_ok sys_phases.
Proof.
refine(replace_phase _ _ _ _ (Qbo9.requests_phase (destroy_everywhere all_launches outside_done) sharp_blob_price system_merge_small_ok precise_builder_ok)).
exact(replace_phase _ _ _ cache_phases_ok (small_system_phase (destroy_everywhere all_launches outside_done) sharp_blob_price system_merge_small_ok precise_builder_ok)).
Qed.
Import Qc75 Qb8I.
Definition ledger_phases:=replaced sys_phases Withdrawals Qb8I.withdrawal_cost.
Lemma ledger_phases_ok:phases_ok ledger_phases.
Proof. refine(replace_phase _ _ _ _ (Qc75.withdrawal_phase covered_facts covered_histories)). exact sys_phases_ok. Qed.
Import QcKf QcKi.
Definition union_phases:=replaced (replaced ledger_phases StateRoot QcKf.state_low_cost) AccessList QcKi.few_list_literal.
Lemma union_phases_ok:phases_ok union_phases.
Proof. exact(replace_phase _ _ _ (replace_phase _ _ _ ledger_phases_ok QcKf.state_root_low) QcKi.access_list_few). Qed.
Import Qb8J.
Import Qc8f.
Definition hash_phases:=replaced union_phases Merkle thin_merkle.
Lemma hash_phases_ok:phases_ok hash_phases.
Proof. exact(replace_phase _ _ _ union_phases_ok Qc8f.thin_merkle_phase). Qed.
Import Qb8K Qc8A QdNH.
Definition cheaper_phases:=replaced hash_phases Attempt (fast_attempt_rest+Qb8K.hashes_price).
Lemma cheaper_ok:phases_ok cheaper_phases.
Proof. exact(replace_phase _ _ _ hash_phases_ok (fast_attempt_phase _ Qb8K.hashes_covered)). Qed.
Import QbyB.
Definition bloom_phases:=replaced cheaper_phases Block QbyB.log_block_price.
Lemma bloom_ok:phases_ok bloom_phases.
Proof. exact(replace_phase _ _ _ cheaper_ok QbyB.log_block_closed). Qed.
Import Qc8E Qct4 QdNW Qbj0.
Import Qcil QcKD.
Definition indexed_phases:=replaced (replaced bloom_phases Header QcKD.payload_price) PayloadTrie Qcil.trie_price.
Lemma indexed_ok:phases_ok indexed_phases.
Proof. exact(replace_phase _ _ _ (replace_phase _ _ _ bloom_ok QcKD.wd_header_phase) Qcil.sharp_trie_phase). Qed.
Import Qct2 Qb1s.
Import Qb1x Qc8N QcKE Qb8U QcLd Qciu Qvr QKe QaBL Qav5 QcLc Qc83 Qb0 QVF.

Definition request_fee:=200+Qb0Y.receipt_extra+Qbo9.tail_small.
Lemma shared_system:covered_paid both_rate system_program Qbo9.system_flat.
Proof.
refine(covered_map _ _ _ (Qbo9.system_paid (destroy_everywhere all_launches outside_done) sharp_blob_price system_merge_small_ok precise_builder_ok)).
intros input ctxt s0 k Paid s At M H.
exact(rate_at Qav5.lean_rate both_rate s system_program Qbo9.system_flat ltac:(vm_compute;discriminate) ltac:(vm_compute;reflexivity) M H (Paid s At M H)).
Qed.
Lemma shared_requests:covered_paid both_rate request_program request_fee.
Proof.
refine(covered_map _ _ _ (covered_both _ _ QaJN.covered_table (covered_both _ _ shared_system covered_scan))).
intros input ctxt s0 k (Env & Sys & Scan).
exact(QcJi.requests_paid both_rate _ _ Env Qbo9.checked_small Qbo9.tail_small Scan
(QcJi.checked_paid both_rate _ _ Env Qbo9.system_flat Qbo9.checked_small Sys (QaYu.some_value _ _ (proj1 Qbo9.small_computed))) (QaYu.some_value _ _ (proj2 Qbo9.small_computed))).
Qed.

Definition pooled:=QbVf.pool (Qb8U.last indexed_phases) (block_cost indexed_phases) Qbo9.system_flat (4+floor_loop_price both_iteration_flat) request_fee 15%nat beacon_call_site.
Definition allowance:=Eval vm_compute in match pooled with Some n=>n|None=>0 end.
Print allowance.
Lemma allowance_eq:QbVf.pool (Qb8U.last indexed_phases) (block_cost indexed_phases) Qbo9.system_flat (4+floor_loop_price both_iteration_flat) request_fee 15%nat beacon_call_site=Some allowance.
Proof. vm_cast_no_check(eq_refl(Some allowance)). Qed.
Definition no_sys:=QbVf.pool (Qb8U.last indexed_phases) (block_cost indexed_phases) 0 (4+floor_loop_price both_iteration_flat) request_fee 15%nat beacon_call_site.
Definition base_cost:=Eval vm_compute in match no_sys with Some n=>n|None=>0 end.
Lemma no_sys_eq:QbVf.pool (Qb8U.last indexed_phases) (block_cost indexed_phases) 0 (4+floor_loop_price both_iteration_flat) request_fee 15%nat beacon_call_site=Some base_cost.
Proof. vm_cast_no_check(eq_refl(Some base_cost)). Qed.
Definition spent:=allowance+both_rate*234880305.
Definition pooled_block:=Eval vm_compute in match pre_quote spent with Some n=>n|None=>0 end.
Print pooled_block.
Lemma full_eq:region_quote (from_beacon (allowance+both_rate*234880305)) silent QbyB.block_known Qb3.block_body=Some pooled_block.
Proof. vm_cast_no_check(eq_refl(Some pooled_block)). Qed.
Lemma offset_ok:base_cost+both_rate*251658241<=allowance+both_rate*234880305.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Theorem pooled_ok:joined_block indexed_phases pooled_block.
Proof.
refine(Qb8U.pool_block indexed_phases both_rate Qbo9.system_flat both_iteration_flat request_fee allowance base_cost pooled_block
QdO3.final_calculation ltac:(vm_compute;discriminate) shared_system (Qc83.warm_tx_paid (destroy_everywhere all_launches outside_done) sharp_blob_price) shared_requests allowance_eq no_sys_eq offset_ok full_eq).
Qed.

Definition union_quote:=Qb1s.word_quote(6*N.succ(Qct4.budget_ticks(Qcud.joint_work indexed_phases pooled_block))).

Definition lowered_bound:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(with_budget baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;apply Qb1s.metered_word_certificate,Qct2.clock_word_inputs,Qc8E.charged_inputs.
- intros input gas out events src ok.
apply Qct4.work_clock;intros c st k r t n D I E O W.
exact (Qcud.joint_cover _ _ indexed_ok pooled_ok input gas out events src ok c st k r t n D I E O W).
- intros input gas out events src ok.
pose proof(Qct4.shadow_paid input out events _ src (Qcud.joint_cover _ _ indexed_ok pooled_ok input gas out events src ok))as Run.
destruct(local_crep_run input installed_pan_memory out events _ installed_pan_agreement Run)as(r&u&E&O&_).
exists r,u;split;[exact E|split;intros ->;exact O].
Qed.
Print lowered_bound.
Eval vm_compute in Qcud.joint_work indexed_phases pooled_block.
Print both_iteration_flat.
Print both_rate.
End QdPd.

Module IRPhaseSpit.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qpc QdPd.
Open Scope N_scope.
Definition phase_literal : N := 17190260438972875439775997.
Theorem phase_literal_certificate:Certificate(with_budget baselineSubmission phase_literal)(finite phase_literal).
Proof. exact lowered_literal_certificate. Qed.
End IRPhaseSpit.
