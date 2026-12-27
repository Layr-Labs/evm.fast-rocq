From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0035 ProofBatch0039 ProofBatch0033 ProofBatch0072 ProofBatch0059 ProofBatch0026 ProofBatch0037 ProofBatch0005 ProofBatch0004 ProofBatch0023 ProofBatch0006 ProofBatch0042 ProofBatch0044 ProofBatch0022 ProofBatch0034 ProofBatch0024 ProofBatch0038 ProofBatch0001 ProofBatch0015 ProofBatch0060 ProofBatch0058 ProofBatch0013 ProofBatch0046 ProofBatch0043 ProofBatch0047 ProofBatch0086 ProofBatch0045 ProofBatch0052 ProofBatch0075 ProofBatch0030 ProofBatch0061 ProofBatch0053 ProofBatch0027 ProofBatch0036 ProofBatch0051 ProofBatch0074 ProofBatch0054 ProofBatch0012 ProofBatch0076 ProofBatch0009 ProofBatch0025 ProofBatch0003 ProofBatch0011 ProofBatch0031 ProofBatch0016 ProofBatch0019 ProofBatch0029 ProofBatch0008 ProofBatch0007 ProofBatch0063 ProofBatch0064 ProofBatch0077 ProofBatch0084 ProofBatch0057 ProofBatch0067 ProofBatch0055 ProofBatch0056 ProofBatch0079 ProofBatch0071 ProofBatch0073 ProofBatch0028 ProofBatch0081 ProofBatch0050 ProofBatch0010 ProofBatch0017 ProofBatch0032 ProofBatch0062 ProofBatch0066 ProofBatch0082 ProofBatch0049 ProofBatch0065 ProofBatch0070 ProofBatch0069 ProofBatch0085 ProofBatch0078 ProofBatch0068 ProofBatch0041 ProofBatch0040 ProofBatch0080 ProofBatch0020.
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
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.

Module Qb2e.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qiu Qkt Qwg Qp5 QyQ Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcT QhN QcJ QbF Qor QaN QgV Qan QbR Qak Qav Qaa Qag Qbh QaP.
Import Qpv QyB Qai ProtectedGlobal.
Import Qxt Qbv Qcb QcP Qah Qbr QZP Qao Qga Qjr Qce Qcl QcK Qdx.
Import QbrZ QpH Qq5 QqL Qdg Qch Qaqx.
Import Qwr QgG Qpf Qajy QaV QbX Qa8 Qaf Qtu Qs1 QbjI QbJ Qarh.
Import QAd Qwd QsM QeE QdD QaG QadW Qaoi Qvb.
Import QrF Qwf QwV QaqM QapG QfE Qp2 Qax QbS QpG Qse Qwb Qdy QZ.
Import QbyH QbLl Qp9 Qcr Qe9 Qg4 Qa5 QeT Qad QaEq Qbu QcI.
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition admission_read_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t rv,
reached admission_body en setter u ->admission_field field ->field_table_entry u field holder tab key ->
evaluate(setter,u)=(Some(panSem.Return rv),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End Qb2e.

Module QbCp.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qiu Qkt Qwg Qp5 QyQ Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcT QhN QcJ QbF Qor QaN QgV Qan QbR Qak Qav Qaa Qag Qbh QaP.
Import Qpv QyB Qai ProtectedGlobal.
Import Qxt Qbv Qcb QcP Qah Qbr QZP Qao Qga Qjr Qce Qcl QcK Qdx.
Import QbrZ QpH Qq5 QqL Qdg Qch Qaqx.
Import Qwr QgG Qpf Qajy QaV QbX Qa8 Qaf Qtu Qs1 QbjI QbJ Qarh.
Import QAd Qwd QsM QeE QdD QaG QadW Qaoi Qvb.
Import QrF Qwf QwV QaqM QapG QfE Qp2 Qax QbS QpG Qse Qwb Qdy QZ.
Import QbyH QbLl Qp9 Qe9 Qg4 Qa5 QeT Qad Qbu QcI.
Import QbP7 Qnd Qcr QaEq.
Import Qb2e Qo3.
Local Abbreviation lookup := (function_body guestFn_get_account).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition after_price_account:=match post_price_account with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition lookup_table_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t v,reached lookup en setter u ->
admission_field field ->field_table_entry u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),t) ->
memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End QbCp.

Module Qcxg.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qiu Qkt Qwg Qp5 QyQ Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcT QhN QcJ QbF Qor QaN QgV Qan QbR Qak Qav Qaf Qaa Qag Qbh QaP.
Import Qpv QyB Qdy Qai Qad ProtectedGlobal.
Import Qxt Qbv Qcb QcP Qah Qbr QZP Qao Qga Qjr Qce Qcl QcK Qdx.
Import Qbu QcI.
Import QTT QZG Q4B QTS QZ QbGs QaB QbhF QlU Qqd QbP Qba.
Import Qb7 Q1w.
Import QbS QpG Qb1N QbrM QbyH QbCp Qcy QbU Qab.
Lemma normally_returned_binding {F} k sh f args tail (s t:state 64 F):
evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let ready:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args tail)s tail ready /\evaluate(tail,ready)=(None,last) /\t=leave_local s last k.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L;[|discriminate];destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Ent:QJ.entry_call s f args b ls rt)by(exists vs;auto).
do 6 eexists;split;[exact Ent|split;[exact R|split;[eapply continuation_run;eassumption|split;[exact E|reflexivity]]]].
Qed.
End Qcxg.

Module QbP8.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qiu Qkt Qwg Qp5 QyQ Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcT QhN QcJ QbF Qor QaN QgV Qan QbR Qak Qav Qaf Qaa Qag Qbh QaP.
Import Qpv QyB Qdy Qai Qad ProtectedGlobal.
Import Qxt Qbv Qcb QcP Qah Qbr QZP Qao Qga Qjr Qce Qcl QcK Qdx.
Import Qbu QcI.
Import QTT QZG Q4B QTS QZ QbGs QaB QbhF QlU Qqd QbP Qba.
Import Qb7 Q1w.
Import QbS QpG Qb1N QbyH QbCp Qcy QbU Qab.
Import Qcxg QbrM QbrL Qbl8 QbrK Qvw Qdz Q2U QaM QbJ.
Lemma normal_choice_child {F} g x y(s t:state 64 F):
evaluate(If g x y,s)=(None,t) ->
(child_run(If g x y)s x s /\evaluate(x,s)=(None,t)) \/ (child_run(If g x y)s y s /\evaluate(y,s)=(None,t)).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g)as[[[w]| | ]|]eqn:E;try discriminate.
pose proof(branch_run g x y s w E)as Edge;destruct(negb _)in Edge|-*;auto.
Qed.
End QbP8.

Module Qbr0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qaj Qgu Qci QY QlR QaC QaM Qn0 Qrs QuT Qaa QN QkN Qau QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import QYr QZ Qp4 Qa6 QaI Qat Qsv.
Import QXk QaB QaZ QbQ Qfn Qba QaL Qd0 QcR Qao Qcp.
Import panProps.
Import Ast.
Import QanA QZ0 Qqx QQ Qda Qcs QaT.
Import QbLk.
Import QbCo QL0 Q6o Qbu Qb7 QbP8 Qcy QaA Qa5 Qbs.
Definition read_recipient_arm (fixed:bool):prog 64:=if fixed then width_call(strlit "tx_fixed_bytes")[loc "arr";loc "k";panLang.Const(n2w 20)]
else width_call(strlit "tx_to_item")[loc "arr";loc "k"].
Definition write_recipient:=panLang.Store(increment(strlit "tx")(n2w 152))(loc "w"):prog 64.
Definition recipient_mark (p:prog 64):=match p with Seq(If _ (panLang.Call _ f _) (panLang.Call _ g _)) _=>bool_decide(f=strlit "tx_fixed_bytes") &&bool_decide(g=strlit "tx_to_item")|_=>false end.
Definition recipient_guard:=match prefix_target recipient_mark [] rlp_decoder with Some(Seq(If g _ _) _)=>g|_=>panLang.Const(n2w 0)end.
Definition decode_recipient_choice:=If recipient_guard (read_recipient_arm true)(read_recipient_arm false).
Definition recipient_suffix:=match prefix_target recipient_mark [] rlp_decoder with Some(Seq _ (Seq _ q))=>q|_=>panLang.Skip end.


Local Opaque evaluate guest_table guestAst recipient_suffix.
Lemma to_item_lookup:FLOOKUP guest_table(strlit "tx_to_item")=Some([(strlit "arr",One);(strlit "i",One)],(function_body guestFn_tx_to_item,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma decoded_recipient_call {F}(s t:state 64 F) (fixed:bool) tx arr j count lo hi (tab:word 64):
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "arr")arr ->has_word s(strlit "k")(n2w j) ->
bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(read_recipient_arm fixed,s)=(None,t) ->
has_word t(strlit "tx")tx /\exists key,has_word t(strlit "w")key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M Tx A K Rows J End;destruct fixed;intro Run;
destruct(width_call_result _ _ _ _ Run)as(vs & pc & ls & sh & val & z & Args & L & Body & ->);
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as <-.
all: split;[apply bind_other;[discriminate|exact Tx]|].
- unfold lookup_code in L;rewrite(proj1 M),fixed_bytes_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(decoded_recipient_range en z arr count lo hi j tab val _ M ltac:(reflexivity) ltac:(reflexivity) Rows J End (or_intror(conj eq_refl eq_refl)) Body)as(key & -> & Range).
exists key;exact(conj(bind_same _ _ _)Range).
- unfold lookup_code in L.
rewrite(proj1 M),to_item_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(decoded_recipient_range en z arr count lo hi j tab val _ M ltac:(reflexivity) ltac:(reflexivity) Rows J End (or_introl eq_refl) Body)as(key & -> & Range).
exists key;exact(conj(bind_same _ _ _)Range).
Qed.
End Qbr0.

Module Qckg.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.

Import Q6o Q5t Q7b.
Import QYG QacI.
Import QaG QV6.
Import Qb8w Qk0.
Import QcMm QbKp QaM.
Import Qb1g.
Lemma access_header_cell {F} (s t:state 64 F) tx hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(access_binding,s)=(None,t) ->
forall a,w2n a+8<=w2n tx+208 ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(decoded_access_frame (set_locals ls(dec_clock s)) mid _ hp fp sp M P O Call) as (Frame & p & n & ws & -> & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result _ _ _ _ _ Tb Pair Body) as (_ & _ & _ & Clean).
change(memory last a=memory s a);rewrite(Clean a);try (intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame (word_points_to a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Theorem optional_access_header_cell {F}(s t:state 64 F) tx hp fp sp a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(optional_access,s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as <-;exists hp;auto 8 using N.le_refl. }
destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L.
assert(Pre:QpE.framed (set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:has_word bound(strlit "tx")tx)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M)as Mb.
destruct(access_binding_table bound last _ _ _ _ Mb Pm O Tb Fit Body)
as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Grow & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(access_header_cell bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_ & H & H' & _);lia.
Qed.
Lemma blob_or_auth_header_cell {F}(s t:state 64 F) auth tx a hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->
evaluate((if auth:bool then tagged_arm else blob_arm),s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,208<=i<400 ->a<>(tx+n2w i)%w)by(intros i R Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia).
destruct auth.
- destruct(word_tag_or_skip s t (strlit "t")(n2w 4)list_arm Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(authorizations_preserve_cell s t a tx M Tx Tag (Away 272 ltac:(lia))(Away 280 ltac:(lia)) Run hp fp sp P O ltac:(lia)).
- destruct(word_tag_or_skip s t (strlit "t")(n2w 3)(match blob_arm with If _ body _=>body|_=>Skip end) Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(blob_arm_preserves s t a tx M Tx Tag ltac:(intros;apply Away;lia) Run hp fp sp P O ltac:(lia)).
Qed.
Theorem decoder_suffix_header_cell {F}(s t:state 64 F) tx hp fp sp a rv:
mapped s ->has_word s(strlit "tx")tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->
evaluate(Seq optional_access after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(returning_sequence optional_access after_access s t rv eq_refl Run)as(u & Acc & Rest).
destruct(optional_access_header_cell s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1 & P1 & O1 & G1 & E1).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite(QaM.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(mapped_preserved _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(returning_sequence blob_arm (Seq tagged_arm signature_fields) u t rv eq_refl Rest)as(v & Blob & R2).
destruct(blob_or_auth_header_cell u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia) Low Blob)as(h2 & P2 & O2 & G2 & E2).
assert(Tv:has_word v(strlit "tx")tx)by(unfold has_word;rewrite(QaM.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(mapped_preserved _ u v _ Blob Mu)as Mv.
destruct(returning_sequence tagged_arm signature_fields v t rv eq_refl R2)as(z & Auth & Sign).
destruct(blob_or_auth_header_cell v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia) Low Auth)as(h3 & P3 & O3 & G3 & E3).
assert(Tz:has_word z(strlit "tx")tx)by(unfold has_word;rewrite(QaM.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(signature_record_outside z t tx rv a ltac:(intros d R Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv)) Tz Sign)as(_ & E4).
now rewrite E4,E3,E2,E1.
Qed.
End Qckg.

Module QbP9.
Import QbG.
Import Qab.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qc8.
Import QaER QiU Qb7 QJj Qawd QcD Qer QaM.
Import alignment.
Import QbKq Qbr0 Qckg Qb1g Qem Qa0 Qbq QlU.
Import Qakm Qg9 Qk9 Q7b.
Section Region.
Variable floor:N.
Hypothesis bound:floor<=400.
Definition region_cells_frame {F}(se:senv)(p:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->
sok se s ->w2n tx+400<=w2n hp ->evaluate(p,s)=(None,t) ->arena_pointers t hp fp sp /\
forall a,w2n tx+floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Local Lemma prefix_read se {F} p:read_only no_reads p=true ->@region_cells_frame F se p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store se {F} off e n:vsize se e=Some n ->off+8*n<=floor ->@region_cells_frame F se (Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Size Room s t tx hp fp sp M P O T So Lim E;split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros a After Before;change(evaluate(Store(increment tx_key(n2w off))e,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ T)in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];cbn [ValWord]in E.
destruct(mem_stores (tx+n2w off)%w (flatten v)(memaddrs s)(memory s))as[m|]eqn:Write;[injection E as <-|discriminate].
eapply misses_words_sound;[apply outside_words_miss|exact Write].
intros d D Eq;apply(f_equal w2n)in Eq;rewrite(vsize_sound se s e v n So V Size)in D;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_pair_field se {F} off key i:sget se key=Some(Comb[One;One]) ->
(i=0 \/i=1) ->off+8<=floor ->
@region_cells_frame F se(Store(increment tx_key(n2w off))(RField i(Var Local key))).
Proof.
intros Name I Off s t tx hp fp sp M P O T S Room E.
destruct(S _ _ Name)as(val & V & Sh);destruct(Qbn.shaped_pair val Sh)as(x & y & ->).
assert(Read:exists w,eval s(RField i(Var Local key))=Some(ValWord w)).
{ destruct I as[->| ->];cbn[eval];rewrite V;[exists x|exists y];reflexivity. }
destruct Read as(w & W);destruct(stored_word s t _ _ _ _ (increment_eval _ _ _ _ T) W E)as(_ & _ & Keep).
split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros cell Lo Hi;apply Keep;intro Eq;subst cell;rewrite frame_slot_offset in Lo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_seq se {F} p q:QaM.framed tx_key p=true ->
@region_cells_frame F se p ->@region_cells_frame F se q ->@region_cells_frame F se (Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(framed_sound _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Pu O Tu (sok_SP se s u A (run_keeps_shapes(p,s)None u Part(or_introl eq_refl))) Room End) as (Pt & Ct).
split;[exact Pt|intros a Low High;rewrite(Ct a Low High);apply Cu;assumption].
Qed.
Local Lemma prefix_decl se {F} key sh e p:key<>tx_key ->@region_cells_frame F ((key,sh)::se) p ->@region_cells_frame F se(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;pose proof E as Raw;destruct(normal_decl _ _ _ _ _ _ E)as(v & u & V & Run & ->).
assert(Sh:shape_of v=sh)by(rewrite evaluate_eqn in Raw;cbn [evaluate_body]in Raw;rewrite V in Raw;destruct(bool_decide _)eqn:B in Raw;[apply bool_decide_spec in B;congruence|discriminate]).
apply(IH (set_var key v s) u tx hp fp sp M P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact(sok_cons _ _ _ _ _ A Sh)|exact Room|exact Run].
Qed.
Local Lemma prefix_if se {F} e p q:@region_cells_frame F se p ->@region_cells_frame F se q ->@region_cells_frame F se(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call se {F} key f args:@frame_call F f ->
@region_cells_frame F se(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:QpE.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low High;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Local Lemma prefix_bind se {F} key shape f args q:key<>tx_key ->@frame_call F f ->
@region_cells_frame F ((key,shape)::se) q ->@region_cells_frame F se(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T S Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Sh & Body & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QpE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm & _ & Q & (_ & _ & Below) & _).
set(z:=set_var key val(set_locals(locals s)mid))in *.
assert(Tz:has_word z tx_key tx)by(unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
assert(Sz:sok ((key,shape)::se) z)by(unfold z;apply sok_cons;[exact S|exact Sh]).
destruct(IH z last tx hp fp sp Mm Q O Tz Sz Room Body)as(Pt & Keep).
split;[exact Pt|intros a Lo Hi;change(memory last a=memory s a);rewrite(Keep a Lo Hi);apply Below;destruct O as(_ & H & H' & _);lia].
Qed.
End Region.
Definition slice_cells_frame {F}:=@region_cells_frame 400 F.

Theorem checked_descriptor_cells {F}:@slice_cells_frame F [] (before_mark recipient_mark after_slices).
Proof.
unfold slice_cells_frame;cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name recipient_mark rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;discriminate]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;first[match goal with |-(_<=_)%N=>lia end|exact(@scalar_word_frame F)|exact(@scalar_value_frame F)]].
Qed.
Theorem checked_access_header_cells {F}:@region_cells_frame 208 F [] (before_mark mark_access after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name mark_access rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|
apply prefix_pair_field;[lia|reflexivity|solve[left;reflexivity|right;reflexivity]|lia]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;[lia|first[exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]]|
apply prefix_bind;[lia|discriminate|exact(@bytes_item_frame F)|]].
Qed.

Definition after_source_extent:=match after_tx_alloc with Seq _ (Seq _ (Seq _ q))=>q|_=>Skip end.
Theorem checked_envelope_header_cells {F}:@region_cells_frame 208 F [] (before_mark(binding_name "lst")after_source_extent).
Proof.
cbv [after_source_extent after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;first[match goal with |-(_<=_)%N=>lia end|exact(@full_framed F)]].
Qed.

Import Qqx.
Theorem read_prefix_descriptors {F}(s t:state 64 F) tx arr n hp fp sp lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->
w2n tx+400<=w2n arr ->w2n arr+n*16<=w2n hp ->bounded_descriptors s arr n lo hi ->
caller_path recipient_mark (Seq decode_recipient_choice(Seq write_recipient recipient_suffix)) t after_slices s ->
bounded_descriptors t arr n lo hi.
Proof.
intros M P O Tx Base End Rows Path;destruct(before_mark_state _ _ _ _ _ Path)as(z & Run & Same).
destruct(checked_descriptor_cells s z tx hp fp sp M P O Tx ltac:(intros x sh Bad;discriminate) ltac:(lia) Run)as(_ & Keep).
assert(Word:forall j k,j<n ->k=0 \/ k=8 ->memory t(arr+n2w(j*16+k))%w=memory s(arr+n2w(j*16+k))%w).
{ intros j k J K;rewrite <-(f_equal(fun d=>fst d(arr+n2w(j*16+k))%w)Same:memory z(arr+n2w(j*16+k))%w=memory t(arr+n2w(j*16+k))%w).
apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
intros j J;destruct(Rows j J)as(p & l & (Pointer & Size) & Bounds);exists p,l;split;[|exact Bounds].
unfold descriptor;rewrite(proj2(descriptor_offset arr j 8)),(proj1(descriptor_offset arr j 8)).
rewrite(Word j 8 J(or_intror eq_refl));replace(j*16)with(j*16+0)by lia;rewrite(Word j 0 J(or_introl eq_refl)),N.add_0_r.
rewrite <-(proj1(descriptor_offset arr j 8)),<-(proj2(descriptor_offset arr j 8));auto.
Qed.
End QbP9.

Module Qbvr.
Import Qab.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qc8.
Import QaER QiU Qb7 QJj Qawd QcD Qer QaM.
Import alignment.
Import QbKq Qbr0 Qckg Qb1g Qem Qa0 Qbq QlU.
Definition record_prefix_frame (lo:N) {F} (pr:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
evaluate(pr,s)=(None,t) ->arena_pointers t hp fp sp /\
forall a,w2n a+8<=w2n tx+lo ->memory t a=memory s a.
Local Lemma prefix_read (lo:N) {F} p:read_only no_reads p=true ->@record_prefix_frame lo F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store (lo:N) {F} off e:lo<=off<400 ->
@record_prefix_frame lo F (Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros a Low;eapply(store_above s t _ _ (tx+n2w off)%w (w2n tx+lo) M (increment_eval _ _ _ _ T));[rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Local Lemma prefix_seq (lo:N) {F} p q:QaM.framed tx_key p=true ->
@record_prefix_frame lo F p ->@record_prefix_frame lo F q ->@record_prefix_frame lo F (Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(framed_sound _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Pu O Tu A Room End) as (Pt & Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Local Lemma prefix_decl (lo:N) {F} key sh e p:key<>tx_key ->@record_prefix_frame lo F p ->@record_prefix_frame lo F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
apply(IH (set_var key v s) u tx hp fp sp M P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact A|exact Room|exact Run].
Qed.
Local Lemma prefix_if (lo:N) {F} e p q:@record_prefix_frame lo F p ->@record_prefix_frame lo F q ->@record_prefix_frame lo F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call (lo:N) {F} key f args:lo<=400 ->@frame_call F f ->
@record_prefix_frame lo F(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Small Pure s t tx hp fp sp M P O T A Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:QpE.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Local Lemma prefix_bind (lo:N) {F} key shape f args q:lo<=400 ->key<>tx_key ->@frame_call F f ->@record_prefix_frame lo F q ->
@record_prefix_frame lo F(DecCall key shape f args q).
Proof.
intros Small Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:QpE.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call) as (Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid)) in *.
assert(Tb:has_word bound tx_key tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body) as (Pt & Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as (_ & H & H' & _);lia].
Qed.
Local Example recipient_to_access:
prefix_target mark_access [strlit "tx"] recipient_suffix=Some(Seq optional_access after_access).
Proof. reflexivity. Qed.
Theorem checked_recipient_tail {F}:@record_prefix_frame 160 F (before_mark mark_access recipient_suffix).
Proof.
cbv [recipient_suffix recipient_mark prefix_target rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark mark_access].
repeat first [apply prefix_read;reflexivity|apply prefix_store;split;vm_compute;discriminate || reflexivity|
apply prefix_seq;[reflexivity| |]|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|exact(@scalar_value_frame F)]|
apply prefix_bind;[lia|discriminate|exact(@bytes_item_frame F)|]].
Qed.

Theorem recipient_tail_preserves_record {F}(s t:state 64 F) tx hp fp sp ret:
mapped s ->has_word s(strlit "tx")tx ->aligned 3 tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->evaluate(recipient_suffix,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tx+160 ->memory t cell=memory s cell.
Proof.
intros M Tx Al P O Fit Run.
destruct(checked_prefix_path _ _ _ _ recipient_to_access _ _ _ _ _ (reached_root _ s) Run)as(u & fin & Path & Site & Names & Rest).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Rest)as(exit & Exit & Same).
rewrite Run in Exit;injection Exit as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & End).
destruct(checked_recipient_tail s z tx hp fp sp M P O Tx Al Fit Prefix)as(Pz & Keep).
assert(Gu:globals z=globals u)by exact(f_equal snd End).
assert(Pu:arena_pointers u hp fp sp)by(unfold arena_pointers;rewrite <-Gu;exact Pz).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite Names by(left;reflexivity);exact Tx).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
intros cell Low;pose proof(decoder_suffix_header_cell u fin tx hp fp sp cell ret Mu Tu Pu O Fit ltac:(lia) Rest)as Tail.
rewrite(f_equal(fun d=>fst d cell)Same:memory t cell=memory fin cell),Tail,<-(f_equal(fun d=>fst d cell)End:memory z cell=memory u cell);exact(Keep cell Low).
Qed.
End Qbvr.

Module QbVL.
Import Qax.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qaj Qgu Qci QY QlR QaC QaM Qn0 Qrs QuT Qaa QN QkN Qau QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import QYr QZ Qp4 Qa6 QaI Qat Qsv.
Import QXk QaB QaZ QbQ Qfn Qba QaL Qd0 QcR Qao Qcp.
Import panProps.
Import Ast.
Import QanA QZ0 Qqx QQ Qda Qcs QaT.
Import QbLk.
Import QbCo QL0 Q6o Qbu Qb7 QbP8 Qcy QaA Qa5 Qbs.
Import Qbr0 Qbvr QbKq Qk0 Qab Qem Qc8 Qbh QaG Q2r.
Import alignment.
Local Opaque evaluate guest_table guestAst recipient_suffix.
Local Lemma recipient_choice_frame {F}:@tx_region_step F decode_recipient_choice.
Proof. unfold decode_recipient_choice;apply region_if;unfold read_recipient_arm,width_call;apply region_framed_call;[apply fixed_item_frame|apply to_item_frame]. Qed.
Local Example returns_tx:returns_local(strlit "tx")recipient_suffix=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recipient_choice_returns {F}(b fin:state 64 F) ret tx arr j count lo hi (tab hp fp sp:word 64):
mapped b ->evaluate(Seq decode_recipient_choice(Seq write_recipient recipient_suffix),b)=(Some(panSem.Return ret),fin) ->
has_word b(strlit "tx")tx ->has_word b(strlit "arr")arr ->has_word b(strlit "k")(n2w j) ->
bounded_descriptors b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->
arena_pointers b hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
exists key,ret=ValWord tx /\gas_cell fin tx 152=panSem.Word key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(returning_sequence decode_recipient_choice _ b fin ret eq_refl Exec)as(c & Read & Rest).
destruct(returning_sequence write_recipient _ c fin ret eq_refl Rest)as(after & Put & Tail).
destruct(recipient_choice_frame b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc & _).
assert(Q:has_word c(strlit "tx")tx /\exists key,has_word c(strlit "w")key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab)).
{ destruct(normal_choice_child _ _ _ _ _ Read)as[(_ & E)|(_ & E)];[exact(decoded_recipient_call b c true tx arr j count lo hi tab Mb Tx A K Rows J End E)|exact(decoded_recipient_call b c false tx arr j count lo hi tab Mb Tx A K Rows J End E)]. }
destruct Q as(T & key & W & Bounds).
destruct(stored_word c after _ (loc "w") _ key (increment_eval c _ tx (n2w 152) T) W Put)as(_ & Cell & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
assert(Ta:has_word after(strlit "tx")tx)by(unfold has_word;rewrite L;exact T).
assert(Pa:arena_pointers after hp fp sp)by(unfold arena_pointers;rewrite G;exact Pc).
exists key;split;[eapply(returns_local_sound _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold gas_cell;exact(eq_trans(recipient_tail_preserves_record after fin tx hp fp sp ret (mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Read Mb))
Ta Al Pa O Fit Tail (tx+n2w 152)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia))Cell).
Qed.
End QbVL.

Module QbVM.
Import Qba.
Import QcI.
Import alignment.
Import Qqd Qbq Qa0.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qbr0 QbVL QbCo Qqx.
Import QbQ QaM QbP8 QZ.
Definition slot_interval {F}(s:state 64 F) key (bounds:option(N*N)):=match bounds with
|None=>True|Some(lo,hi)=>exists w,has_word s key w /\lo<=w2n w<=hi end.
Definition interval_step key pre (p:prog 64) post:=forall F(s t:state 64 F),slot_interval s key pre ->
evaluate(p,s)=(None,t) ->slot_interval t key post.
Definition join_intervals (x y:option(N*N)):=match x,y with
|Some(l,h),Some(l',h')=>Some(N.min l l',N.max h h')|_,_=>None end.
Lemma interval_join {F}(s:state 64 F) key x y:
slot_interval s key x \/slot_interval s key y ->slot_interval s key(join_intervals x y).
Proof. destruct x as[[l h]|],y as[[m n]|];cbn;auto;intros[(w & K & B)|(w & K & B)];exists w;split;[exact K|lia|exact K|lia]. Qed.
Lemma interval_frame key pre p:QaM.framed key p=true ->interval_step key pre p pre.
Proof. intros Check F s t B Run;destruct pre as[[lo hi]|];[|exact Logic.I].
destruct B as(w & K & H);exists w;split;[unfold has_word;rewrite(QaM.framed_sound _ _ Check _ _ _ Run Logic.I);exact K|exact H]. Qed.
Lemma interval_value key pre n:interval_step key pre (Assign Local key (Const(n2w n))) (Some(w2n(n2w n:word 64),w2n(n2w n:word 64))).
Proof. intros F s t _ Run;destruct(assignment_state _ _ _ _ Run)as(v & [= <-] & ->);exists(n2w n);split;[apply bind_same|lia]. Qed.
Lemma interval_add key lo hi n:hi+n<dimword 64 ->interval_step key (Some(lo,hi)) (Assign Local key(increment key(n2w n)))(Some(lo+n,hi+n)).
Proof. intros Fit F s t (w & K & B) Run;destruct(assignment_state _ _ _ _ Run)as(v & E & ->);rewrite(increment_eval _ _ _ _ K)in E;injection E as <-.
exists(w+n2w n)%w;split;[apply bind_same|rewrite frame_slot_offset by lia;lia]. Qed.
Lemma interval_seq key lo mid hi p q:interval_step key lo p mid ->interval_step key mid q hi ->interval_step key lo(Seq p q)hi.
Proof. intros L R F s t H Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y);exact(R F u t(L F s u H X)Y). Qed.
Lemma interval_if key lo a b g p q:interval_step key lo p a ->interval_step key lo q b ->interval_step key lo(If g p q)(join_intervals a b).
Proof. intros L R F s t H Run;apply interval_join;destruct(normal_choice_child _ _ _ _ _ Run)as[(_ & E)|(_ & E)];[left;exact(L F s t H E)|right;exact(R F s t H E)]. Qed.
Definition interval_at key pre mark p target post:=forall F(s t:state 64 F),slot_interval s key pre ->
caller_path mark target t p s ->slot_interval t key post.
Lemma interval_done key b mark p:mark p=true ->interval_at key b mark p p b.
Proof. intros Mark F s t B P;inversion P;subst;congruence. Qed.
Lemma interval_then key pre mid post mark target p q:mark(Seq p q)=false ->interval_step key pre p mid ->
interval_at key mid mark q target post ->interval_at key pre mark(Seq p q)target post.
Proof. intros No L R F s t B P;inversion P;subst;try congruence;eapply R;[eapply L;eassumption|eassumption]. Qed.
Lemma interval_bind_other key pre post mark target name sh e q:mark(Dec name sh e q)=false ->key<>name ->
interval_at key pre mark q target post ->interval_at key pre mark(Dec name sh e q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w & K & B);exists w;split;[apply bind_other;[congruence|exact K]|exact B]. Qed.
Lemma interval_bind_const key pre post mark target n sh q:mark(Dec key sh(Const(n2w n))q)=false ->
interval_at key (Some(w2n(n2w n:word 64),w2n(n2w n:word 64))) mark q target post ->
interval_at key pre mark(Dec key sh(Const(n2w n))q)target post.
Proof. intros No IH F s t B P;inversion P;subst;try congruence;match goal with H:eval _ (Const _) = Some _|-_=>injection H as <- end;eapply IH;[|eassumption].
exists(n2w n);split;[apply bind_same|lia]. Qed.
Lemma interval_call_other key pre post mark target name sh f args q:mark(DecCall name sh f args q)=false ->key<>name ->
interval_at key pre mark q target post ->interval_at key pre mark(DecCall name sh f args q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w & K & B);exists w;split;[apply bind_other;[congruence|exact K]|exact B]. Qed.
Local Ltac solve_interval_step:=
first [apply interval_frame;reflexivity|apply interval_value|apply interval_add;vm_compute;reflexivity|
eapply interval_seq;[solve_interval_step|solve_interval_step]|eapply interval_if;[solve_interval_step|solve_interval_step]].
Local Ltac solve_interval_path:=
first [apply interval_done;reflexivity|eapply interval_then;[reflexivity|solve_interval_step|solve_interval_path]|
eapply interval_bind_other;[reflexivity|discriminate|solve_interval_path]|eapply interval_bind_const;[reflexivity|solve_interval_path]|
eapply interval_call_other;[reflexivity|discriminate|solve_interval_path]].
Theorem reflected_recipient_index:
exists b,interval_at(strlit "k") None recipient_mark after_slices
(Seq decode_recipient_choice(Seq write_recipient recipient_suffix)) b /\ b=Some(3,5).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
Theorem reflected_field_count:
exists b,interval_at(strlit "nfields") None (binding_name "lst") after_tx_alloc slices_binding b /\ b=Some(9,14).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
End QbVM.

Module Qaqk.
Import Qer QZ.
Import Qbhb QbP9.
Import QbVM.
Import Qba.
Import QcI.
Import alignment.
Import Qqd Qbq Qa0.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qbr0 QbVL QbCo Qqx.
Import QayQ QbP8 QbQ QaZ.
Definition envelope_fields_decl:=match prefix_target(decl_name "nfields")[]after_tx_alloc with Some q=>q|None=>Skip end.
Definition field_choice:=match envelope_fields_decl with Dec _ _ _ (Seq c _)=>c|_=>Skip end.
Definition envelope_top {F}(s:state 64 F) lo hi:=exists flag addr size tail,
FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct [ValWord flag;ValWord addr;ValWord size;ValWord tail]) /\
lo<=w2n addr /\w2n addr+w2n size=hi.
Definition full_top_call es:=Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")es:prog 64.
Lemma read_envelope_body {F}(s t:state 64 F) p len es:
mapped s ->w2n p+w2n len<dimword 64 ->extra.OPT_MMAP(eval s) es=Some[ValWord p;ValWord len] ->
evaluate(full_top_call es,s)=(None,t) ->envelope_top t(w2n p)(w2n p+w2n len).
Proof.
intros M End Args Run;destruct(assignment_call _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & A & Look & Body & ->).
rewrite Args in A;injection A as <-;rewrite(proj1 M)in Look.
destruct(full_slice_endpoint _ _ _ (guest_full_slice p len pc ls sh (dec_clock s) mid v M Look Body) End)as(f & a & n & -> & Lo & Hi).
exists f,a,n,len;split;[cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Theorem envelope_choice_range {F}(s t:state 64 F) p len:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
0<w2n len ->w2n p+w2n len<dimword 64 ->evaluate(field_choice,s)=(None,t) ->
envelope_top t(w2n p)(w2n p+w2n len).
Proof.
intros M P Len Positive End Run;destruct(normal_choice_child _ _ _ _ _ Run)as[(_ & Typed)|(_ & Untyped)].
- destruct(seq_done _ _ _ _ Typed)as(u & Read & Rest).
assert(Add:w2n(p+n2w 1)%w=w2n p+1)by(apply frame_slot_offset;lia).
assert(Sub:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
set(es:=[increment(strlit "p")(n2w 1);Op asm.Sub[Var Local(strlit "len");Const(n2w 1)]]:list(exp 64)).
assert(Args:extra.OPT_MMAP(eval s) es=Some[ValWord(p+n2w 1)%w;ValWord(len-n2w 1)%w]).
{ unfold es;cbn [extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ P);cbn [eval extra.OPT_MMAP];rewrite Len;reflexivity. }
destruct(read_envelope_body s u _ _ es M ltac:(rewrite Add,Sub;lia) Args Read)as(f & a & n & z & Top & Low & High).
lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(QaM.framed_sound (strlit "top") q eq_refl _ _ _ Rest Logic.I)as Frame end.
exists f,a,n,z;split;[rewrite Frame;exact Top|rewrite Add in Low,High;rewrite Sub in High;lia].
- destruct(normal_choice_child _ _ _ _ _ Untyped)as[(_ & Read)|(_ & Bad)].
+ exact(read_envelope_body s t p len [Var Local(strlit "p");Var Local(strlit "len")] M End ltac:(cbn[extra.OPT_MMAP eval];rewrite P,Len;reflexivity) Read).
+ rewrite evaluate_eqn in Bad;cbn[evaluate_body eval]in Bad;repeat match type of Bad with context[match ?x with _=>_ end]=>destruct x in Bad end;discriminate.
Qed.
Local Definition after_choice:=match envelope_fields_decl with Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Lemma checked_path_slots {F} mark tgt (t:state 64 F) p s keys:
caller_path mark tgt t p s ->prefix_target mark keys p=Some tgt ->same_slots keys s t.
Proof.
intros Path;induction Path as[Hit|k sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|k sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];intros Check name InName;[reflexivity|..].
- cbn [prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st st v B name InName).
- cbn [prefix_target]in Check;rewrite Off in Check;destruct(_ && _)%bool eqn:B in Check;[|discriminate].
apply andb_true_iff in B as(_ & All);rewrite forallb_forall in All;rewrite(IH Check name InName);exact(QaM.framed_sound name a (All name InName) _ _ _ Step Logic.I).
- cbn [prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st mid v B name InName).
Qed.
Local Example top_slot_path:prefix_target(binding_name "lst")[strlit "top"]after_choice=Some slices_binding.
Proof. reflexivity. Qed.
Definition top_at(pr:prog 64):=forall F(s b:state 64 F) p len,
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
0<w2n len ->w2n p+w2n len<dimword 64 ->caller_path(binding_name "lst")slices_binding b pr s ->
envelope_top b(w2n p)(w2n p+w2n len).
Local Lemma choice_to_slices:top_at(Seq field_choice after_choice).
Proof.
intros F s b p len M P Len Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(field_choice,s)=(None,?u),Tail:caller_path _ _ _ after_choice ?u|-_=>
destruct(envelope_choice_range s u p len M P Len Pos End Run)as(f & a & n & tail & Top & Bounds);
exists f,a,n,tail;split;[rewrite(checked_path_slots _ _ _ _ _ _ Tail top_slot_path (strlit "top")(or_introl eq_refl));exact Top|exact Bounds] end.
Qed.
Local Lemma top_seq p q:QaM.framed(strlit "p")p=true ->QaM.framed(strlit "len")p=true ->top_at q ->top_at(Seq p q).
Proof.
intros PP LL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(p,s)=(None,?u),Tail:caller_path _ _ _ q ?u|-_=>
apply(Next F u b addr len (mapped_preserved _ _ _ _ Run M));[unfold has_word;rewrite(QaM.framed_sound _ _ PP _ _ _ Run Logic.I);exact P|unfold has_word;rewrite(QaM.framed_sound _ _ LL _ _ _ Run Logic.I);exact L|exact Pos|exact End|exact Tail] end.
Qed.
Local Lemma top_decl k sh e q:k<>strlit "p" ->k<>strlit "len" ->top_at q ->top_at(Dec k sh e q).
Proof.
intros NP NL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Tail:caller_path _ _ _ q (set_var k ?v s)|-_=>exact(Next F (set_var k v s) b addr len M (bind_other s k v _ _ NP P)(bind_other s k v _ _ NL L) Pos End Tail) end.
Qed.
Theorem envelope_slice_origin:top_at after_tx_alloc.
Proof.
cbv [after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name rlp_decoder function_body guestFn_decode_transaction_rlp body].
repeat first[exact choice_to_slices|apply top_seq;[reflexivity|reflexivity|]|apply top_decl;[discriminate|discriminate|]].
Qed.
End Qaqk.

Module Q8f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qls Q15 Qdb Qcj QdR Qa9 Qdv QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QFg QaL Qub Qaqk Qao Qan Qvk.
Definition initial_authority(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "authority")|_=>false end.
Definition calls_setter(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Definition selection_boundary(p:prog 64):=match p with Seq (If (Cmp asm.NotEqual (Var Local k) _) _ _) (Seq (If _ _ _) _) =>bool_decide(k=strlit "cid_ok")|_=>false end.
Definition authority_locals:=match authorizations_loop with While _ (Dec _ _ _ (Dec _ _ _ b))=>b|_=>Skip end.
Definition selection_site:=List.hd Skip(List.filter selection_boundary(subs authority_locals)).
Definition selection_test:=match selection_site with Seq q _=>q|_=>Skip end.
Definition valid_authority_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "authority"))(panLang.Const(n2w 0)).
Definition valid_authority_body:=match selection_site with Seq _ (Seq(If _ b _) _)=>b|_=>Skip end.
Definition authority_bump:=match selection_site with Seq _ (Seq _ b)=>b|_=>Skip end.
Example selection_shapes:
inside_mark initial_authority calls_setter authorizations_loop=true /\
List.filter initial_authority(subs authorizations_loop)=[Dec(strlit "authority")One(panLang.Const(n2w 0))authority_locals] /\
first_mark_before_call selection_boundary(strlit "htab_set")authority_locals=Some selection_site /\
prefix_target selection_boundary [strlit "authority"] authority_locals=Some selection_site /\
selection_site=Seq selection_test(Seq(If valid_authority_guard valid_authority_body Skip)authority_bump) /\
allcalls(strlit "htab_set")selection_test=[] /\allcalls(strlit "htab_set")authority_bump=[] /\
keeps_local(strlit "authority")valid_authority_body &&nobind(strlit "authority")valid_authority_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem selection_before_scoped_setter {F} root(head u:state 64 F) q args key:
inside_mark initial_authority calls_setter root=true ->
List.filter initial_authority(subs root)=[Dec(strlit "authority")One(panLang.Const(n2w 0))authority_locals] ->
lreach root head q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before chosen,lreach root head selection_site before /\
has_word before(strlit "authority")(n2w 0) /\evaluate(selection_test,before)=(None,chosen) /\
has_word chosen(strlit "authority")key /\key<>n2w 0 /\lreach valid_authority_body chosen q u.
Proof.
intros Inside Names Site Here Key;destruct selection_shapes as(_ & _ & Prefix & Slots & Shape & NoSelect & NoBump & Keep).
assert(Mark:calls_setter q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(lexical_enclosing_site _ _ _ _ _ _ Inside Site Mark)as(node & s & I & Scope & Path).
assert(List.In node(List.filter initial_authority(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & [= <-] & Rest)];[contradiction|].
destruct(first_mark_run _ _ _ _ _ _ _ _ Prefix Rest Here)as(before & P & Tail).
pose proof(checked_path_slots _ _ _ _ _ _ P Slots (strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
assert(At:lreach root head selection_site before).
{ eapply join_lexical_paths;[exact Scope|];eapply join_lexical_paths;[eapply lrs;[apply lr0|apply l_dec;reflexivity]|exact(caller_path_lexical _ _ _ _ _ P)]. }
rewrite Shape in Tail;destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Left|(chosen & E & Next)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Bad;rewrite NoSelect in Bad;contradiction. }
destruct(lreach_seq _ _ _ _ _ Next)as[(-> & _)|[Gate|(s1 & _ & Wrong)]];[contradiction| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Wrong Here)as Bad;rewrite NoBump in Bad;contradiction. }
destruct(lreach_if _ _ _ _ _ _ Gate)as[(-> & _)|(w & Test & Body)];[contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Take.
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Body Here)as Bad;contradiction. }
assert(Actual:has_word chosen(strlit "authority")key)by(unfold has_word in *;rewrite(lreach_lkeep _ _ _ _ _ Keep Body)in Key;exact Key).
exists before,chosen;split;[exact At|split;[exact Z|split;[exact E|split;[exact Actual|split;[|exact Body]]]]].
intros ->;cbn[valid_authority_guard eval]in Test;rewrite Actual in Test;injection Test as <-;discriminate Take.
Qed.

Theorem selection_before_setter {F}(head u:state 64 F) q args key:
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before chosen,lreach authorizations_loop head selection_site before /\
has_word before(strlit "authority")(n2w 0) /\evaluate(selection_test,before)=(None,chosen) /\
has_word chosen(strlit "authority")key /\key<>n2w 0 /\lreach valid_authority_body chosen q u.
Proof.
exact(selection_before_scoped_setter authorizations_loop head u q args key (proj1 selection_shapes)(proj1(proj2 selection_shapes))).
Qed.
End Q8f.

Module QPl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qls Q15 Qdb Qcj QdR Qa9 Qdv QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QFg QaL Qub Qaqk Qao Qan Qvk.

Import Q8f QaB QaZ Qhv QOa Qme Qn5 QT QQ Qab QN QZ Qac QaaX QQw QbH Qam.
Import SourceSemantics Parameters.
Definition selector_guard(p:prog 64):=match p with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition selector_left(p:prog 64):=match p with If _ b _=>b|_=>Skip end.
Definition nonce_test:=selector_left selection_test.
Definition capture_authority:=selector_left nonce_test.
Definition recovered_test:=match capture_authority with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition recovery_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "rec")]:prog 64.
Definition check_after_warm:=match selector_left recovered_test with Seq _ q=>q|_=>Skip end.
Definition accepted_test:=match check_after_warm with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition auth_arg:exp 64:=Var Local(strlit "auth").
Example selection_ast:
selection_test=If(selector_guard selection_test)nonce_test Skip /\
nonce_test=If(selector_guard nonce_test)capture_authority Skip /\
capture_authority=DecCall(strlit "rec")One(strlit "recover_authority")[auth_arg]recovered_test /\
recovered_test=If(selector_guard recovered_test)(Seq recovery_warm check_after_warm) Skip /\
check_after_warm=DecCall(strlit "ok")One(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]accepted_test /\
accepted_test=If(selector_guard accepted_test)(Assign Local(strlit "authority")(Var Local(strlit "rec")))Skip.
Proof. repeat split;reflexivity. Qed.

Lemma changed_guard {F} g body(s t:state 64 F):
evaluate(If g body Skip,s)=(None,t) ->s<>t ->lchild(If g body Skip)s body s /\evaluate(body,s)=(None,t).
Proof.
intros E D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as Eq;contradiction.
Qed.

Import Qcx Qsx QbR QcB Qay Qjr QgV Qgh Qcl QaN QcK QhL.
Definition marked_selection(p:prog 64):=check_marks [] p &&writes_other_heap p &&excludes_site mem_init_mark after_memory_init p.
Example selection_floors:marked_selection recovered_test=true /\marked_selection valid_authority_body=true /\
forallb(excluded_entry calls_setter writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem selection_recovers_key {F}(s t:state 64 F)key:
mapped s ->has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,t) ->
has_word t(strlit "authority")key ->key<>n2w 0 ->
exists ls z,lreach selection_test s capture_authority s /\
QJ.entry_call s(strlit "recover_authority")[auth_arg]recovery_body ls One /\
evaluate(recovery_body,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord key)),z) /\
forall low,allocated_through low(globals z) ->allocated_through low(globals t).
Proof.
intros M Zero Run Chosen Nz.
destruct selection_ast as(A & B & C & D & E & G).
assert(Diff:s<>t)by(intros <-;unfold has_word in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
rewrite A in Run;destruct(changed_guard _ _ _ _ Run Diff)as(Edge1 & Next).
rewrite B in Next;destruct(changed_guard _ _ _ _ Next Diff)as(Edge2 & Capture).
assert(Path:lreach selection_test s capture_authority s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(normal_bind_clock _ _ _ _ _ s t Capture)as Tick.
destruct(normal_bind _ _ _ _ _ _ _ Capture)as(vs & body & ls & rt & val & z & endst & Args & Look & Recover & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(recovery_body,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as -> _ ->|discriminate].
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in *.
pose proof Tail as Save;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Recover)(proj1 M))as CodeZ.
unfold has_word in Chosen;rewrite leave_local_other in Chosen by discriminate.
assert(MidZero:has_word mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros <-;unfold has_word in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite D in Tail;destruct(changed_guard _ _ _ _ Tail Diff2)as(_ & Sequence).
destruct(sequence_normal_parts _ _ _ _ Sequence)as(check & Warm & Checked).
assert(Keep:forall k,FLOOKUP(locals check)k=FLOOKUP(locals mid)k).
{ intro k;exact(keeps_local_sound k (recovery_warm,mid) eq_refl _ _ Warm (or_introl eq_refl)). }
rewrite E in Checked;destruct(normal_bind _ _ _ _ _ _ _ Checked)as(vv & fn & ll & shape & ok & y & fin & _ & _ & _ & Accept & ->).
rewrite leave_local_other in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in *.
assert(ZeroLast:has_word last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros <-;unfold has_word in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(changed_guard _ _ _ _ Accept Diff3)as(_ & Assign).
destruct(local_assignment _ _ _ _ Assign)as(w & Read & Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as <-;injection Chosen as ->.
exists ls,z;split;[exact Path|split;[exists vs;auto|split;[exact Recover|]]].
intros low Init;apply(resuming_marked_heap_floor recovered_test mid _ low None CodeZ eq_refl eq_refl eq_refl Init Save Logic.I).
Qed.

Import QaP QG Qq4 QhL QgZ QcX QcB Qay QdO QaY Qaa Qae Qad.
Definition rec_binding(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")|_=>false end.
Example recovery_caller_sources:
forallb(excluded_entry rec_binding writer_family)(functions guestAst)=true /\
forallb(excluded_entry rec_binding init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem setter_recovery_history {F}(start head u:state 64 F) q args key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start authorizations_loop head ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before ls z,lreach authorizations_loop head capture_authority before /\
QJ.entry_call before(strlit "recover_authority")[auth_arg]recovery_body ls One /\
evaluate(recovery_body,set_locals ls(dec_clock before))=(Some(panSem.Return(ValWord key)),z) /\
clock u<=clock z /\heap_ptr_at before key /\sourceBase<=w2n key /\aligned 3 key /\
heap_ptr_at z(heap_next key(n2w 24)) /\w2n key+24<=w2n(heap_next key(n2w 24))<=w2n heap_limit /\
(forall a,query_words key 20 a ->contained_word key 24 a) /\allocated_through (w2n key+24)(globals u).
Proof.
intros M Base Global Site Here Key.
destruct(selection_before_setter head u q args key Site Here Key)as(before & chosen & Visit & Zero & E & Selected & Nz & Suffix).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Visit)))as Mb.
destruct(selection_recovers_key before chosen key Mb Zero E Selected Nz)as(ls & z & Path & En & Recover & Floor).
assert(Caller:lreach authorizations_loop head capture_authority before).
{ refine(join_lexical_paths _ _ _ _ _ _ _ Path);rewrite(proj1(proj2(proj2(proj2(proj2 selection_shapes)))))in Visit.
exact(lrs _ _ _ _ _ _ Visit(l_seql _ _ _)). }
pose proof(reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Caller))as At.
assert(HereRec:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(split;reflexivity).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At HereRec En)as GlobalRec.
destruct(source_selected_heap rec_binding (proj1 recovery_caller_sources)(proj2 recovery_caller_sources)
eq_refl eq_refl eq_refl start before capture_authority M Base eq_refl At)as(hp & H & Low & Cap & Al).
assert(NZ:ValWord key<>ValWord(n2w 0))by(intro Bad;injection Bad as Eq;contradiction).
destruct(successful_authority_at_entry_heap (set_locals ls(dec_clock before)) z hp _ Mb H Al Cap Recover NZ)as(Val & Top & Size).
injection Val as <-.
destruct(successful_authority_region start _ z _ M Base GlobalRec Recover NZ)as(gate & k & _ & Val & _ & _ & _ & _ & _ & Cover).
injection Val as <-.
assert(After:allocated_through(w2n key+24)(globals chosen))by(apply Floor;exists(heap_next key(n2w 24));auto).
assert(Mc:mapped chosen)by(exact(mapped_preserved _ _ _ _ E Mb)).
assert(HereSet:calls_setter q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
assert(AtSetter:allocated_through(w2n key+24)(globals u)).
{ refine(runtime_heap_floor valid_authority_body chosen (w2n key+24) (proj1 Mc) _ calls_setter (proj2(proj2 selection_floors)) eq_refl eq_refl After q u (lreach_reached _ _ _ _ Suffix) HereSet).
intros p y xs VisitReset Reset;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) valid_authority_body chosen p y (proj1 Mc) eq_refl VisitReset)as Off.
destruct p;cbn[calls_here]in Reset;try contradiction;destruct Reset as[-> _];discriminate Off. }
exists before,ls,z;split;[exact Caller|split;[exact En|split;[exact Recover|split;[|exact(conj H(conj Low(conj Al(conj Top(conj Size(conj Cover AtSetter))))))] ]]].
pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Suffix))as T.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) HereRec En)as R.
pose proof(reached_return_time _ _ _ _ R)as Time;rewrite E,Recover in Time;cbn[snd]in Time;lia.
Qed.




Theorem recovery_after_loop_head {F}(head before:state 64 F) initial key:
mapped head ->heap_ptr_at head initial ->w2n initial<=w2n heap_limit ->
lreach authorizations_loop head capture_authority before ->heap_ptr_at before key ->w2n initial<=w2n key.
Proof.
intros M H Cap Path Ptr.
assert(Floor:pointer_property(above_floor(w2n initial))head)by(exists initial;exact(conj H(conj(N.le_refl _)Cap))).
assert(Seen:pointer_property(above_floor(w2n initial))before).
{ refine(runtime_heap_floor authorizations_loop head (w2n initial) (proj1 M) _ rec_binding (proj1 recovery_caller_sources)
eq_refl eq_refl Floor capture_authority before (lreach_reached _ _ _ _ Path) eq_refl).
intros p y xs Visit Reset;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) authorizations_loop head p y (proj1 M) eq_refl Visit)as Off.
destruct p;cbn[calls_here]in Reset;try contradiction;destruct Reset as[-> _];discriminate Off. }
destruct Seen as(h & P & Bound & _);unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-;exact Bound.
Qed.
End QPl.

Module QalQ.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qhv Qxj Qbw Qar Qbj Qcq QaX Qam QcO Qad Qae QZ.
Open Scope N_scope.

Import QQw QaaX QT QU QJ QeM QQ QG Qaf Qab QbH.

Import Q5r Qey QtS.


Import Qag2 QabL QFg Q8C Q8f QPl QX5 Qamx Qmf Qa9 Q15 Qdb Qki Qdv Qg4 Qan Qaa QeX Qqk Qa4.
Definition auth_while(p:prog 64):=match p with While _ _=>true|_=>false end.
Example direct_loop_checks:inside_mark auth_while calls_setter after_set_for=true /\
List.filter auth_while(subs after_set_for)=[authorizations_loop].
Proof. vm_compute;split;reflexivity. Qed.




Import QbK QbW.
Theorem direct_setter_peer_end {F}(start gate:state 64 F)site xs written second:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_set_for gate ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
calls_here site(strlit "htab_set")xs ->
forall u body ls rt out t,lreach after_set_for gate site u ->authorization_tables u written second ->
QJ.entry_call u(strlit "htab_set")xs body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->
(forall tab key,has_word(set_locals ls(dec_clock u))(strlit "t")tab ->has_word u(strlit "authority")key ->authorization_array_end u tab<=w2n key) ->
authorization_tables t written second /\forall peer,(peer=written \/peer=second) ->
~has_word(set_locals ls(dec_clock u))(strlit "t")peer ->authorization_array_end t peer=authorization_array_end u peer.
Proof.
intros M Base Root Order W S Here u body ls rt out t Lex Pair Enter Run Good Bounds.
assert(Mark:calls_setter site=true)by(destruct site;try contradiction;destruct Here as[-> _];reflexivity).
destruct(lexical_enclosing_site auth_while calls_setter after_set_for gate u site (proj1 direct_loop_checks) Lex Mark)
as(loop & head & On & Prior & Path).
assert(In:List.In loop(List.filter auth_while(subs after_set_for)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact On]).
rewrite(proj2 direct_loop_checks)in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prior))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
destruct pair_local_scope as(_ & Wk & Sk).
assert(Wh:has_word head(strlit "written")written)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Wk Prior);exact W).
assert(Sh:has_word head(strlit "set_for")second)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Sk Prior);exact S).
destruct(delegation_setter_operands head u site xs body ls rt written second Mh Wh Sh Path Here Enter)
as(-> & tab & key & Choice & Auth & Tab & Key & V).
set(e:=set_locals ls(dec_clock u))in *.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Path))as Mu.
destruct(setter_completed_return e t out (proj1 Mu)Run Good)as(rv & ->).
destruct(setter_recovery_history start head u site xs key M Base Global Path Here Auth)
as(before & rl & z & _ & _ & _ & _ & _ & Low & _ & _ & _ & Query & ceil & Ptr & High & _).
pose proof(Bounds tab key Tab Auth)as End.
pose proof(authorization_tables_floor u written second ceil Pair Ptr)as Below.
destruct Pair as(hp & a & d & H & A & Cap & Group).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
set(X:=below_owns prefix_base written).
assert(Gr:instance_group e hp X [auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ Group ltac:(lia) eq_refl eq_refl);reflexivity. }
pose proof(proj1(proj1(proj1 Gr _ (or_introl eq_refl))))as WrittenBase.
change(sourceBase<=w2n written)in WrittenBase.
assert(Fits:forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n (-> & ->);change(w2n prefix_base)with 88;change sourceBase with 2701131776 in WrittenBase;lia. }
assert(KeyLow:88<=w2n key)by(change sourceBase with 2701131776 in Low;lia).
assert(Ne:written<>second)by(intros Eq;rewrite Eq in Order;lia).
assert(Stable:forall r top,instance_ready u hp r ->instance_ready t top r ->
authorization_array_end t(table_address r)=authorization_array_end u(table_address r)).
{ intros r top Old New;unfold authorization_array_end;rewrite(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ Old)),
(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ New));reflexivity. }
destruct Choice as[->| ->].
- pose proof(authorization_array_end_apart e hp (auth_row written a) key (proj1(proj1 Gr _ (or_introl eq_refl)))End)as Apart.
destruct(set_with_peer e t hp X (auth_row written a)(auth_row second d)key (n2w 1) rv Gr Ne Fits KeyLow High eq_refl Apart Query
H A Cap Mu Tab Key V Run)as(top & a' & Top & Al & Size & New & _).
split;[exists top,a',d;exact(conj Top(conj Al(conj(proj2 Size)New)))|].
intros peer [->| ->] Other;[contradiction|].
exact(Stable _ top (proj1(proj1 Group _ (or_intror(or_introl eq_refl)))) (proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
- pose proof(authorization_array_end_apart e hp (auth_row second d) key (proj1(proj1 Gr _ (or_intror(or_introl eq_refl))))End)as Apart.
destruct(set_with_peer e t hp X (auth_row second d)(auth_row written a)key (n2w 1) rv (flip_pair e hp X _ _ Gr)
ltac:(change(second<>written);congruence) Fits KeyLow High eq_refl Apart Query H A Cap Mu Tab Key V Run)as(top & d' & Top & Al & Size & New & _).
split;[exists top,a,d';exact(conj Top(conj Al(conj(proj2 Size)(flip_pair t top X _ _ New))))|].
intros peer [->| ->] Other;[|contradiction].
exact(Stable _ top (proj1(proj1 Group _ (or_introl eq_refl))) (proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
Qed.
End QalQ.

Module Q8T.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qf3 Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qkq Qg2 QaH QtD Qag Qac QjT QN QJ Qjd Qef Qaf.
Import lemmas.
Import Qakn QaQ Qbe Qa2 QaD QaJ QaR Qaw Qai1 QpB Qm1 Qp8 Qdb.

Definition code_peer_catalog {F}(s:state 64 F) written second a d:=
exists bs tx msg fence first owns buf,runtime_tables_owning s bs tx msg fence first owns /\
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) /\w2n buf+52<=w2n tx /\w2n buf+52<=w2n written /\
owns buf 52 /\forall peer,List.In peer [auth_row written a;auth_row second d] ->forall c k,
instance_segments peer c k ->exists base n,owns base n /\w2n base<=w2n c /\w2n c+k<=w2n base+n.

Theorem code_fixed_peers {F}(s t:state 64 F) hp written second a d rv:
let pair:=[auth_row written a;auth_row second d] in mapped s ->w2n written<=w2n second ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)pair ->code_peer_catalog s written second a d ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\instance_group t top (below_owns prefix_base written)pair.
Proof.
intros pair M Order H A Cap Group (bs & tx & msg & fence & first & owns & buf & Tables & Sk & Gap & Old & Buf & Cover) Run.
destruct Tables as(h & os & fs & ws & Hp & _ & _ & _ & Room & _ & _ & _ & _ & Ts & _ & Tx & _ & Rows & _).
unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & target & post & Where & (Slot & _)).
assert(T:List.In target((os++fs)++ws)).
{ apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left. }
destruct(proj1 Rows target T)as(Ready & Away).
destruct(code_lookup_physical_frame s t hp tx buf target rv M H A Cap Sk Gap ltac:(pose proof(w2n_lt fence);lia) Ts Slot Ready
(fun c k Seg=>Away buf 52 c k Buf Seg) Run)as((top & Top & Al & Size) & _ & Keep).
exists top;split;[exact Top|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(group_data_frame s t hp top _ pair Group (proj1 Size) D B).
intros row c k cell In Seg Inside;pose proof(proj1(proj1 Group row In))as R.
pose proof(proj1(instance_span s hp row c k R Seg))as Low.
destruct R as(Base & Width & Wide & Contents).
destruct(table_contents_segments s hp _ _ _ _ Contents Base Wide c k Seg)as(L & Len & Hi).
destruct(Cover row In c k Seg)as(base & n & O & Lo & End).
apply(Keep c k cell L Len Hi);[right;destruct In as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia| |exact Inside].
intros x m Part;destruct(Away base n x m O Part);[left|right];lia.
Qed.

Theorem code_peer_frame {F}(s t:state 64 F) hp written second a d rv:
let pair:=[auth_row written a;auth_row second d] in mapped s ->w2n written<=w2n second ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)pair ->code_peer_catalog s written second a d ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros pair M Order H A Cap Gr Catalog Run.
destruct(code_fixed_peers s t hp written second a d rv M Order H A Cap Gr Catalog Run)
as(top & Pt & Al & Size & New);exists top,a,d;auto.
Qed.


Import Qmf Qa9 Qab Qaa Qan.
Definition reached_code_catalog {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->code_peer_catalog(set_locals ls(dec_clock u))written second a d.
Theorem code_pair_invocation {F} root(gate:state 64 F)site xs written second:
mapped gate ->w2n written<=w2n second ->reached_code_catalog root gate site xs written second ->
preserves_lexical_invocation root gate(fun t=>authorization_tables t written second)site(strlit "get_code")xs.
Proof.
intros M Order Catalog u b ls rt out t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Enter)as Id.
change(b=function_body guestFn_get_code)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mu)in L;exfalso.
exact(no_dispatch_nonfee_error (strlit "get_code") ltac:(vm_compute;reflexivity) _ _ _ _ L e t err(proj1 Mu)Run). }
destruct Ret as(v & ->);destruct Pair as(hp & a & d & H & A & Cap & Gr).
specialize(Catalog u _ ls rt Path Enter hp a d H Gr).
apply(code_peer_frame e t hp written second a d v Mu Order H A Cap);[|exact Catalog|exact Run].
apply(group_data_frame u e hp hp _ _ Gr ltac:(lia) eq_refl eq_refl);reflexivity.
Qed.
End Q8T.

Module QalD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qf3 Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qkq Qg2 QaH QtD Qag Qac QjT QN QJ Qjd Qef Qaf.
Theorem warm_fixed_peers {F}(s t:state 64 F) child warm hp written second a b out:
let pair := [auth_row written a;auth_row second b] in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 168=Word(table_address warm) ->
reusable_instance_ready s hp warm ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)pair ->
(forall row,List.In row pair ->apart_from(instance_segments row)warm) ->
evaluate(function_body guestFn_warm_address,s)=(out,t) ->finish_or_error out ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
instance_group t top (below_owns prefix_base written)pair.
Proof.
intros pair M Ev Slot Ready H Al Lim Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr") err _ _ Run)as(label & e & u & At & -> & _).
pose proof(guest_excluded raises_evm dispatch_nonfee dispatch_nonfee_closed
_ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(excluded_reach _ _ dispatch_nonfee_closed _ _ _ _ (proj1 M) Ch At)as Bad;discriminate Bad. }
destruct Ret as(v & ->).
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t v Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(body & ls & rt & rv & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ body ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
assert(Etr:tab=table_address warm).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.

assert(Ready2:reusable_instance_ready e2 hp warm).
{ destruct Ready as(Base & Width & Wide & Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s e2 hp hp _ _ _ (table_lanes warm)_ Contents ltac:(lia) Width eq_refl eq_refl eq_refl);reflexivity. }
destruct(setter_keeps_frontier (w2n hp)e2 z _ Me2 (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Body Logic.I)as(top & Pt & Size).
destruct(setter_keeps_heap_alignment e2 z _ Me2 (ex_intro _ hp(conj H Al))Body Logic.I)as(h & P & At);rewrite Pt in P;injection P as <-.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).

exists top;split;[unfold heap_ptr_at;rewrite Gt;exact Pt|split;[exact At|split;[exact(proj2 Size)|]]].
apply(group_data_frame s t hp top _ pair Group (proj1 Size) Dmt Bmt).
intros row base n cell In Seg Inside;destruct(proj1(proj1 Group row In))as(Base & Width & Wide & Contents).
destruct(table_contents_segments s hp _ _ _ _ Contents Base Wide base n Seg)as(L & Len & Hi).
assert(Apart:apart_from(fun c k=>c=base /\k=n)warm)by(intros c k x m (-> & ->) Part;exact(Peers row In _ _ _ _ Seg Part)).
rewrite Mt;exact(reusable_set_segment e2 z hp warm kw vw rv Ready2 H Lim Me2 Ht Hk Hv Body
base n cell L Len Hi (proj1(apart_as_segments _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.

Theorem warm_peer_frame {F}(s t:state 64 F) child warm hp written second a b out:
let pair := [auth_row written a;auth_row second b] in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 168=Word(table_address warm) ->
reusable_instance_ready s hp warm ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)pair ->
(forall row,List.In row pair ->apart_from(instance_segments row)warm) ->
evaluate(function_body guestFn_warm_address,s)=(out,t) ->finish_or_error out ->
authorization_tables t written second.
Proof.
intros pair M Active Slot Ready H A Cap Gr Peers Run Good.
destruct(warm_fixed_peers s t child warm hp written second a b out M Active Slot Ready H A Cap Gr Peers Run Good)
as(top & Pt & Al & Max & Preserved).
exists top,a,b;exact(conj Pt(conj Al(conj Max Preserved))).
Qed.
End QalD.

Module Qath.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaGH QkI Qb1 QL3 QaL Qbu Qb7 Qag Qa9 QdR Qdv Qan QJ.
Open Scope N_scope.
Import QaV.

Import QbX QCb.
Lemma marked_lexical_edge {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->immediate_mark mark p=true.
Proof.
intros Edge Seen;destruct Edge;cbn[immediate_mark];try exact Seen;try solve[apply Bool.orb_true_iff;auto].
destruct(negb _)in Seen;apply Bool.orb_true_iff;auto.
Qed.
Theorem lexical_parent {F} mark parent root(s:state 64 F) q u:
mark root=false ->forallb parent(collect_sites(immediate_mark mark)root)=true ->
lreach root s q u ->mark q=true ->
exists p v,lreach root s p v /\lchild p v q u /\parent p=true.
Proof.
intros Off Parents Visit On;inversion Visit as[|p v q0 u0 Before Edge];subst;[congruence|].
exists p,v;split;[exact Before|split;[exact Edge|]].
rewrite forallb_forall in Parents.
apply Parents;apply(ProofBatch0073.QCb.selected_lexical_site _ _ _ _ _ Before).
exact(marked_lexical_edge _ _ _ _ _ Edge On).
Qed.
End Qath.

Module QaqD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX Qay QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ QaG.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import Qath Qcp QaUq QbP QaV.
Definition address_key(create:bool):=if create then strlit "ct" else strlit "sender".
Definition address_fn(create:bool):=if create then strlit "compute_contract_address" else strlit "recover_sender_with_chain_id".










Definition address_mark create(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=address_fn create)|_=>false end.




Local Lemma singleton_parent {F} mark root(s:state 64 F) q u parent:
mark root=false ->collect_sites(immediate_mark mark)root=[parent] ->
lreach root s q u ->mark q=true ->exists v,lreach root s parent v /\lchild parent v q u.
Proof.
intros Off Only At Seen.
destruct(lexical_parent mark(fun p=>true)root s q u Off ltac:(rewrite Only;reflexivity) At Seen)as(p & v & Before & E & _).
pose proof(ProofBatch0073.QCb.selected_lexical_site _ _ _ _ _ Before(marked_lexical_edge _ _ _ _ _ E Seen))as Member.
rewrite Only in Member;destruct Member as[<-|[]];eauto.
Qed.
End QaqD.

Module Qar5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QU Qls Q15 Qdb Qcj QdR Qa9 Qdv QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QFg QaL Qub Qaqk Qao Qan Qvk.

Import Q8f QaB QaZ Qhv QOa Qme Qn5 QT QQ Qab QN QZ Qac QaaX QQw QbH Qam.
Import SourceSemantics Parameters.
Import QbN QPl QX5 QaqD QbX QaV QCb Qath.
Definition warm_name_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Definition warm_sequence(p:prog 64):=match p with Seq a _=>warm_name_site a|_=>false end.
Definition warm_test(p:prog 64):=match p with If _ a _=>warm_sequence a|_=>false end.






Import QdO Qaa QG Qad Qae QjT QxW.
End Qar5.

Module QafF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Theorem warm_authorization_pair {F}(s t:state 64 F) child warm hp key written second a b out:
let pair := [auth_row written a;auth_row second b] in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 168=Word(table_address warm) ->has_word s(strlit "addr")key ->
truncate_row s hp warm ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->
apart_from(fun c k=>c=key /\k=24)warm ->
instance_group s hp (below_owns prefix_base written)pair ->
(forall row,List.In row pair ->apart_from(instance_segments row)warm) ->
evaluate(function_body guestFn_warm_address,s)=(out,t) ->finish_or_error out ->
exists stop moved,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address moved=table_address warm /\truncate_row t stop moved /\
instance_group t stop (below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)moved).
Proof.
intros pair M Ev Slot K Tr H Al Lim Width Ak End Apart Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr") err _ _ Run)as(label & e & u & At & -> & _).
pose proof(guest_excluded raises_evm dispatch_nonfee dispatch_nonfee_closed
_ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(excluded_reach _ _ dispatch_nonfee_closed _ _ _ _ (proj1 M) Ch At)as Bad;discriminate Bad. }
destruct Ret as(v & ->).
destruct(warm_address_linked s t child warm hp key v M Ev Slot K Tr H Al Lim Width Ak End Apart Run)
as(stop & moved & Top & Al' & Span & Addr & _ & _ & Row & Move & Keep & Dom & Byte).
assert(Bounds:forall r,List.In r pair ->forall base n,instance_segments r base n ->
88<=w2n base /\24<=n /\w2n base+n<=w2n hp).
{ intros r In;destruct(proj1(proj1 Group r In))as(Base & _ & Wide & Contents).
exact(table_contents_segments s hp _ _ _ _ Contents Base Wide). }
exists stop,moved;split;[exact Top|split;[exact Al'|split;[exact Span|split;[exact Addr|split;[exact Row|split]]]]].
- apply(group_data_frame s t hp stop _ pair Group (proj1 Span) Dom Byte).
intros r base n cell In Seg Inside;destruct(Bounds r In _ _ Seg)as(L & Size & Hi).
apply(Keep _ _ _ L Size Hi);[intros c k x m (-> & ->) Part;exact(Peers r In _ _ _ _ Seg Part)|exact Inside].
- intros r In;apply Move;[exact(Peers r In)|intros c k Seg;exact(proj2(proj2(Bounds r In c k Seg)))].
Qed.
End QafF.

Module Qcae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import panLang.
Import Qo8 Qbh Qh1 QFk QbX Qbc QQ.
Import QaxO Qe9 Qaeo Qac Qck.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>warm_set_site a|_=>false end.
Definition warm_named(f:funname):=bool_decide(f=strlit "warm_address").
Definition warm_bound(p:prog 64):=match p with DecCall _ _ f _ _=>warm_named f|_=>false end.
Local Abbreviation warm_body:=(function_body guestFn_warm_address).
Example warm_entry_origins:sole_parent warm_set_site warm_body /\origins_checked warm_body_mark no_origin warm_named /\
forallb(excluded_entry warm_bound(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qcae.

Module QahH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q97 QahG QLv QaaY QaiN Qn2 Qbw Qae1 QUy Qxj Qbp Qad Qae Qlp Qdv QG Qaa Qaf QJ Qan Qa9 Q7C QdR QU Qay Qbc Qdb QxA QzM QP7 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagk QanF QtS QX5.
Import Qcj Qag1 QalP Qhv Qbj Qar Qam Qg5 QaX.

Import QaoU Qamx Qaea QXF QaeL Qcc Qjx QeX Qmf Qag Qac QbC Qbg QbP.
Import Qbo Qanl QmH Qnh Qvn Qah Qcm QcO QZ Qb5 QPf Qvk.
Import Qar5 QanG QafF QxW Qb0 QGu QY Qcq.
Import Qcae QaxO Qbm QbX QaV QbG Qe9 Qaj Qjd Qef Qbar Qlp QjT Qcr QaH QdO.
Definition warm_registration {F}(en:state 64 F):=forall site u xs b ls rt,
reached deleg_body en site u ->calls_here site(strlit "warm_address")xs ->
QJ.entry_call u(strlit "warm_address")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists hp child warm,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\gas_cell e child 168=Word(table_address warm) /\
reusable_instance_ready e hp warm /\
(forall gate written second a d,lreach deleg_body en after_set_for gate ->lreach after_set_for gate site u ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
forall row,List.In row [auth_row written a;auth_row second d] ->apart_from(instance_segments row)warm).

 
Definition warm_operand(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ev")&&bool_decide(off=n2w 168)
|_=>false end.
Example warm_setter_parent:sole_parent warm_operand(function_body guestFn_warm_address).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem registered_warm_setter {F}(start en st:state 64 F)site key value b ls rt:
mapped start ->reached QG.entry_call start deleg_body en ->warm_registration en ->
reached deleg_body en site st ->calls_here site(strlit "htab_set")[gas_load(strlit "ev")168;key;value] ->
QJ.entry_call st(strlit "htab_set")[gas_load(strlit "ev")168;key;value]b ls rt ->
exists hp row,set_ready(set_locals ls(dec_clock st))hp row.
Proof.
intros M Root Rows At Here Enter;pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce.
assert(Mark:warm_operand site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct warm_setter_parent as((D & P) & Only & _).
destruct(reached_incoming _ _ _ D P deleg_body en st site Ce eq_refl eq_refl At Mark)
as(q & s & R & Edge & [Match|(f & args & loc & sh & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) (reached_trans _ _ _ _ _ _ Root R) Match)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(child_run(Seq(panLang.Call(Some(None,None))(strlit "htab_set")(table_arguments warm_addresses))(panLang.Return(Const(n2w 0))))s site st)in Edge.
inversion Edge;subst;try discriminate Mark.
destruct warm_entry_origins as(_ & (Db & Pb) & _).
destruct(reached_incoming _ _ _ Db Pb deleg_body en st (function_body guestFn_warm_address) Ce eq_refl eq_refl R eq_refl)
as(caller & u & Visit & _ & [Bad|(f & args & loc & sh & Name & Call & In & Est)]);[discriminate Bad|].
unfold warm_named in Name;apply bool_decide_spec in Name;subst f.
destruct(Rows _ _ _ _ _ _ Visit Call In)as(hp & child & row & H & Max & Ev & Slot & Ready & _).
subst st;set(x:=set_locals loc(dec_clock u))in *.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root R))as Mx.
destruct(checked_scalar_call_argument x _ _ b ls rt _ _ _ 0%nat(strlit "t")(gas_load(strlit "ev")168)(proj1 Mx) Enter hs_lookup eq_refl eq_refl)
as(tab & _ & Rd & T).
pose proof(load_glob_w x _ child 168 tab Ev Rd)as WordAt;rewrite Slot in WordAt;injection WordAt as <-.
exists hp,row;split;[exact Mx|split;[exact T|split;[exact H|split;[exact Max|]]]].
destruct Ready as(Base & Width & Wide & Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame x (set_locals ls(dec_clock x)) hp hp _ _ _ (table_lanes row)_ Contents ltac:(lia) Width eq_refl eq_refl eq_refl);reflexivity.
Qed.

Import QbfB Qai1 QaQ QaR QaJ QaD Qaw.
End QahH.

Module QatP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.
Inductive recovery_buffer:=signing_buffer|hash_buffer|point_buffer|address_buffer.
Definition buffer_key which:=strlit(match which with signing_buffer=>"buf"|hash_buffer=>"h"|point_buffer=>"pt"|address_buffer=>"addr" end).
Definition buffer_width which:N:=match which with signing_buffer=>128|hash_buffer=>32|point_buffer=>64|address_buffer=>24 end.
Definition alloc_binding(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Definition buffer_binding which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=buffer_key which)&&bool_decide(f=strlit "alloc")|_=>false end.
Definition use_buffer which(p:prog 64):=match p with
|StoreByte _ _=>match which with signing_buffer=>true|_=>false end
|Call _ f _|DecCall _ _ f _ _=>match which with
|signing_buffer=>existsb(fun n=>bool_decide(f=strlit n))["rlp_put_u256";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header"]
|hash_buffer=>bool_decide(f=strlit "keccak256")
|point_buffer=>bool_decide(f=strlit "secp256k1_recover")
|address_buffer=>bool_decide(f=strlit "memcpy") end
|_=>false end.
Definition buffer_tail which:=match List.find(buffer_binding which)(subs recovery_body)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition selected_allocation which:=DecCall(buffer_key which)One(strlit "alloc")[panLang.Const(n2w(buffer_width which))](buffer_tail which).
Example buffer_checks which:
inside_mark(buffer_binding which)(use_buffer which)recovery_body=true /\
filter(buffer_binding which)(subs recovery_body)=[selected_allocation which] /\
keeps_local(buffer_key which)(buffer_tail which)&&nobind(buffer_key which)(buffer_tail which)=true /\
use_buffer which(selected_allocation which)=false.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Example alloc_floor_checks:output_tail_floor_check recovery_body=true /\
forallb(excluded_entry alloc_binding Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem recovery_buffer_at_use {F} which (en u:state 64 F) q low:
code en=guest_table ->allocated_through low(globals en) ->
lreach recovery_body en q u ->use_buffer which q=true ->
exists buf,has_word u(buffer_key which)buf /\ low<=w2n buf /\ w2n buf+buffer_width which<=w2n heap_limit.
Proof.
intros C Floor Lex Use;destruct(buffer_checks which)as(Inside & Sites & Safe & Off).
destruct(lexical_enclosing_site _ _ _ _ _ _ Inside Lex Use)as(bind & pre & Mark & Visit & Tail).
assert(I:In bind(filter(buffer_binding which)(subs recovery_body)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[-> _]|(b & ls & rt & val & z & Entry & Run & _ & _ & Rest)];[change(use_buffer which(selected_allocation which)=true)in Use;congruence|].
destruct(observed_output_floor alloc_binding recovery_body en pre _ low (proj2 alloc_floor_checks) C (proj1 alloc_floor_checks)
Floor (lreach_reached _ _ _ _ Visit) eq_refl)as(hp & H & Low & Cap).
pose proof(lreach_code _ _ _ _ C Visit)as Cp.
destruct(entry_locals pre _ _ b ls rt _ _ _ [ValWord(n2w(buffer_width which))] Cp alloc_lookup_fields Entry eq_refl)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w(buffer_width which))val Cp eq_refl Run)as(base & V & Room & Limit & -> & _)end.
change(heap_ptr_at pre base)in V;unfold heap_ptr_at in V;rewrite H in V;injection V as <-.
exists hp;split;[unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Safe Rest);apply setv_here|].
specialize(Room Cap);assert(Fit:buffer_width which<dimword 64)by(destruct which;vm_compute;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.


Import QWB QjT QbG.
Theorem recovery_copy_older_word {F}(en u:state 64 F) q xs b ls rt cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en q u ->calls_here q(strlit "memcpy")xs ->
QJ.entry_call u(strlit "memcpy")xs b ls rt ->
table_writes_separate b(set_locals ls(dec_clock u))cell.
Proof.
intros C Floor Lex Here Entry.
assert(Use:use_buffer address_buffer q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(recovery_buffer_at_use address_buffer en u q _ C Floor Lex Use)as(dst & D & Low & Cap).
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "addr");Op asm.Add[Var Local(strlit "h");Const(n2w 12)];Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(lreach_code _ _ _ _ C Lex)as Cu.
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry Fn eq_refl eq_refl)as(w & -> & Ew & W).
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 2%nat _ _ Cu Entry Fn eq_refl eq_refl)as(n & _ & Ev & Nw).
change(has_word u(strlit "addr")w)in Ew;change(has_word u(strlit "addr")dst)in D.
unfold has_word in D,Ew;rewrite D in Ew;injection Ew as <-.
change(Some(ValWord(n2w 20))=Some(ValWord n))in Ev;injection Ev as <-.
apply(memcpy_separate_range _ dst 20 cell W Nw);[vm_compute;reflexivity| |now left].
change(w2n dst+24<=w2n heap_limit)in Cap;pose proof(w2n_lt heap_limit);lia.
Qed.
End QatP.

Module Qam3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.
Import Qiu QmK QG QcH Qap Qak Qie QbU Qjr QgV.
Definition authorization_observer(p:prog 64):=match p with
|Call _ f _=>bool_decide(f=strlit "keccak256")
|DecCall k _ f _ _=>bool_decide(f=strlit "keccak256")||(bool_decide(k=strlit "written")&&bool_decide(f=strlit "htab_new"))
|_=>false end.
Lemma authorization_early_exclusion:forallb(excluded_entry authorization_observer early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_writer_exclusion:forallb(excluded_entry authorization_observer QhL.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_authorization_observer {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site authorization_observer early_calls a=true ->authorization_observer p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ authorization_early_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem authorization_runtime_layout {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
authorization_observer p=true ->reached QG.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u) /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_authorization_observer first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_authorization_observer sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_authorization_observer sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
split;[|exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3)].
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ authorization_observer authorization_writer_exclusion Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.

Import QatP QjT QsM QeE QdD QaG Qa4 Qjw Qp8 Qm1 QaaT.
Definition recovery_hash_out(xs:list(exp 64)):=match nth_error xs 2 with
|Some(Var Local k)=>bool_decide(k=strlit "h")|_=>false end.
Example recovery_hash_output_check:forallb recovery_hash_out(allcalls(strlit "keccak256")recovery_body)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_hash_older_word {F}(start en u t:state 64 F) q xs b ls rt out cell:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->
lreach recovery_body en q u ->calls_here q(strlit "keccak256")xs ->
QJ.entry_call u(strlit "keccak256")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros M Base Root Floor Above Lex Here Entry Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce.
pose proof(lreach_code _ _ _ _ Ce Lex)as C.
assert(Use:use_buffer hash_buffer q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
assert(Mark:authorization_observer q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(recovery_buffer_at_use hash_buffer en u q _ Ce Floor Lex Use)as(dst & D & Low & Cap).
destruct(proj2(authorization_runtime_layout start u q M Base Mark
(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Lex))))as(St & Pad & Al & Ap & Sr & Pr).
pose proof(proj1(forallb_forall _ _) recovery_hash_output_check xs (allcalls_reach _ _ _ _ _ _ Lex Here))as Arg.
assert(Third:nth_error xs 2=Some(Var Local(strlit "h"))).
{ clear -Arg;unfold recovery_hash_out in Arg;destruct(nth_error xs 2)as[e|];try discriminate Arg;destruct e;try discriminate Arg.
lazymatch goal with |- Some(Var ?sc _)=_=>destruct sc end;try discriminate Arg;apply bool_decide_spec in Arg;congruence. }
pose proof Entry as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite C in Look;exfalso.
exact(evm_safe_callee_sound 6 _ QaaT.hash_avoids_evm_error _ _ _ _ Look (set_locals ls(dec_clock u)) t err C Run). }
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 2%nat _ _ C Entry k_decls eq_refl Third)as(w & -> & Ew & W).
change(has_word u(strlit "h")w)in Ew;change(has_word u(strlit "h")dst)in D.
unfold has_word in D,Ew;rewrite D in Ew;injection Ew as <-.
destruct(Q9z.entry3 u _ _ _ _ _ _ _ _ _ _ C k_decls Av Entry)as(ptr & nw & hash & _ & _ & Loc).
set(e:=set_locals ls(dec_clock u))in *.
assert(Nw:has_word e(strlit "n")(n2w(w2n nw)))by(unfold e;rewrite n2w_w2n,Loc;reflexivity).
change(w2n dst+32<=w2n heap_limit)in Cap.
refine(word_keccak256_preserves_frame e t sponge_state_address sponge_pad_address dst (w2n nw) rv C St Pad W Nw
(w2n_lt _) Al Ap ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to cell(memory u cell)) _ eq_refl).
unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros x Cell Over;change(x=cell)in Cell;subst x;lia.
Qed.
End Qam3.

Module QcPb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qay Qkx QaV QN QT QU QG QJ Qg9 QmS QsC QiV QtU QQ Qab Qaa Qan Qdb Qqy Qaqh Qvt Qa9 QaeX Qaq Qae Qaf.
Open Scope N_scope.
Definition product_body:=function_body guestFn_u256_mulmod.
Definition division_boundary(f:funname):=bool_decide(f=strlit "divmnu").
Definition product_helpers:=map strlit["u256_to_digits";"u256_mul_full";"u256_mod";"udivmod";"u256_divmod";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"mul64x64";"nlz32";"trap_with";"u256_lt";"u256_limb";"u256_is_zero";"u256_sub"].
Definition product_helper f:=existsb(fun k=>bool_decide(k=f))product_helpers.
Definition product_check:=fcheck division_boundary wreq1 spT product_helper statT.
Definition product_allowed f:=division_boundary f || product_helper f.
Definition product_excluded(p:prog 64):=match p with
|Store de _=>match ev_offset de with Some _=>true|_=>false end
|StoreByte _ _=>true
|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")
|_=>false end.
Example product_checked:
chk division_boundary wreq1 spT product_helper statT [] [] [] product_body=true /\
forallb product_check product_helpers=true /\ root_keeps product_body=true /\
excludes_site product_excluded product_allowed product_body=true /\
forallb(excluded_entry product_excluded product_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example product_division_route:route_root_ok product_body div_route dv_call Qvt.scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem product_division_lengths {F}(start en s:state 64 F) p xs:
mapped start ->reached QG.entry_call start product_body en ->okG scratchStart statT en ->
reached product_body en p s ->calls_here p(strlit "divmnu")xs ->
p=divide_call /\xs=division_args /\exists mm n,has_word s(strlit "mm")mm /\has_word s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros M Origin Rooms At Here.
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(proj1 Me)as C.
assert(Sel:dv_call p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[dv_call];apply bool_decide_spec;reflexivity).
pose proof(reached_selected dv_call _ _ _ _ C At Sel)as I.
assert(G:guest_sites dv_call product_body=[divide_call])by(exact(proj1 dv_sites_eq)).
rewrite G in I;destruct I as[<-|[]];split;[reflexivity|split;[destruct Here as[_ <-];reflexivity|]].
destruct(recover_route_at _ _ _ _ _ _ _ (proj1 div_route_ok)product_division_route C At)as(scan & R & Route).
destruct(arith_division_count true en scan C R)as(buf & k & _ & K & K16).
pose proof(arith_divisor_nonzero true start en scan(proj1 M)Origin R)as Nz.
refine(divmnu_site_lengths product_body en scan s k C (path_mapped _ _ _ _ Me R) R _ K K16 Nz Route).
intros ws W;pose proof(okG_reached scratchStart product_body en C ltac:(vm_compute;reflexivity)Rooms _ _ R (strlit "u256_ws")640 ws(or_introl eq_refl)W);
change scratchStart with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QcPb.

Module QdgM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import list.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QcPb QCa Qdb Qvt Qqy QU QN QT QJ Qg9 QmS Qtu Qkx QoW QxO QsC.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma division_word_stores {F}(s u:state 64 F) bd ls rt de dv dst v mm n:
code s=guest_table ->okG scratchStart statT s ->has_word s(strlit "mm")mm ->has_word s(strlit "n")n ->
1<=w2n n<=8 ->w2n n<=w2n mm ->w2n mm<=16 ->
(forall x span a,In(x,span)[(local_arg "q",128);(local_arg "r",64)] ->eval s x=Some(ValWord a) ->w2n a+span<=scratchStart) ->
QJ.entry_call s(strlit "divmnu")division_args bd ls rt ->
reached bd(set_locals ls(dec_clock s))(Store de dv)u ->ev_offset de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=scratchStart.
Proof.
intros Cs G Hmm Hn N18 Nm M16 Rooms En Rs K D V.
pose proof(entry_sok _ _ _ _ _ _ Cs En) as So.
destruct En as(vs & Args & L & Cl).
unfold division_args in Args;cbn [List.map Qvt.local_arg extra.OPT_MMAP eval] in Args.
unfold has_word in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q")) as[vq|] eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r")) as[vr|] eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u")) as[vu|] eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v")) as[vv|] eqn:Vv;[|discriminate Args].
injection Args as <-.
assert(Dd:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
rewrite Cs in L;destruct(point_dispatch _ _ _ _ Dd _ _ _ _ L) as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st) in * end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY |++ ZIP(MAP fst div_params,[vq;vr;vu;ValWord mm;vv;ValWord n]))x) by reflexivity.
assert(O:okH scratchStart dv_env e).
{ intros x c p0[Eq|[Eq|[]]] Lx;injection Eq as <- <-;rewrite Le in Lx;cbn [div_params List.map list.MAP list.ZIP] in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm)) by(rewrite Le;cbn [div_params List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n)) by(rewrite Le;cbn [div_params List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as <-;injection Lb as <-;exact Nm. }
exact(divmnu_call_stores e u scratchStart de dv dst v Cs ltac:(vm_compute;reflexivity) O Oi Rl So G Rs K D V).
Qed.
End QdgM.

Module QdgN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qlv QDg QmS Qg9 Qnq QhN QG Qly Qso Qav Qmg Qay Qbc QJ Qaf Qan QN QT QQ Qab Qae Qak.
Open Scope N_scope.
Local Opaque evaluate.
Definition product_site (p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_mulmod")|_=>false end.
Example product_after_setup:forallb(excluded_entry product_site fork_startup)(functions guestAst)=true /\
init_spine product_site fork_startup 14 main_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem product_site_static_rooms input ctxt s0 k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0)p s ->product_site p=true ->
okG scratchStart statT s.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.declaration_base _ _ _ D).
pose proof(declared_precompile_rooms _ _ D)as Init.
destruct(reach_first _ _ _ _ Site)as[(<- & <-)|(body & main & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & Time);unfold lookup_code in Lookup;
rewrite(proj1 M),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]end.
destruct product_after_setup as(Closed & Scan).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(skipped_init_spine product_site fork_startup 14 main_body main p s
Closed (proj1 M)Scan Mark Within)as(ready & Boot & At).
pose proof(returning_startup_installs_static_rooms main ready M Base Init Boot)as Rooms.
pose proof(mapped_preserved _ _ _ _ Boot (M:mapped main))as Ready.
exact(okG_reached (w2n heap_limit)post_fork ready (proj1 Ready)(proj2(proj2 portable_precompiles_after_startup)) Rooms p s At).
Qed.
End QdgN.

Module QdgO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qao QcPb QdgM QdgN Qg9 QsC QiV Qvt Qqy Q1d QmS Qay QG Qan QJ Qaf Qaa QQ Qab QN QT QU Q8t QbG Q2J Qkx Qr8 QFL Qav Qak.
Open Scope N_scope.
Local Opaque evaluate guest_table fcheck.
Theorem product_writes {F}(start en:state 64 F) addr:
mapped start ->reached QG.entry_call start product_body en ->okG scratchStart statT en ->
scratchStart<=w2n addr ->table_writes_separate product_body en addr.
Proof.
intros M Origin Rooms High.
pose proof(path_code _ _ (proj1 M) _ _ Origin)as C.
destruct product_checked as(Root & All & Stable & Ex & Cl).
assert(HG:forall p s,reached product_body en p s ->okG scratchStart statT s)by(exact(okG_reached scratchStart product_body en C Stable Rooms)).
assert(Fall:forall f,product_helper f=true ->product_check f=true).
{ intros f Good;unfold product_helper in Good;apply existsb_exists in Good as(k & K & Eq);
apply bool_decide_spec in Eq;subst k;exact((proj1(forallb_forall product_check product_helpers))All f K). }
assert(Empty:okH scratchStart [] en)by(intros x c a[]).
assert(Shapes:sok [] en)by(intros x sh G;discriminate G).
assert(Stop:forall p s,reached product_body en p s ->product_excluded p=false)by(intros;eapply excluded_reach;eassumption).
assert(Alloc:forall y sh args tl s,reached product_body en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s At;pose proof(Stop _ _ At)as Bad;discriminate Bad. }
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
apply writes_safe_separate;intros q u Visit;pose proof(Stop _ _ Visit)as No;destruct q;try exact Logic.I.
2:{ discriminate No. }
intros dst v Dest Value.
cbn[product_excluded]in No;destruct(ev_offset e)eqn:Off;[discriminate No|].
assert(Bound:w2n dst+8*LENGTH(flatten v)<=scratchStart).
{ destruct(reached_split division_boundary product_body en _ _ Visit)as[(b0 & u0 & A)|(b0 & u0 & p & st & f & xs & b & ls & rt & A & Here & W & Entry & Path)].
- exact(act_store division_boundary wreq1 spT product_helper statT scratchStart product_body en [] [] C Hd(N.le_refl _) Alloc Root HG Empty Shapes Fall b0 u0 _ _ u dst v A Off Dest Value).
- unfold division_boundary in W;apply bool_decide_spec in W;subst f.
pose proof(act_reached _ _ _ _ _ _ _ A)as At;pose proof(path_code _ _ C _ _ At)as Cs.
destruct(product_division_lengths start en st p xs M Origin Rooms At Here)as(-> & -> & mm & n & Hmm & Hn & N18 & Nm & M16).
destruct(act_wcall division_boundary wreq1 spT product_helper statT scratchStart product_body en [] [] C Hd(N.le_refl _) Alloc Root HG Empty Shapes Fall b0 u0 _ st _ _ A Here eq_refl)as(rs & Req & Ranges).
rewrite divmnu_req in Req;injection Req as <-.
exact(division_word_stores st u b ls rt _ _ dst v mm n Cs (HG _ _ At) Hmm Hn N18 Nm M16 Ranges Entry Path Off Dest Value). }
rewrite LENGTH_length in Bound;apply outside_misses;[lia|right;lia].
Qed.
Local Transparent guest_table.
Theorem initialized_product_writes input ctxt s0 k p st xs b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p st ->calls_here p(strlit "u256_mulmod")xs ->
QJ.entry_call st(strlit "u256_mulmod")xs b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros D start At Here Entry High.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Mark:product_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(product_site_static_rooms input ctxt s0 k p st D At Mark)as Rooms.
assert(Fn:FLOOKUP guest_table(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(product_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Entry as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M)_ _ At) Fn Look)as ->.
exact(product_writes start _ addr M (call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ (reached_root _ _)) Rooms High).
Qed.
End QdgO.

Module QdgP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaf Q1d Qaa Qan QN QT QU Qg9 QsC QiV QaAl QC1 Qay Qkx QJ QbG Quv QjT QaeX Qa9 QZ.
Open Scope N_scope.
Definition curve_names:=["alloc";"bit_length64";"bswap64";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"secp256k1_decompress_r";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_sub"].
Definition curve_helpers:=map strlit curve_names.
Definition in_curve f:=existsb(fun k=>bool_decide(k=f))curve_helpers.
Definition curve_boundary f:=bool_decide(f=strlit "u256_mulmod") || bool_decide(f=strlit "u256_to_be32").
Definition curve_req f (xs:list(exp 64)):=if bool_decide(f=strlit "u256_mulmod")then Some [] else wreq1 f xs.
Definition curve_spec f:=gspec f.
Definition curve_body:=function_body guestFn_secp256k1_recover.
Definition curve_check:=fcheck curve_boundary curve_req curve_spec in_curve [].
Definition curve_descendants:=curve_helpers++map strlit["u256_to_be32";"st_be32";"st_be64";"u256_mulmod";"u256_mul_full";"u256_to_digits";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"mul64x64";"nlz32";"u256_divmod";"u256_mod";"udivmod"].
Definition curve_allowed f:=existsb(fun k=>bool_decide(k=f))curve_descendants.
Definition ev_store(p:prog 64):=match p with Store de _=>match ev_offset de with Some _=>true|_=>false end|_=>false end.
Example curve_rooms_checked:
chk curve_boundary curve_req curve_spec in_curve [] [] [(strlit "out",64)] [] curve_body=true /\
forallb curve_check curve_helpers=true /\
excludes_site ev_store curve_allowed curve_body=true /\forallb(excluded_entry ev_store curve_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition curve_products {F}(en:state 64 F) addr:=forall p s xs b ls rt,
reached curve_body en p s ->calls_here p(strlit "u256_mulmod")xs ->QJ.entry_call s(strlit "u256_mulmod")xs b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Local Opaque fcheck guest_table guestAst.
Theorem curve_writes_above {F}(en:state 64 F) out addr:code en=guest_table ->
has_word en(strlit "out")out ->w2n out+64<=scratchStart ->scratchStart<=w2n addr ->
(forall y sh xs tl s,reached curve_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
curve_products en addr ->table_writes_separate curve_body en addr.
Proof.
intros C O Room High Alloc Mul;destruct curve_rooms_checked as(Root & All & Ex & Cl).
apply(checked_helper_writes curve_boundary curve_req curve_spec in_curve curve_body en [(strlit "out",64)] addr C Root).
- intros f Good. unfold in_curve in Good. apply existsb_exists in Good as(k & K & Eq). apply bool_decide_spec in Eq;subst k. exact((proj1(forallb_forall curve_check curve_helpers))All f K).
- intros x c p[Eq|[]]V;injection Eq as <- <-;unfold has_word in O;rewrite O in V;injection V as <-;exact Room.
- exact Alloc.
- intros de dv u At;pose proof(excluded_reach ev_store curve_allowed Cl _ _ _ _ C Ex At)as No;cbn[ev_store]in No;destruct(ev_offset de);[discriminate No|reflexivity].
- intros b0 u p s f xs b ls rt A Here W Enter (rs & Req & Ranges).
pose proof(act_reached _ _ _ _ _ _ _ A)as At;pose proof(path_code _ _ C _ _ At)as Cs.
apply orb_true_iff in W as[W|W];apply bool_decide_spec in W;subst f;[exact(Mul p s xs b ls rt At Here Enter)|].
destruct xs as[|a[|d[|extra tl]]];cbn[curve_req wreq1]in Req;try discriminate Req.
injection Req as <-.
assert(Fn:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(w & _ & Ew & _).
exact(u256_to_be32_writes s _ b ls rt addr Cs Enter d w eq_refl Ew(Ranges d 32 w(or_introl eq_refl)Ew) High).
- exact High.
Qed.
End QdgP.

Module Qavc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Definition no_byte p:=match p:prog 64 with StoreByte _ _=>false|_=>true end.
Lemma no_lex_byte {F}(en u:state 64 F)root de dv:lreach root en(StoreByte de dv)u ->forallb no_byte(subs root)=true ->False.
Proof. intros L Check;pose proof((proj1(forallb_forall _ _))Check _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad. Qed.
Ltac byte_next P L:=
let P' :=fresh "P" in let L':=fresh "L" in
lazymatch type of L with
|lreach(DecCall _ _ _ _ _) _ _ _=>destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & ? & ? & ? & ? & _ & _ & _ & P' & L')];[discriminate Bad|]
|lreach(Dec _ _ _ _) _ _ _=>destruct(tdecl _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & _ & P' & L')];[discriminate Bad|]
|lreach(Seq _ _) _ _ _=>destruct(tseq _ _ _ _ _ _ _ P L)as[[Bad _]|[Left|(? & _ & P' & L')]];
[discriminate Bad|exfalso;exact(no_lex_byte _ _ _ _ _ Left eq_refl)|]
end;clear P L;rename P' into P;rename L' into L.
Lemma list_header_value {F}(s z:state 64 F) xs b ls rt val:code s=guest_table ->
QJ.entry_call s(strlit "rlp_list_header_len")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
exists n,1<=n<=9 /\val=ValWord(n2w n).
Proof.
intros C E Run;pose proof(Qpl.entry_sok s _ xs b ls rt C E)as Sh.
destruct(Sh(strlit "payload_len")One ltac:(vm_compute;reflexivity))as(v & Lv & Sv).
destruct(shape_word _ Sv)as[len ->].
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
pose proof E as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(list_length_range (set_locals ls(dec_clock s)) z len val C Lv Run).
Qed.
Theorem initialized_authority_byte input ctxt s0 k en u de dv dst addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start ra_body en ->lreach ra_body en(StoreByte de dv)u ->
eval u de=Some(ValWord dst) ->scratchStart<=w2n addr ->addr<>byte_align dst.
Proof.
intros D start Origin L Dest High.
assert(C:code en=guest_table)by exact(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
pose proof(lreach_sub _ _ _ _ L)as Full.
pose proof(Qa9.lr0 ra_body en)as P.
unfold ra_body,function_body in L;cbn[guestFn_recover_authority body]in L.
match type of L with lreach ?bd _ _ _=>change(lreach ra_body en bd en)in P end.
do 11 byte_next P L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b & ls & rt & val & z & Entry & Alloc & Sh & Got & Tail)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(pre:=st)in * end.
pose proof(lreach_code _ _ _ _ C P)as Cp.
destruct(initialized_allocation_room input ctxt s0 k _ _ _ _ pre D(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ P)))
as(hp & Ptr & Low & Ceiling & Al).
destruct(entry_locals pre _ _ b ls rt _ _ _ [ValWord(n2w 128)] Cp alloc_lookup_fields Entry eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 128)val Cp eq_refl Alloc)
as(base & Hp & Room & Limit & -> & _)end.
change(heap_ptr_at pre base)in Hp;unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 128:word 64))with 128 in Room.
set(sbuf:=set_var(strlit "buf")_ _)in Got,Tail.
assert(Buf:has_word sbuf(strlit "buf")hp)by(unfold has_word;apply setv_here).
clear P L;rename Tail into L.
lazymatch type of L with lreach ?rest _ _ _=>pose proof(Qa9.lr0 rest sbuf)as P end.
repeat lazymatch type of L with
|lreach(DecCall _ _ (strlit "rlp_list_header_len") _ _) _ _ _=>fail
|_=>byte_next P L end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(hd & env & sh & v & last & E & Run & _ & Ph & Lh)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(prior:=st)in * end.
assert(B:has_word prior(strlit "buf")hp)by(unfold has_word;lazymatch type of P with lreach ?root ?e _ _=>rewrite(lreach_lkeep (strlit "buf")root e _ _ eq_refl P)end;exact Buf).
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ C Got) P)as Ch.
destruct(list_header_value prior last _ hd env sh v Ch E Run)as(n & Bound & ->).
set(after:=set_var(strlit "hl")_ _)in Ph,Lh.
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Lh)as[[Bad _]|(ptr & Eval & Ps & Rest)];[discriminate Bad|].
assert(Hb:has_word after(strlit "buf")hp)by(unfold has_word,after;rewrite cont_key by discriminate;exact B).
assert(Hn:has_word after(strlit "hl")(n2w n))by(unfold has_word;apply setv_here).
cbn[eval extra.OPT_MMAP]in Eval;rewrite Hb,Hn in Eval;cbn in Eval;injection Eval as <-.
lazymatch type of Rest with lreach _ ?st _ _=>set(at_start:=st)in * end.
lazymatch type of Rest with lreach ?root ?e _ _=>pose proof(lreach_lkeep(strlit "start")root e _ _ eq_refl Rest)as Keep end.
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs ra_body)))by(apply filter_In;split;[exact Full|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op Galette.cakeml.compiler.encoders.asm.asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as <- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Keep in Dest;unfold at_start in Dest;rewrite setv_here in Dest;cbn in Dest;injection Dest as <-.

intro Eq;subst addr.
match type of High with _<=w2n(byte_align ?x)=>pose proof(byte_align_le x)as Align end.
change(w2n heap_limit)with scratchStart in Limit.
change(dimword 64)with 18446744073709551616 in *.
change scratchStart with 2952790016 in *.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Add:w2n(hp+n2w 10)%w=w2n hp+10)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n(hp+n2w 10-n2w n)%w=w2n hp+10-n)by(rewrite sub_word by(rewrite Add,Nval;lia);rewrite Add,Nval;reflexivity).
assert(Bv:w2n(hp+n2w 10-n2w n-n2w 1)%w=w2n hp+10-n-1).
{ rewrite sub_word by(change(w2n(n2w 1:word 64))with 1;lia);rewrite A;reflexivity. }
replace (n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)in Align,High by reflexivity.
rewrite Bv in Align;lia.
Qed.
End Qavc.

Module Qcxh.
Import alist.
Import Qg9 Qbn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcy QU QN QT QL0 QLZ QGn Qes QwZ QbQ Qdv QdR.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma cursor_and_buffer {F} (s z t:state 64 F) buf p k:
has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->
evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->
has_word t(strlit "buf")buf /\has_word t(strlit "p")(p+n2w k)%w.
Proof.
intros B P A;split;[|exact(proj1(advance_by_width s z t p k P A))].
destruct(assignment_state _ _ _ _ A)as(v & _ & ->).
unfold has_word;rewrite setv_other,cont_key by discriminate;exact B.
Qed.

Lemma address_cursor {F} (s u t:state 64 F) buf p src:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->
w2n p+56<=dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[loc "p";src;panLang.Const(n2w 20)],s)=(None,u) ->
evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=21 /\has_word t(strlit "buf")buf /\has_word t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(width_call_result _ _ _ _ E)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word entry(strlit "n")(n2w 20))by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output entry z p (n2w 20) val C D N ltac:(change(20<=55);lia) Fit Run)as(k & Bound & -> & _).
exists k;split;[exact Bound|eapply cursor_and_buffer;eassumption].
Qed.

Lemma nonce_cursor {F} (s u t:state 64 F) buf p src:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->
w2n p+9<=dimword 64 ->
evaluate(width_call(strlit "rlp_encode_word")[loc "p";src],s)=(None,u) ->
evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=9 /\has_word t(strlit "buf")buf /\has_word t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(width_call_result _ _ _ _ E)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:Acc in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Acc as(_ & Rel);apply bool_decide_spec in Rel.
assert(Sh:shape_of sv=One)by(exact(eq_sym(rel_nth _ _ 1%nat _ _ Rel eq_refl eq_refl))).
destruct(shaped_one _ Sh)as(w & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")w)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z p w val C D W Fit Run)as(k & Bound & -> & _).
exists k;split;[exact Bound|eapply cursor_and_buffer;eassumption].
Qed.
End Qcxh.

Module Qaw8.

Import lemmas.
Import extra.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qavc QzM Qan QxA Qcxh Qa9 Qdv Qcy QL0 QLZ QU Qf3 QZ Qyd QdR QN QT Qab QQ QaeX Quv Q9z.
Import finite_map.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Ltac next_hash_seq P R Here result :=
let Left:=fresh "Left" in let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Left|(? & result & P' & R')]];
[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Impossible;exact Impossible|];
clear P R;rename P' into P;rename R' into R.

Theorem hash_payload_fields {F}(en u:state 64 F) q args:
code en=guest_table ->
(forall y sh xs tl s,lreach ra_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach ra_body en q u ->calls_here q(strlit "keccak256")args ->
(exists payload,has_word u(strlit "payload")payload /\w2n payload<=63) /\
(exists h,has_word u(strlit "hl")(n2w h) /\1<=h<=9).
Proof.
intros C HA R Here.
pose proof(Qa9.lr0 ra_body en)as P.
unfold ra_body,function_body in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach ra_body en bd en)in P end.
do 14 adv P R Here.
next_hash_seq P R Here Init.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes.
destruct(ra_rlp_cursor en _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_ & buf & p & off & B & Pc & Fit & Offset & Small).
pose proof(lreach_code _ _ _ _ C P)as Cb.
next_hash_seq P R Here CallB.
next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit.
destruct(address_cursor _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia) CallB AdvB)as(k & K & B1 & P1).
pose proof(lreach_code _ _ _ _ C P)as Cw.
next_hash_seq P R Here CallW.
next_hash_seq P R Here AdvW.
assert(S1:w2n(p+n2w k)%w=w2n p+k)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(nonce_cursor _ _ _ buf _ _ Cw B1 P1 ltac:(change(dimword 64)with 18446744073709551616;lia) CallW AdvW)as(j & J & B2 & P2).
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(payloadv & V & PP & RR)];[notsite Here|].
destruct(sub_inputs _ _ _ _ V)as(p2 & b10 & Ep & Eb & ->).
destruct(add_inputs _ _ _ _ Eb)as(bufv & ten & Ebuf & Eten & Sum);injection Sum as ->.
cbn[eval]in Ep,Ebuf,Eten;rewrite P2 in Ep;rewrite B2 in Ebuf;injection Ep as <-;injection Ebuf as <-;injection Eten as <-.
split.
2:{ destruct(tdec _ _ _ _ _ _ _ _ _ _ PP RR)as[(-> & _)|(hdr & hls & hrt & hv & hz & He & Hr & _ & HP & HR)];[notsite Here|].
destruct(list_header_value _ hz _ hdr hls hrt hv (lreach_code _ _ _ _ C PP) He Hr)as(h & Bound & ->).
exists h;split;[|exact Bound]. unfold has_word.
lazymatch type of HR with lreach ?root ?s _ _=>rewrite(lreach_lkeep(strlit "hl")root s _ _ eq_refl HR)end;apply cont_here. }
eexists;split.
- unfold has_word;lazymatch type of RR with lreach ?root ?s _ _=>rewrite(lreach_lkeep(strlit "payload")root s _ _ eq_refl RR)end;apply setv_here.
- assert(S2:w2n(p+n2w k+n2w j)%w=w2n(p+n2w k)%w+j)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B10:w2n(buf+n2w 10)%w=w2n buf+10)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
rewrite sub_word by lia;lia.
Qed.

Theorem authority_hash_length {F}(en u:state 64 F) q args a n out:
code en=guest_table ->
(forall y sh xs tl s,lreach ra_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach ra_body en q u ->calls_here q(strlit "keccak256")args ->
extra.OPT_MMAP(eval u)args=Some[ValWord a;ValWord n;ValWord out] ->w2n n<=73.
Proof.
intros C HA R Here Av.
destruct(hash_payload_fields en u q args C HA R Here)as[(pay & Pay & S) (h & Hl & H)].
pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I.
change(In args [[Op asm.Sub[loc "start";panLang.Const(n2w 1)];
Op asm.Add[loc "payload";loc "hl";panLang.Const(n2w 1)];loc "h"];
[loc "pt";panLang.Const(n2w 64);loc "h"]])in I.
destruct I as[<-|[<-|[]]];destruct(mmap3 _ _ _ _ _ _ _ Av)as(_ & Len & _).
- cbn[eval loc extra.OPT_MMAP]in Len;rewrite Pay,Hl in Len;injection Len as <-.
change(w2n(pay+(n2w h+(n2w 1+n2w 0)))%w<=73).
rewrite(proj1 WORD_ADD_0).
assert(B:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;
rewrite ?frame_slot_offset,?B;try lia;change(dimword 64)with 18446744073709551616;lia.
- cbn[eval]in Len;injection Len as <-;vm_compute;discriminate.
Qed.
End Qaw8.

Module Qb2f.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaw8 Qavc Qcxh QxA QzM Qan Qa9 Qdv QU Qf3 QZ Qyd QdR QN QT Quv Q9z.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition alloc_ceiling {F}(en:state 64 F):=forall y sh xs tl s,
lreach ra_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.

Ltac to_address C HA R Here P buf p off B Pc Fit Offset OffBound :=
lazymatch type of R with lreach ra_body ?en _ _=>pose proof(Qa9.lr0 ra_body en)as P end;
unfold ra_body,function_body in R;cbn[guestFn_recover_authority body]in R;
lazymatch type of R with lreach ?bd ?en _ _=>change(lreach ra_body en bd en)in P end;
do 14 adv P R Here;
let Init:=fresh in next_hash_seq P R Here Init;
let Bytes:=fresh in pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes;
destruct(ra_rlp_cursor _ _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_ & buf & p & off & B & Pc & Fit & Offset & Small).

Theorem nonce_destination {F}(en st:state 64 F) q xs dst nonce:
code en=guest_table ->alloc_ceiling en ->lreach ra_body en q st ->calls_here q(strlit "rlp_encode_word")xs ->
OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(lreach_code _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(address_cursor _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia) CallB AdvB)as(k & K & _ & P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Left|(after_run & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply lreach_plain2 in Left;destruct Left as(-> & ->);destruct Here as[_ <-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with has_word ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;
destruct(eval _ _)in Av;[injection Av as <- _|discriminate Av].
rewrite frame_slot_offset;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem header_destination {F}(en st:state 64 F) q xs dst payload:
code en=guest_table ->alloc_ceiling en ->lreach ra_body en q st ->calls_here q(strlit "rlp_encode_list_header")xs ->
OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord payload] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
lazymatch type of R with lreach ?root ?e _ _=>pose proof(Qa9.lr0 root e)as Loc end.
do 4 (let I:=fresh in next_hash_seq Loc R Here I).
destruct(tdecl _ _ _ _ _ _ _ _ _ Loc R)as[(-> & _)|(pay & _ & Pp & Rp)];[notsite Here|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pp Rp)as[(-> & _)|(hd & env & sh & hv & hz & Entry & Run & _ & Ph & Rh)];[notsite Here|].
destruct(list_header_value _ hz _ hd env sh hv (lreach_code _ _ _ _ (lreach_code _ _ _ _ C P) Pp) Entry Run)as(h & Bound & ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Rh)as[(-> & _)|(ptr & Value & Ps & Rest)];[notsite Here|].
lazymatch type of Ph with lreach ?root ?e _ ?prior=>assert(Bh:has_word prior(strlit "buf")buf)
by(unfold has_word;rewrite(lreach_lkeep(strlit "buf")root e _ _ eq_refl Ph);exact B)end.
destruct(sub_inputs _ _ _ _ Value)as(b10 & hword & E10 & Eh & ->).
destruct(add_inputs _ _ _ _ E10)as(bv & ten & Eb & Et & Sum);injection Sum as ->.
cbn[eval]in Eb,Et,Eh;rewrite Bh in Eb;rewrite cont_here in Eh;injection Eb as <-;injection Et as <-;injection Eh as <-.
destruct(tseq _ _ _ _ _ _ _ Ps Rest)as[(-> & _)|[Left|(after_run & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply lreach_plain2 in Left;destruct Left as(-> & ->);destruct Here as[_ <-].
cbn[OPT_MMAP eval]in Av;rewrite setv_here in Av;destruct(FLOOKUP _ _)in Av;[injection Av as <- _|discriminate Av].
change scratchStart with 2952790016 in Fit|-*.
assert(HeaderWidth:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(BufferOffset:w2n(buf+n2w 10)%w=w2n buf+10)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
rewrite sub_word by lia;lia.
Qed.
End Qb2f.

Module Qaye.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdgO QdgP Qaw8 Qb2f QG QFL QN QT QJ Qaf Qaa Qan Qae Qa9 QxA QzM QdR Qdv QU Qr8 QjT QbG Qat.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem recovery_point_output {F}(en st:state 64 F) q xs b ls rt:
code en=guest_table ->alloc_ceiling en ->lreach ra_body en q st ->
calls_here q(strlit "secp256k1_recover")xs ->QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->
b=curve_body /\exists out,has_word(set_locals ls(dec_clock st))(strlit "out")out /\w2n out+64<=scratchStart.
Proof.
intros C HA R Here Entry;pose proof(lreach_code _ _ _ _ C R)as Cs.
pose proof(Qa9.lr0 ra_body en)as P.
unfold ra_body,function_body in R;cbn[guestFn_recover_authority body]in R.
lazymatch type of R with lreach ?bd _ _ _=>change(lreach ra_body en bd en)in P end.
repeat lazymatch type of R with
|lreach(DecCall(strlit "pt") _ _ _ _) _ _ _=>fail
|lreach(Seq _ _) _ _ _=>let E:=fresh in next_hash_seq P R Here E
|_=>adv P R Here end.
destruct(HA _ _ _ _ _ P)as(hp & Ptr & Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(ba & la & ra & av & az & Ea & Alloc & _ & P1 & R1)];[notsite Here|].
pose proof(lreach_code _ _ _ _ C P)as Ca.
destruct(entry_locals _ _ _ ba la ra _ _ _ [ValWord(n2w 64)] Ca alloc_lookup_fields Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(heap_alloc_return s0 az (n2w 64) av Ca
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base & Hp & Room & Limit & -> & _)end.
change(w2n heap_limit)with scratchStart in Room,Limit;
lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 64:word 64))with 64 in Room.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & ->)|(bb & lb & rb & vb & zb & _ & _ & _ & _ & Rest)].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Rest Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_ <-].
assert(Fn:FLOOKUP guest_table(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(curve_body,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument _ _ _ b ls rt _ _ _ 4%nat _ _ Cs Entry Fn eq_refl eq_refl)as(out & -> & E & Out).
cbn[eval]in E;rewrite cont_here in E;injection E as <-;split;[reflexivity|exists hp;split;[exact Out|lia]].
Qed.
Theorem initialized_curve_writes input ctxt s0 k en st p xs b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start ra_body en ->code en=guest_table ->alloc_ceiling en ->
lreach ra_body en p st ->calls_here p(strlit "secp256k1_recover")xs ->
QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->
scratchStart<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C HA Lex Here Entry High.
destruct(recovery_point_output en st p xs b ls rt C HA Lex Here Entry)as(-> & out & O & Room).
refine(curve_writes_above _ out addr _ O Room High _ _).
- exact(lreach_code _ _ _ _ C Lex).
- intros y sh args tl u Alloc.
pose proof(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ Alloc)as Site.
destruct(initialized_allocation_room input ctxt s0 k _ _ _ _ u D Site)as(hp & Ptr & _ & Low & _);exists hp;auto.
- intros mp ms mx mb ml mr Within Call Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))as At.
exact(initialized_product_writes input ctxt s0 k mp ms mx mb ml mr addr D
(call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ Within) Call Enter High).
Qed.
End Qaye.

Module QdgQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qao Qcy Qux QN QT QU Q7C Q8t QbG Qdb QzM QxA Qa9 QkV Qyd Qan QJ Qdv QdR Qf3 QQ QPM.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma scalar_store {F}(en st:state 64 F) out de dv d:
code en=guest_table ->has_word en(strlit "out")out ->lreach scalar_bytes en(StoreByte de dv)st ->
eval st de=Some(ValWord d) ->w2n out+32<=dimword 64 ->w2n d<w2n out+32.
Proof.
intros C O L Dest Fit.
assert(Os:has_word st(strlit "out")out)by(unfold has_word;rewrite(lreach_lkeep(strlit "out")scalar_bytes en _ _ eq_refl L);exact O).
pose proof(Qa9.lr0 scalar_bytes en)as P.
unfold scalar_bytes,function_body in L;cbn[guestFn_u256_to_be_min body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b & ls & rt & val & z & Entry & Run & _ & P1 & R1)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(u256_byte_length_bound (set_locals ls(dec_clock en)) z val C Run)as(n & -> & Small).
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[[Bad _]|(i0 & _ & P2 & R2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ P2 R2)as[[Bad _]|[Left|(w & _ & _ & Right)]];[discriminate Bad| |].
2:{ pose proof(Qdb.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_while_inv _ _ _ _ _ Left)as(head & Wi & [[Bad _]|(g & G & Nz & _ & Body)]);[discriminate Bad|].
assert(Ln:has_word head(strlit "len")n).
{ unfold has_word;rewrite(witer_keeps _ scalar_iteration _ _ (strlit "len") eq_refl Wi);rewrite setv_other by discriminate;apply cont_here. }
cbn[eval]in G;rewrite Ln in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[idx]| |]|]eqn:I in G;try discriminate G.
injection G as <-;cbn[asm.word_cmp]in Nz;destruct(word_lo idx n)eqn:Less;[|contradiction Nz;reflexivity].
apply WORD_LO in Less.
lazymatch type of Body with lreach ?p ?s _ _=>pose proof(Qa9.lr0 p s)as B end.
destruct(tdecl _ _ _ _ _ _ _ _ _ B Body)as[[Bad _]|(pos & _ & B1 & L1)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ B1 L1)as[[Bad _]|(hd & env & sh & v & last & _ & _ & _ & B2 & L2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ B2 L2)as[[Bad _]|[Leaf|(s3 & _ & _ & Right)]];[discriminate Bad| |].
2:{ pose proof(Qdb.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_first _ _ _ _ Leaf)as[(Eq & ->)|(p & s & Edge & _)];[injection Eq as -> ->|inversion Edge].
destruct(add_inputs _ _ _ _ Dest)as(a & j & Ea & Ej & Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Os in Ea;injection Ea as <-;rewrite cont_key,setv_other in Ej by discriminate;
change(FLOOKUP(locals head)(strlit "i")=Some(ValWord j))in Ej;rewrite I in Ej;injection Ej as <-.
rewrite wadd;lia.
Qed.
Theorem scalar_writes {F}(en:state 64 F) out addr:
code en=guest_table ->has_word en(strlit "out")out ->w2n out+32<=w2n addr ->table_writes_separate scalar_bytes en addr.
Proof.
intros C O After;apply writes_safe_separate;intros q st Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs scalar_bytes)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ (Qdb.lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+ intros d Dest;pose proof(scalar_store en st out _ _ d C O L Dest ltac:(pose proof(w2n_lt addr);lia)).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n d/8*8)in Eq;lia.
- assert(Check:forallb(checked_writer_sites(fun _=>false)(fun _ _=>true) 5 p)(callees scalar_bytes)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check f(calls_callees _ _ _ _ (Qdb.lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) scalar_bytes en addr C ltac:(intros;discriminate)
5 p s f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QdgQ.

Module QdgR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QGn Q8t QaZ QZ QbG QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma short_header_writes {F}(en:state 64 F) dst len addr:
has_word en(strlit "dst")dst ->has_word en(strlit "n")len ->w2n len<=55 ->
w2n dst<w2n addr ->all_writes_safe addr(function_body guestFn_rlp_write_header)en.
Proof.
intros D Len Small After.
unfold function_body;cbn[guestFn_rlp_write_header body];apply safe_write_seq.
- apply safe_write_if.
+ apply safe_write_seq.
* apply safe_simple_write;[|intros q t Step;inversion Step].
intros actual Dest;cbn[eval]in Dest;rewrite D in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;
change(w2n addr=w2n dst/8*8)in Eq;lia.
* intros;apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
+ apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- intros u E;exfalso.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55 <? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(seq_done _ _ _ _ E)as(z & _ & Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
Qed.
End QdgR.

Module Qawm.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdb Qcy QGn QdgR QN QT QU QJ Qan Qa9 Qdv Qf3 QzM QdR QZ Q9z QbG Q8t QrI Q7C QaeX.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma bytes_header_entry {F}(s:state 64 F) dst len b ls rt:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
entry_call s(strlit "rlp_write_header")[loc "dst";panLang.Const(n2w 128);loc "n"] b ls rt ->
b=function_body guestFn_rlp_write_header /\has_word(set_locals ls(dec_clock s))(strlit "dst")dst /\
has_word(set_locals ls(dec_clock s))(strlit "n")len.
Proof.
intros C D N Entry.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
destruct(entry_locals s _ _ b ls rt _ _ _ [ValWord dst;ValWord(n2w 128);ValWord len] C Fn Entry
ltac:(cbn[OPT_MMAP eval loc];rewrite D,N;reflexivity))as(-> & ->).
split;[reflexivity|split];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Theorem short_bytes_writes {F}(en:state 64 F) dst len addr:
code en=guest_table ->has_word en(strlit "dst")dst ->has_word en(strlit "n")len ->
w2n len<=55 ->w2n dst+1+w2n len<=w2n addr ->table_writes_separate encode_bytes en addr.
Proof.
intros C D N Small Room.
assert(Keep:forall p s,lreach encode_bytes en p s ->
has_word s(strlit "dst")dst /\has_word s(strlit "n")len).
{ intros p s R;split;unfold has_word;[rewrite(lreach_lkeep(strlit "dst")encode_bytes en p s eq_refl R);exact D|
rewrite(lreach_lkeep(strlit "n")encode_bytes en p s eq_refl R);exact N]. }
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- pose proof(lreach_sub _ _ _ _ L)as Sub;destruct q;try exact Logic.I.
+ assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs encode_bytes)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ Sub)as Bad;discriminate Bad.
+ assert(I:In(StoreByte e e0)(filter(fun x=>match x with StoreByte _ _=>true|_=>false end)(subs encode_bytes)))
by(apply filter_In;auto).
change(In(StoreByte e e0)[StoreByte(loc "dst")(loc "b")])in I;destruct I as[Eq|[]];injection Eq as <- <-.
intros d E;cbn[eval loc]in E;rewrite(proj1(Keep _ _ L))in E;injection E as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
- pose proof(Qa9.lr0 encode_bytes en)as P.
unfold encode_bytes,function_body in Lex;cbn[guestFn_rlp_encode_bytes body]in Lex.
destruct(tseq _ _ _ _ _ _ _ P Lex)as[(-> & _)|[Left|(m & _ & Pm & Rm)]];[notsite Here| |].
{ pose proof(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Left)Here)as Bad;exact(False_ind _ Bad). }
destruct(Keep _ _ Pm)as(Dm & Nm);pose proof(lreach_code _ _ _ _ C Pm)as Cm.
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pm Rm)as[(-> & ->)|(hd & env & sh & v & z & He & Run & _ & Pb & Rb)].
+ destruct Here as[<- <-];destruct(bytes_header_entry m dst len b ls rt Cm Dm Nm Entry)as(-> & Db & Nb).
exact(short_header_writes _ dst len addr Db Nb Small ltac:(lia) _ _ Path).
+ destruct(bytes_header_entry m dst len hd env sh Cm Dm Nm He)as(-> & Dh & Nh).
destruct(short_header_output _ z dst len v Dh Nh Small Run)as(-> & _).
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Left|(w & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Right)Here)as Bad;exact(False_ind _ Bad). }
apply lreach_plain2 in Left;destruct Left as(-> & ->);destruct Here as[<- <-].
pose proof Entry as(vs & Av & _).
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
destruct(Q9z.entry3 _ _ _ _ _ _ _ vs b ls rt (lreach_code _ _ _ _ C Pb) Fn Av Entry)as(d & src & n & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ad & _ & An).
destruct(add_inputs _ _ _ _ Ad)as(a & h & Ea & Eh & Sum);injection Sum as ->.
cbn[eval]in Ea,Eh,An;rewrite cont_key in Ea,An by discriminate;rewrite Dm in Ea;rewrite Nm in An;rewrite cont_here in Eh;injection Ea as <-;injection An as <-;injection Eh as <-.
lazymatch type of Path with reached _ ?s0 _ _=>set(copy:=s0)in * end.
assert(Dc:has_word copy(strlit "dst")(dst+n2w 1)%w)by(unfold copy,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:has_word copy(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;unfold copy,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(w2n_lt addr)as Limit.
pose proof(memcpy_reached_writes copy _ (w2n len) addr Dc Nc ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(rewrite frame_slot_offset by lia;lia))as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End Qawm.

Module QaxU.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QxA QdgQ Qawm QGn Qux QjT Qcy QN QT QU Q7C Q8t QbG Qdb QzM Qa9 Qan QJ Qdv QdR Qae Qat Qao QPM Q9z.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition put_body:=function_body guestFn_rlp_put_u256.
Definition put_allocations {F}(en:state 64 F):=forall y sh xs tl s,lreach put_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma put_children {F}(en st:state 64 F) dst addr q f xs b ls rt:
code en=guest_table ->has_word en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->
put_allocations en ->lreach put_body en q st ->calls_here q f xs ->QJ.entry_call st f xs b ls rt ->
(f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes") -> table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C D Fit High HA L Here Enter Kind.
pose proof(lreach_code _ _ _ _ C L)as Cs.
assert(Ds:has_word st(strlit "dst")dst)by(unfold has_word;rewrite(lreach_lkeep(strlit "dst")put_body en _ _ eq_refl L);exact D).
pose proof(Qa9.lr0 put_body en)as P.
unfold put_body,function_body in L;cbn[guestFn_rlp_put_u256 body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[(-> & _)|(bm & lm & rm & mv & mz & _ & _ & _ & P1 & R1)];
[destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
destruct(HA _ _ _ _ _ P1)as(hp & Ptr & Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & _)|(ba & la & ra & av & az & Ea & Alloc & _ & P2 & R2)];
[destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
pose proof(lreach_code _ _ _ _ C P1)as Ca.
destruct(entry_locals _ _ _ ba la ra _ _ _ [ValWord(n2w 32)] Ca alloc_lookup_fields Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(heap_alloc_return s0 az (n2w 32) av Ca
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base & Hp & Room & Limit & -> & _)end.
change(w2n heap_limit)with scratchStart in Room,Limit;
lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 32:word 64))with 32 in Room.
assert(Fn:FLOOKUP guest_table(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(scalar_bytes,One)))by(vm_compute;reflexivity).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & ->)|(bt & lt0 & rt0 & nv & nz & Et & Run & _ & P3 & R3)].
- destruct Here as[<- <-];destruct(checked_scalar_call_argument _ _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(out & -> & E & Out).
cbn[eval]in E;rewrite cont_here in E;injection E as <-.
apply(scalar_writes _ hp addr);[exact Cs|exact Out|lia].
- pose proof(lreach_code _ _ _ _ C P2)as Ct;pose proof Et as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ct Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s0)=_=>destruct(tobe_ret s0 nz nv Ct Run)as(n & -> & Small)end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> & ->)|(bb & lb & rb & vb & zb & _ & _ & _ & _ & Rest)].
2:{ pose proof(calls_callees _ _ _ _ (Qdb.lreach_sub _ _ _ _ Rest) Here)as Bad;destruct Kind as[->| ->];cbn in Bad;destruct Bad as[Bad|[]];discriminate Bad. }
destruct Here as[<- <-];pose proof Enter as(vs2 & Av2 & _).
assert(Fb:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
destruct(Q9z.entry3 _ _ _ _ _ _ _ vs2 b ls rt Cs Fb Av2 Enter)as(d & src & k & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av2)as(Ed & _ & Ek).
cbn[eval]in Ed,Ek;rewrite Ds in Ed;rewrite cont_here in Ek;injection Ed as <-;injection Ek as <-.
apply(short_bytes_writes _ dst n addr);[exact Cs| | |lia|lia];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem put_writes {F}(en:state 64 F) dst addr:code en=guest_table ->has_word en(strlit "dst")dst ->
w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->put_allocations en ->table_writes_separate put_body en addr.
Proof.
intros C D Fit High HA;apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- assert(Check:forallb(fun x=>match x with Store _ _|StoreByte _ _=>false|_=>true end)(subs put_body)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ (Qdb.lreach_sub _ _ _ _ L))as Ok;destruct q;try exact Logic.I;discriminate Ok.
- assert(Check:forallb(fun f=>bool_decide(f=strlit "u256_to_be_min") || bool_decide(f=strlit "rlp_encode_bytes") ||
checked_writer_sites(fun _=>false)(fun _ _=>true) 6 p f)(callees put_body)=true)by(vm_compute;reflexivity).
pose proof((proj1(forallb_forall _ _))Check f(calls_callees _ _ _ _ (Qdb.lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:table_writes_separate b(set_locals ls(dec_clock s))addr).
{ destruct Mark as[Kind|Read].
- apply(put_children en s dst addr p f xs b ls rt C D Fit High HA Lex Here Entry);destruct Kind as[K|K];apply bool_decide_spec in K;auto.
- exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) put_body en addr C ltac:(intros;discriminate)
6 p s f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QaxU.

Module QdgS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QacJ Q8t QJ Qbc QU QT QN QaZ Qut QbQ QGC Qdv Qf3 QZ QbG Qyd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Ltac plain:=apply safe_simple_write;[exact Logic.I|intros child child_state Edge0;inversion Edge0].

Lemma iteration_writes {F}(s:state 64 F) dst i size addr:
has_word s(strlit "dst")dst ->has_word s be_cursor i ->0<w2n i<=size ->
w2n dst+size<=w2n addr ->all_writes_safe addr be_iteration s.
Proof.
intros D I Range After;apply safe_write_seq;[plain|];intros mid Down.
destruct(assignment_state _ _ _ _ Down)as(v & V & ->).
cbn[eval OPT_MMAP]in V;rewrite I in V;injection V as <-.
apply safe_write_seq;[|intros;plain].
apply safe_simple_write;[|intros child child_state Edge0;inversion Edge0];intros d E.
destruct(add_inputs _ _ _ _ E)as(a & j & Ea & Ej & Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite setv_other in Ea by discriminate;rewrite D in Ea;rewrite setv_here in Ej;injection Ea as <-;injection Ej as <-.
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite sub_word;change(w2n(n2w 1:word 64))with 1;lia).
assert(B:w2n(dst+(i-n2w 1))%w<w2n addr)by(rewrite wadd;pose proof(w2n_lt addr);lia).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;
change(w2n addr=w2n(dst+(i-n2w 1))%w/8*8)in Eq;lia.
Qed.

Lemma loop_writes {F} dst size addr:
w2n dst+size<=w2n addr ->forall (s:state 64 F) i,
has_word s(strlit "dst")dst ->has_word s be_cursor i ->w2n i<=size ->
all_writes_safe addr(While(positive_guard be_cursor)be_iteration)s.
Proof.
intros After s i;remember(w2n i)as rank eqn:Rank;revert s i Rank.
induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s i -> D I Bound q t At;destruct(reach_first _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
assert(Go:forall w,eval s(positive_guard be_cursor)=Some(ValWord w) ->w<>n2w 0 ->0<w2n i).
{ intros w G NZ;destruct(positive_guard_word _ _ _ G NZ)as(j & J & Pos);unfold has_word in J;rewrite I in J;injection J as <-;exact Pos. }
inversion Edge;subst.
- exact(iteration_writes (dec_clock s) dst i size addr D I (conj (Go _ ltac:(eassumption) ltac:(eassumption)) Bound) After _ _ More).
- assert(Pos:0<w2n i)by(eapply Go;eassumption).
match goal with Run:evaluate(be_iteration,dec_clock s)=(?r,?mid),Allowed:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(be_iteration,dec_clock s)=(None,mid))by(destruct Allowed as[->| ->];[exact Run|pose proof(byte_assign_exit be_iteration eq_refl _ _ _ Run);contradiction])end.
destruct(be_iteration_range (dec_clock s) u dst i size D I (conj Pos Bound) ltac:(pose proof(w2n_lt addr);lia) Done)as(Du & Iu & _).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite sub_word;change(w2n(n2w 1:word 64))with 1;lia).
exact(IH (w2n(i-n2w 1)%w) ltac:(rewrite Pred;lia) _ _ eq_refl Du Iu ltac:(lia) _ _ More).
Qed.

Theorem be_writes {F}(s:state 64 F) dst len addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n dst+w2n len<=w2n addr ->
all_writes_safe addr(function_body guestFn_rlp_put_be)s.
Proof.
intros D N After q t At;destruct(reach_first _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
unfold function_body in Edge;cbn[guestFn_rlp_put_be body]in Edge;inversion Edge;subst.
match goal with V:eval s _=Some _ |- _=>cbn[eval]in V;rewrite N in V;injection V as <- end.
lazymatch type of More with reached (Seq ?l ?r) ?st _ _=>refine(safe_write_seq addr l r st _ _ q t More)end.
apply(loop_writes dst (w2n len) addr After _ len);[unfold has_word;rewrite setv_other by discriminate;exact D|apply setv_here|lia].
intros;plain.
Qed.
End QdgS.

Module QdgT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qcy QdgS Qes QacJ QwZ Q8t QJ Qbc QN QT QU QZ Qdv QaZ QbG Q9z QdR Qc9 QPM Qan.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Ltac plain_leaf:=apply safe_simple_write;[exact Logic.I|intros edge_p edge_s edge;inversion edge].

Lemma prefix_byte_writes {F}(s:state 64 F) dst addr val:
has_word s(strlit "dst")dst ->w2n dst<w2n addr ->all_writes_safe addr(StoreByte(loc "dst")val)s.
Proof.
intros D After;apply safe_simple_write;[|intros q t Edge;inversion Edge].
intros d E;cbn[eval loc]in E;rewrite D in E;injection E as <-;intro Eq;apply(f_equal w2n)in Eq;
unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
Qed.
Lemma guard_writes {F}(s:state 64 F) dst addr guard v tail:
has_word s(strlit "dst")dst ->w2n dst<w2n addr ->all_writes_safe addr tail s ->
all_writes_safe addr(Seq(If guard(Seq(StoreByte(loc "dst")v)(panLang.Return(panLang.Const(n2w 1))))Skip)tail)s.
Proof.
intros D After Rest;apply safe_write_seq.
- apply safe_write_if;[apply safe_write_seq;[exact(prefix_byte_writes s dst addr v D After)|intros;plain_leaf]|plain_leaf].
- intros u E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;
destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _).
+ destruct(seq_done _ _ _ _ E)as(z & _ & Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
+ rewrite evaluate_eqn in E;injection E as <-;exact Rest.
Qed.
Lemma sized_payload_writes {F} prefix key (s:state 64 F) dst len addr:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "ll")(n2w len) ->
len<=8 ->w2n dst+9<=w2n addr ->all_writes_safe addr(sized_be_payload prefix key)s.
Proof.
intros C D Ll Bound After;apply safe_write_seq;[apply(prefix_byte_writes _ dst _ _ D);lia|].
intros u Write;pose proof(store_byte_locals _ _ _ _ Write)as Lu.
assert(Du:has_word u(strlit "dst")dst)by(unfold has_word;rewrite Lu;exact D).
assert(Lu':has_word u(strlit "ll")(n2w len))by(unfold has_word;rewrite Lu;exact Ll).
apply safe_write_seq;[|intros;plain_leaf].
intros q t At;destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & state0 & Edge & More)];[exact Logic.I|].
unfold put_be_field in Edge;inversion Edge;subst.
match goal with Entry:entry_call u _ _ _ _ _ |- _=>pose proof Entry as(vs & Av & _);
assert(Fn:FLOOKUP guest_table(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(function_body guestFn_rlp_put_be,One)))by(vm_compute;reflexivity);
destruct(Q9z.entry3 u _ _ _ _ _ _ vs _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Write) C) Fn Av Entry)as(d & v & n & -> & -> & ->)end.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed & _ & En);rewrite(increment_eval _ _ _ _ Du)in Ed;injection Ed as <-.
change(eval u(loc "ll")=Some(ValWord(n2w len)))in Lu';rewrite Lu' in En;injection En as <-.
lazymatch type of More with reached _ ?s0 _ _=>set(en:=s0)in * end.
refine(be_writes en (dst+n2w 1)%w (n2w len) addr _ _ _ _ _ More).
- unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- pose proof(w2n_lt addr);rewrite frame_slot_offset by lia;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.

Lemma measured_writes {F} prefix key (s:state 64 F) dst w addr:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s key w ->w2n dst+9<=w2n addr ->
all_writes_safe addr(measured_be_payload prefix key)s.
Proof.
intros C D W After q t At;destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & state0 & Edge & More)];[exact Logic.I|].
unfold measured_be_payload in Edge;inversion Edge;subst.
- match goal with Entry:entry_call s _ _ ?pc ?ls ?rt |- _=>
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true)
(measured_be_payload prefix key) s addr C ltac:(intros;discriminate) 2
(measured_be_payload prefix key) s _ _ pc ls rt (reached_root _ _)(conj eq_refl eq_refl) eq_refl Entry)as Safe end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 Safe _ _ _ d v More)|exact(fun d=>proj2 Safe _ _ _ d More)].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call s _ _ ?pc ?ls ?rt, Run:evaluate(?pc,_)=(Some(panSem.Return ?v),?z) |- _=>
destruct(entry_locals s _ _ pc ls rt _ _ _ [ValWord w] C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite W;reflexivity))as(-> & ->);
lazymatch type of Run with evaluate(_,?en)=_=>destruct(rlp_be_length_result en z w v
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Run)as(n & -> & Small)end;
assert(Cz:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C) end.
lazymatch type of More with reached _ ?st _ _=>refine(sized_payload_writes prefix key st dst n addr Cz _ _ Small After q t More)end.
+ unfold has_word;rewrite cont_key by discriminate;exact D.
+ unfold has_word;apply cont_here.
Qed.
Theorem word_writes {F}(en:state 64 F) dst w addr:
code en=guest_table ->has_word en(strlit "dst")dst ->has_word en(strlit "w")w ->w2n dst+9<=w2n addr ->
table_writes_separate word_encoder en addr.
Proof.
intros C D W After;apply writes_safe_separate;do 2 (apply(guard_writes en dst addr);[exact D|lia|]).
exact(measured_writes (Op asm.Add[panLang.Const(n2w 128);loc "ll"])(strlit "w") en dst w addr C D W After).
Qed.
Theorem header_writes {F}(en:state 64 F) dst n addr:
code en=guest_table ->has_word en(strlit "dst")dst ->has_word en(strlit "n")n ->w2n dst+9<=w2n addr ->
table_writes_separate(function_body guestFn_rlp_write_header)en addr.
Proof.
intros C D N After;apply writes_safe_separate;apply(guard_writes en dst addr);[exact D|lia|].
exact(measured_writes (Op asm.Add[loc "base";panLang.Const(n2w 55);loc "ll"])(strlit "n") en dst n addr C D N After).
Qed.
End QdgT.

Module Qawn.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QdgT Qb2f QwZ QxA Qa9 Qan QJ Qbc Q8t QbG Quv QdR QU QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Ltac param_word:=unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.

Lemma list_header_writes {F}(en:state 64 F) dst n addr:
code en=guest_table ->has_word en(strlit "dst")dst ->has_word en(strlit "payload_len")n ->
w2n dst+9<=w2n addr ->table_writes_separate(function_body guestFn_rlp_encode_list_header)en addr.
Proof.
intros C D N Room;apply writes_safe_separate;intros q t At.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & x & Edge & More)];[exact Logic.I|].
unfold function_body in Edge;cbn[guestFn_rlp_encode_list_header panLang.body]in Edge;inversion Edge;subst.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call en _ _ ?pc ?ls ?rt |- _=>destruct(entry_locals en _ _ pc ls rt _ _ _
[ValWord dst;ValWord(n2w 192);ValWord n] C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite D,N;reflexivity))as(-> & ->)end.
lazymatch type of More with reached _ ?s0 _ _=>pose proof(header_writes s0 dst n addr C ltac:(param_word) ltac:(param_word) Room)as S end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v More)|exact(fun d=>proj2 S _ _ _ d More)].
Qed.
Theorem recovery_measured_writes {F}(en st:state 64 F) p f xs b ls rt addr:
code en=guest_table ->alloc_ceiling en ->lreach ra_body en p st ->calls_here p f xs ->
QJ.entry_call st f xs b ls rt ->(f=strlit "rlp_encode_word" \/f=strlit "rlp_encode_list_header") ->
scratchStart<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C HA Lex Here Entry Kind High;pose proof(lreach_code _ _ _ _ C Lex)as Cs;pose proof Entry as(vs & Av & _).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One)))by(vm_compute;reflexivity).
destruct(Quv.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst & w & -> & -> & ->).
pose proof(nonce_destination en st p xs dst w C HA Lex Here Av).
apply(word_writes _ dst w addr);[exact Cs|param_word|param_word|lia].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(Quv.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst & n & -> & -> & ->).
pose proof(header_destination en st p xs dst n C HA Lex Here Av).
apply(list_header_writes _ dst n addr);[exact Cs|param_word|param_word|lia].
Qed.
End Qawn.

Module Q5R.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.

Import alist.

Import Qaye Qr8 QaxU QjT Qawn Qawm QGn Qavc Qaw8 Qavb Qaxw Qat4 Qark.
Example recovery_calls_checked:forall p,forallb(fun f=>
bool_decide(f=strlit "secp256k1_recover") || bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") || bool_decide(f=strlit "rlp_encode_list_header")) || bool_decide(f=strlit "rlp_encode_bytes") || bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "memcpy") ||
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)(callees ra_body)=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Lemma recovery_address_writes {F}(en st:state 64 F) p xs b ls rt addr:
code en=guest_table ->lreach ra_body en p st ->calls_here p(strlit "rlp_encode_bytes")xs ->
QJ.entry_call st(strlit "rlp_encode_bytes")xs b ls rt ->
rlp_only st(strlit "rlp_encode_bytes")xs ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C Lex Here Entry Room High.
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]];pose proof Entry as(vs & Av & _).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
destruct(Q9z.entry3 st _ _ _ _ _ _ vs b ls rt Cs Fn Av Entry)as(dst & src & n & -> & -> & ->).
pose proof(Room eq_refl dst src n Av)as Bound.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(_ & _ & Len);cbn[eval]in Len;injection Len as <-.
apply(short_bytes_writes _ dst (n2w 20) addr);[exact Cs| | | |].
- unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change(20<=55);lia.
- lia.
Qed.
Lemma recovery_put_writes input ctxt s0 k en st p xs b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start ra_body en ->code en=guest_table ->lreach ra_body en p st ->
calls_here p(strlit "rlp_put_u256")xs ->QJ.entry_call st(strlit "rlp_put_u256")xs b ls rt ->
put_req st(strlit "rlp_put_u256")xs ->scratchStart<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C Lex Here Entry Room High.
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "p");panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 0)])]])in I.
destruct I as[<-|[]];pose proof(lreach_code _ _ _ _ C Lex)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(put_body,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument st _ _ b ls rt _ _ _ 0%nat _ _ Cs Entry Fn eq_refl eq_refl)as(dst & -> & E & Dst).
pose proof Entry as(vs & Av & _);cbn[OPT_MMAP]in Av;rewrite E in Av;destruct(eval st _)as[v|]eqn:V in Av;[injection Av as <-|discriminate Av].
assert(Bound:w2n dst+41<=scratchStart)by(apply(Room eq_refl dst v);cbn[OPT_MMAP];rewrite E,V;reflexivity).
apply(put_writes _ dst addr);[exact Cs|exact Dst|exact Bound|exact High|].
intros y sh args tl u Alloc.
assert(At:reached QG.entry_call start p st)by(exact(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))).
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ (lreach_reached _ _ _ _ Alloc))as Site.
destruct(initialized_allocation_room input ctxt s0 k _ _ _ _ u D Site)as(hp & Ptr & _ & Low & _);exists hp;auto.
Qed.
Theorem initialized_recovery_writes input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start ra_body en ->scratchStart<=w2n addr ->
table_writes_separate ra_body en addr.
Proof.
intros D start Origin High.
assert(C:code en=guest_table)by exact(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
assert(HA:forall y sh args tl u,lreach ra_body en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=scratchStart).
{ intros y sh args tl at_alloc Alloc.
destruct(initialized_allocation_room input ctxt s0 k y sh args tl at_alloc D
(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Alloc)))as(hp & Ptr & _ & Bound & _).
exists hp;auto. }
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs ra_body)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+ intros dst Dest;exact(initialized_authority_byte input ctxt s0 k en u _ _ dst addr D Origin L Dest High).
- pose proof((proj1(forallb_forall _ _))(recovery_calls_checked p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:table_writes_separate b(set_locals ls(dec_clock st))addr).
{ destruct Mark as[[[[[[Writer|Put]|Measured]|Bytes]|Hash]|Copy]|Read].
- apply bool_decide_spec in Writer;subst f;exact(initialized_curve_writes input ctxt s0 k en st p xs b ls rt addr D Origin C HA Lex Here Entry High).
- apply bool_decide_spec in Put;subst f;exact(recovery_put_writes input ctxt s0 k en st p xs b ls rt addr D Origin C Lex Here Entry
(proj2(proj2(ra_sites en p st _ xs C HA Lex Here))) High).
- apply(recovery_measured_writes en st p f xs b ls rt addr C HA Lex Here Entry);[destruct Measured as[M|M];apply bool_decide_spec in M;auto|exact High].
- apply bool_decide_spec in Bytes;subst f;exact(recovery_address_writes en st p xs b ls rt addr C Lex Here Entry
(ra_rlp_site en st p xs C HA Lex Here) High).
- apply bool_decide_spec in Hash;subst f;pose proof Entry as(vs & Av & _).
destruct(Q9z.entry3 st _ _ _ _ _ xs vs b ls rt(lreach_code _ _ _ _ C Lex) k_decls Av Entry)as(a & n & out & -> & _ & _).
refine(initialized_hash_writes input ctxt s0 k p st xs b ls rt addr D
(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex)) Entry _ n out Av eq_refl eq_refl _ _ High).
+ pose proof(authority_hash_length en st p xs a n out C HA Lex Here Av);change(dimword 64)with 18446744073709551616;lia.
+ destruct(ra_sites en p st _ xs C HA Lex Here)as(_ & (Hash & _) & _);exact(Hash eq_refl _ _ _ Av).
- apply bool_decide_spec in Copy;subst f.
destruct(ra_sites en p st _ xs C HA Lex Here)as(Bulk & _).
exact(reached_bulk_copy st xs b ls rt addr(lreach_code _ _ _ _ C Lex) Entry Bulk High).
- exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) ra_body en addr C ltac:(intros;discriminate)
12 p st f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Q5R.

Module QavC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.

Import QatP Qavc.
Definition header_length_site(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(k=strlit "hl")&&bool_decide(f=strlit "rlp_list_header_len")|_=>false end.
Definition header_use(p:prog 64):=match p with StoreByte _ _=>true|Call _ f _=>bool_decide(f=strlit "rlp_encode_list_header")|_=>false end.
Definition header_suffix:=match List.find header_length_site(subs recovery_body)with
|Some(DecCall _ _ _ _ (Dec _ _ _ tail))=>tail|_=>Skip end.
Definition start_expr:exp 64:=Op asm.Sub[Op asm.Add[Var Local(strlit "buf");Const(n2w 10)];Var Local(strlit "hl")].
Definition start_decl:=Dec(strlit "start") One start_expr header_suffix.
Definition length_binding:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local(strlit "payload")]start_decl.
Example header_position_checks:
inside_mark header_length_site header_use recovery_body=true /\
filter header_length_site(subs recovery_body)=[length_binding] /\
keeps_local(strlit "buf")header_suffix&&nobind(strlit "buf")header_suffix=true /\
keeps_local(strlit "start")header_suffix&&nobind(strlit "start")header_suffix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem recovery_header_position {F}(en u:state 64 F) q low:
code en=guest_table ->allocated_through low(globals en) ->lreach recovery_body en q u ->header_use q=true ->
exists ptr,has_word u(strlit "start")ptr /\ low+1<=w2n ptr /\ w2n ptr+9<=w2n heap_limit.
Proof.
intros C Floor Lex Use.
assert(Sign:use_buffer signing_buffer q=true).
{ clear -Use;destruct q;try discriminate Use;try reflexivity.
cbn[header_use]in Use;apply bool_decide_spec in Use;subst;reflexivity. }
destruct(recovery_buffer_at_use signing_buffer en u q low C Floor Lex Sign)as(buf & Buf & Lo & Hi).
destruct header_position_checks as(Inside & Sites & SafeBuf & SafePtr).
destruct(lexical_enclosing_site _ _ _ _ _ _ Inside Lex Use)as(bind & pre & Mark & Visit & Tail).
assert(I:In bind(filter header_length_site(subs recovery_body)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[-> _]|(b & ls & rt & val & z & Entry & Run & _ & P & Rest)];[discriminate Use|].
destruct(list_header_value pre z _ b ls rt val (lreach_code _ _ _ _ C Visit)Entry Run)as(n & Size & ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ P Rest)as[[-> _]|(ptr & Value & _ & Body)];[discriminate Use|].
pose proof(lreach_lkeep _ _ _ _ _ SafeBuf Body)as Bk.
change(has_word u(strlit "buf")buf)in Buf;unfold has_word in Buf;rewrite Bk in Buf.
cbn[set_var set_locals locals]in Buf;rewrite !FLOOKUP_UPDATE in Buf.
change(FLOOKUP(locals pre)(strlit "buf")=Some(ValWord buf))in Buf.
cbn[start_expr eval extra.OPT_MMAP set_var set_locals locals]in Value;rewrite !FLOOKUP_UPDATE in Value.
cbn in Value;rewrite Buf in Value;injection Value as <-.
eexists;split;[unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ SafePtr Body);apply setv_here|].
change(w2n buf+128<=w2n heap_limit)in Hi.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(A:w2n(buf+n2w 10)%w=w2n buf+10)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
replace (n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)by reflexivity.
rewrite sub_word by lia;lia.
Qed.

Theorem recovery_byte_older_word {F}(en u:state 64 F) de dv dst cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en(StoreByte de dv)u ->eval u de=Some(ValWord dst) ->cell<>byte_align dst.
Proof.
intros C Floor Lex Dest.
destruct(recovery_header_position en u _ _ C Floor Lex eq_refl)as(ptr & Start & Low & High).
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs recovery_body)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Lex)|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as <- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Start in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n cell=w2n(ptr-n2w 1)%w/8*8)in Eq;rewrite sub_word in Eq by(change(w2n(n2w 1:word 64))with 1;lia).
change(w2n(n2w 1:word 64))with 1 in Eq;lia.
Qed.
End QavC.

Module Qawo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.
Import Qiu QmK QG QcH Qap Qak Qie QbU Qjr QgV.
Import QeX Qmf Qvk Qag Qa4 QbC Q5R QavC QatP Qam3 QtB Qbo.

Definition recovery_leaf (q:prog 64):=neutral_statement q || match q with StoreByte _ _=>true|_=>false end.
Definition recovery_pending f:=bool_decide(f=strlit "secp256k1_recover") ||
bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||
bool_decide(f=strlit "rlp_encode_list_header")) || bool_decide(f=strlit "rlp_encode_bytes").
Example recovery_control_checked:invariant_check recovery_leaf (fun _=>true) recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_older_cells {F}(start en:state 64 F) cell:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->
(forall q f xs u b ls rt out t,recovery_pending f=true ->lreach recovery_body en q u ->
calls_here q f xs ->QJ.entry_call u f xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell) ->
forall out t,evaluate(recovery_body,en)=(out,t) ->launch_flow out ->memory t cell=memory en cell.
Proof.
intros M Base Root Floor Above Pending out t Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
set(P:=fun u:state 64 F=>memory u cell=memory en cell).
assert(Move:forall x y:state 64 F,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y Eq H;injection Eq as Mem _;unfold P in *;now rewrite Mem. }
refine(lexical_phrase_check recovery_body en P Move recovery_leaf (fun _=>true) _ _ _ recovery_control_checked
en out t ltac:(constructor) eq_refl Run Flow).
- intros q Leaf;unfold recovery_leaf in Leaf;apply Bool.orb_true_iff in Leaf as[N|B].
+ exact(ProofBatch0063.Qmf.neutral_statement_sound _ _ P Move C q N).
+ destruct q;try discriminate B;intros u result v Lex Old Eval _.
assert(S:table_writes_separate (StoreByte e e0)u cell).
{ split;intros a val s dst;intro H.
- intros R;exfalso;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(? & ? & Bad & _)];inversion Bad.
- destruct(reach_first _ _ _ _ H)as[(Eq & ->)|(p & st & Bad & _)];[injection Eq as <- <-|inversion Bad].
exact(recovery_byte_older_word en _ _ _ dst cell C Floor Lex). }
exact(eq_trans(proj1(separated_stores _ _ _ S) (StoreByte e e0) eq_refl _ _ _ (reached_root _ _) Eval)Old).
- intros q f xs _ Here u b ls rt result v Lex Old Enter Ev Good.
refine(eq_trans _ Old).
pose proof((proj1(forallb_forall _ _))(recovery_calls_checked q)f
(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Mark.
change (recovery_pending f || bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "memcpy") ||
checked_writer_sites(fun _=>false)(fun _ _=>true)12 q f=true)in Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(Cu:code u=guest_table)by exact(lreach_code _ _ _ _ C Lex).
assert(Cell:table_writes_separate b(set_locals ls(dec_clock u))cell ->memory v cell=memory u cell).
{ intros [Ws Bs];refine(clocked_run_cell b (set_locals ls(dec_clock u)) cell 0 Cu _ (b,_) (reached_root _ _)
(Qbo.checked_callee _ _ _ _ _ _ Cu Enter) _ v Ev (N.le_0_l _)).
split;[intros a val st dst vv R _;exact(Ws _ _ _ _ _ R)|intros a val st dst R _;exact(Bs _ _ _ _ R)]. }
destruct Mark as[[[Rest|Hash]|Copy]|Read].
+ exact(Pending _ _ _ _ _ _ _ _ _ Rest Lex Here Enter Ev Good).
+ apply bool_decide_spec in Hash;subst f;exact(recovery_hash_older_word _ _ _ _ _ _ _ _ _ _ _ M Base Root Floor Above Lex Here Enter Ev Good).
+ apply bool_decide_spec in Copy;subst f;apply Cell;exact(recovery_copy_older_word _ _ _ _ _ _ _ _ C Floor Lex Here Enter).
+ apply Cell;exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) recovery_body en cell C ltac:(intros;discriminate)
12 q u f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Enter).
Qed.
End Qawo.

Module Qawp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.

Import QatP Qavc.
Import alist.
Import QavC QbjH Qp8 Qjw Qa4 Qa8 Qawn.
Definition header_site_form (p:prog 64):=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "rlp_encode_list_header"))|_=>true end.
Example header_site_forms:forallb header_site_form(subs recovery_body)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_header_older_word {F}(en u t:state 64 F) q xs b ls rt out cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en q u ->calls_here q(strlit "rlp_encode_list_header")xs ->
QJ.entry_call u(strlit "rlp_encode_list_header")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(lreach_code _ _ _ _ C Lex)as Cu.
pose proof Enter as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(evm_safe_callee_sound 6 (strlit "rlp_encode_list_header") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
assert(Use:header_use q=true).
{ pose proof(proj1(forallb_forall _ _)header_site_forms q(lreach_sub _ _ _ _ Lex))as Form.
clear -Here Form;destruct q;try contradiction;destruct Here as[-> _];[reflexivity|discriminate Form]. }
destruct(recovery_header_position en u q _ C Floor Lex Use)as(ptr & Start & Low & High).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(Quv.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst & n & -> & -> & ->).
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "start");Var Local(strlit "payload")]])in I.
destruct I as[<-|[]];cbn[OPT_MMAP eval]in Av;rewrite Start in Av;destruct(FLOOKUP _ _)in Av;[injection Av as <- _|discriminate Av].
lazymatch type of Run with evaluate(_,?s)=_=>destruct(list_header_output_range s t ptr n rv Cu
ltac:(param_word)ltac:(param_word) ltac:(pose proof(w2n_lt heap_limit);lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);left;lia.
Qed.
End Qawp.

Module Qawq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.

Import QatP Qavc.
Import alist.
Import QavC QbjH Qp8 Qjw Qa4 Qa8 Qawn.
Import Qb2f QGn QwZ Q9z QjT Qj5 Qawm.
Lemma recovery_allocation_ceiling {F}(en:state 64 F) low:
code en=guest_table ->allocated_through low(globals en) ->alloc_ceiling en.
Proof.
intros C Floor y sh xs tl s At.
destruct(observed_output_floor alloc_binding recovery_body en s (DecCall y sh(strlit "alloc")xs tl) low
(proj2 alloc_floor_checks) C (proj1 alloc_floor_checks) Floor (lreach_reached _ _ _ _ At) eq_refl)as(h & H & _ & Cap).
exists h;split;assumption.
Qed.

Theorem recovery_bytes_older_word {F}(en u t:state 64 F) q xs b ls rt out cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en q u ->calls_here q(strlit "rlp_encode_bytes")xs ->
QJ.entry_call u(strlit "rlp_encode_bytes")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(lreach_code _ _ _ _ C Lex)as Cu;pose proof Enter as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(evm_safe_callee_sound 8 (strlit "rlp_encode_bytes") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
assert(Use:use_buffer signing_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(recovery_buffer_at_use signing_buffer en u q _ C Floor Lex Use)as(base & Buf & Low & High).
destruct(ra_rlp_cursor en u q xs C (recovery_allocation_ceiling _ _ C Floor) Lex Here)as(_ & buf & p & off & B & Pc & Fit & Offset & Small).
change(has_word u(strlit "buf")base)in Buf;unfold has_word in Buf,B;rewrite B in Buf;injection Buf as <-.
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
destruct(Q9z.entry3 u _ _ _ _ _ _ vs b ls rt Cu Fn Av Enter)as(dst & src & n & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed & _ & Len);cbn[eval]in Len,Ed;rewrite Pc in Ed;injection Ed as <-;injection Len as <-.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(short_bytes_output s t p (n2w 20) rv Cu ltac:(param_word)ltac:(param_word)
ltac:(change(20<=55);lia) ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);left;lia.
Qed.
End Qawq.

Module QawN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.

Import QatP Qavc.
Import alist.
Import QavC QbjH Qp8 Qjw Qa4 Qa8 Qawn.
Import QGn QwZ Q9z QjT Qj5 Qawm.
Import Qawq Qcxh Qb2f Qaw8 Qes.
Theorem recovery_nonce_interval {F}(en st:state 64 F) q xs dst nonce low:
code en=guest_table ->allocated_through low(globals en) ->lreach ra_body en q st ->calls_here q(strlit "rlp_encode_word")xs ->
OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->low<=w2n dst /\ w2n dst+9<=scratchStart.
Proof.
intros C Floor R Here Av;pose proof(recovery_allocation_ceiling _ _ C Floor)as HA;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as AtBytes.
destruct(recovery_buffer_at_use signing_buffer en _ _ low C Floor AtBytes eq_refl)as(base & Buf & Lo & _).
change(buffer_key signing_buffer)with(strlit "buf")in Buf;unfold has_word in B,Buf;rewrite B in Buf;injection Buf as <-.
pose proof(lreach_code _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(address_cursor _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia) CallB AdvB)as(k & K & _ & P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Left|(after_run & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply lreach_plain2 in Left;destruct Left as(-> & ->);destruct Here as[_ <-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with has_word ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;
destruct(eval _ _)in Av;[injection Av as <- _|discriminate Av].
rewrite frame_slot_offset;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem recovery_nonce_older_word {F}(en u t:state 64 F) q xs b ls rt out cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en q u ->calls_here q(strlit "rlp_encode_word")xs ->
QJ.entry_call u(strlit "rlp_encode_word")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(lreach_code _ _ _ _ C Lex)as Cu;pose proof Enter as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(evm_safe_callee_sound 6 (strlit "rlp_encode_word") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One)))by(vm_compute;reflexivity).
destruct(Quv.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst & w & -> & -> & ->).
destruct(recovery_nonce_interval en u _ _ _ _ _ C Floor Lex Here Av)as(Lo & Hi).
lazymatch type of Run with evaluate(_,?s)=_=>destruct(rlp_word_output_range s t dst w rv Cu ltac:(param_word)ltac:(param_word)
ltac:(change scratchStart with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);now left.
Qed.
End QawN.

Module QdgU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.

Import QatP Qavc.
Import alist.
Import QavC QbjH Qp8 Qjw Qa4 Qa8 Qawn.
Import Qb2f QGn QwZ Q9z QjT Qj5 Qawm.
Import list.
Import QKx QaG QGn Qux Qes QaA QbP Qda.
Lemma put_scalar_older_word {F}(s t:state 64 F)(d hp cell:word 64) ret:code s=guest_table ->has_word s(strlit "dst")d ->w2n d+56<=dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
w2n cell+8<=w2n hp ->w2n cell+8<=w2n d ->
evaluate(function_body guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros C D Fit Hp Hl HpLo DLo E;unfold function_body in E;cbn[guestFn_rlp_put_u256 body]in E.
change(w2n heap_limit)with 2952790016 in Hl.
 
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs1 & pc1 & ls1 & sh1 & mk & z1 & u1 & Args1 & Look1 & B1 & E1 & ->).
cbn[extra.OPT_MMAP]in Args1;injection Args1 as <-.
assert(Fm:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C,Fm in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as <- <- <-|discriminate Look1].
unfold function_body in B1;cbn[guestFn_heap_mark body]in B1.
lazymatch type of B1 with evaluate(_,?st)=_=>assert(V1:eval st(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by(cbn[eval];exact Hp) end.
destruct(encoding_return _ _ _ _ _ V1 B1)as(-> & ->).
set(s1:=set_var(strlit "mark")_ _)in E1.
assert(C1:code s1=guest_table)by exact C.
 
destruct(returned_bind_state _ _ _ _ _ _ _ _ E1)as(vs2 & pc2 & ls2 & sh2 & tv & z2 & u2 & Args2 & Look2 & B2 & E2 & ->).
cbn[extra.OPT_MMAP eval]in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite C1,alloc_lookup_fields in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of B2 with evaluate(_,?st)=_=>
destruct(heap_alloc_return st z2(n2w 32)tv C1 ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)B2)
as(p0 & Hp0 & _ & _ & -> & AllocMem & _) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
set(s2:=set_var(strlit "tmp")_ _)in E2.
assert(C2:code s2=guest_table)by(unfold s2;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B2);exact C1).
 
destruct(returned_bind_state _ _ _ _ _ _ _ _ E2)as(vs3 & pc3 & ls3 & sh3 & nv & z3 & u3 & Args3 & Look3 & B3 & E3 & ->).
assert(Lt2:FLOOKUP(locals s2)(strlit "tmp")=Some(ValWord hp))by(unfold s2;exact(cont_here _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Lt2 in Args3.
destruct(FLOOKUP(locals s2)(strlit "v"))as[vv|]in Args3;[|discriminate Args3];injection Args3 as <-.
assert(Ftb:FLOOKUP guest_table(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look3;rewrite C2,Ftb in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of B3 with evaluate(_,?st)=_=>
destruct(scalar_bytes_output st z3 hp nv C2 ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(change(dimword 64)with 18446744073709551616;lia)B3)as(len & -> & Len & _ & ScalarMem) end.
set(s3:=set_var(strlit "n")_ _)in E3.
assert(C3:code s3=guest_table)by(unfold s3;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B3);exact C2).
 
destruct(returned_bind_state _ _ _ _ _ _ _ _ E3)as(vs4 & pc4 & ls4 & sh4 & wv & z4 & u4 & Args4 & Look4 & B4 & E4 & ->).
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(ValWord d))by(unfold s3,s2,s1;rewrite !cont_key by discriminate;exact D).
assert(Lt3:FLOOKUP(locals s3)(strlit "tmp")=Some(ValWord hp))by(unfold s3;rewrite cont_key by discriminate;exact Lt2).
assert(Ln3:FLOOKUP(locals s3)(strlit "n")=Some(ValWord len))by(unfold s3;exact(cont_here _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Ld3,Lt3,Ln3 in Args4;injection Args4 as <-.
assert(Frb:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look4;rewrite C3,Frb in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- <- <-|discriminate Look4].
lazymatch type of B4 with evaluate(_,?st)=_=>
destruct(short_bytes_output st z4 d len wv C3
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(lia)Fit B4)as(k & Kb & -> & _ & BytesMem) end.
 
set(s4:=set_var(strlit "w")_ _)in E4.
pose proof(fun H=>QaA.returning_sequence _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5 & Rel & Ret).
destruct(call_none _ _ _ _ Rel)as(b5 & ls5 & rt5 & v5 & z5 & En5 & Eb5 & ->).
pose proof En5 as(vals & _ & Lookup & _).
assert(C4:code s4=guest_table)by(unfold s4;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B4);exact C3).
rewrite C4 in Lookup.
assert(Rm:memory z5 cell=memory s4 cell)by exact(returning_memory_reader_sound b5 (set_locals ls5(dec_clock s4))
(word_points_to cell(memory s4 cell)) 3 C4 (strlit "heap_release") vals b5 ls5 rt5 ltac:(vm_compute;reflexivity) Lookup _ _ _ (reached_root _ _) Eb5 eq_refl).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _ <-.
change(memory z5 cell=memory s cell);rewrite Rm.
change(memory z4 cell=memory s cell);rewrite(BytesMem cell(or_introl DLo)).
change(memory z3 cell=memory s cell);rewrite(ScalarMem cell(or_introl HpLo)).
change(memory z2 cell=memory s cell);rewrite AllocMem;reflexivity.
Qed.
End QdgU.

Module QawO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QQ QG QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdv Qdb QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.

Import QatP Qavc.
Import alist.
Import QavC QbjH Qp8 Qjw Qa4 Qa8 Qawn.
Import Qb2f QGn QwZ Q9z QjT Qj5 Qawm.
Import list.
Import QKx QaG QGn Qux Qes QaA QbP Qda.
Import QdgU QaxU QatP.
Theorem recovery_scalar_older_word {F}(e u t:state 64 F) q args b ls rt out cell:
code e=guest_table ->allocated_through (w2n cell+8)(globals e) ->
lreach recovery_body e q u ->calls_here q(strlit "rlp_put_u256")args ->
QJ.entry_call u(strlit "rlp_put_u256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros Ce Floor R Here Entry Run Flow;pose proof(lreach_code _ _ _ _ Ce R)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Entry as(vs & _ & Look & _);rewrite Cu in Look;exfalso.
exact(evm_safe_callee_sound 9 (strlit "rlp_put_u256") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
unfold recovery_body in R.
pose proof(Qa9.lr0(function_body guestFn_recover_authority)e)as P.
unfold function_body in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_recover_authority)e bd e)in P end.
do 11 adv P R Here.
 
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(b12 & ls12 & rt12 & v12 & z12 & En12 & E12 & Sh12 & P12 & R12)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?st=>set(s11:=st)in * end.
destruct(observed_output_floor alloc_binding recovery_body e s11 _ (w2n cell+8) (proj2 alloc_floor_checks) Ce (proj1 alloc_floor_checks) Floor (lreach_reached _ _ _ _ P) eq_refl)as(hp & Hp & Earlier & Hle).
assert(C11:code s11=guest_table)by exact(lreach_code _ _ _ _ Ce P).
destruct(entry_locals s11 _ _ b12 ls12 rt12 _ _ _[ValWord(n2w 128)]C11 alloc_lookup_fields En12 eq_refl)as(-> & ->).
lazymatch type of E12 with evaluate(_,?st)=_=>
destruct(heap_alloc_return st z12(n2w 128)v12 C11 ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)E12)
as(p0 & Hp0 & Room & Lim & -> & _ & Glob) end.
change(FLOOKUP(globals s11)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
change(w2n heap_limit)with 2952790016 in Room,Lim;change(w2n heap_limit)with 2952790016 in Hle.
specialize(Room ltac:(lia));change(w2n(n2w 128:word 64))with 128 in Room.
set(q0:=heap_next hp(n2w 128))in Room,Lim,Glob.
set(s12:=set_var(strlit "buf")_ _)in P12,R12.
 
destruct(tdecl _ _ _ _ _ _ _ _ _ P12 R12)as[(-> & _)|(vp & Evp & P13 & R13)];[notsite Here|].
destruct(add_inputs _ _ _ _ Evp)as(aa & bb & La & Lb & ->).
cbn[eval]in La;unfold s12 in La;rewrite cont_here in La;injection La as <-;cbn[eval]in Lb;injection Lb as <-.
set(s13:=set_var(strlit "p")_ _)in P13,R13.
assert(C13:code s13=guest_table)by exact(lreach_code _ _ _ _ Ce P13).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> & ->)|(subbody & sublocals & subshape & subvalue & substate & _ & _ & _ & _ & Tail)].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Tail Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_ <-].
assert(Fn:FLOOKUP guest_table(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(put_body,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument s13 _ _ b ls rt _ _ _ 0%nat _ _ C13 Entry Fn eq_refl eq_refl)as(dst & -> & E & D).
cbn[eval]in E;unfold s13 in E;rewrite setv_here in E;injection E as <-.
assert(Off:w2n(hp+n2w 10)%w=w2n hp+10)by(rewrite wadd;[reflexivity|change(dimword 64)with 18446744073709551616;change(w2n(n2w 10:word 64))with 10;lia]).
refine(put_scalar_older_word (set_locals ls(dec_clock s13)) t _ q0 cell rv C13 D _ _ _ _ _ Run).
- change(dimword 64)with 18446744073709551616;lia.
- unfold s13,s12;cbn[set_var set_locals dec_clock set_clock globals];rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- lia.
- lia.
Qed.
End QawO.

Module Qcxi.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qiu Qkt Qwg Qp5 QyQ Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcT QhN QcJ QbF Qor QaN QgV Qan Qjr Qcl QbR Qak Qav Qah Qaf Qaa Qag Qbh QaP.
Definition before_digit_output_calls(f:funname):=before_database_calls f ||bool_decide(f=strlit "u256_ws_init").
Definition written_workspace_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "written" /\ f=strlit "htab_new")|_=>false end.
Example written_workspace_exclusion:
forallb(excluded_entry written_workspace_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_floor_writers:forallb(excluded_entry written_workspace_mark QhL.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_written_workspace {F} a b (s dest:state 64 F) p:
code s=guest_table ->written_workspace_mark(Seq a b)=false ->excludes_site written_workspace_mark before_digit_output_calls a=true ->written_workspace_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ written_workspace_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem authorization_digit_workspace {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
written_workspace_mark p=true ->reached QG.entry_call s p u ->
exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)workspace_key=Some(ValWord ws)) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_written_workspace first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_written_workspace sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_written_workspace sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_written_workspace (discard "ssz_init" []) _ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_written_workspace (discard "mpt_init" []) _ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_written_workspace workspace_start _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e)) by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a M Base Mem) Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split;[intros q t R;exact(Stable q t (reached_trans _ _ _ _ _ _ T6 R))|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed & _).
refine(runtime_heap_floor after_workspace f (w2n ws+640) Cf _ written_workspace_mark workspace_floor_writers
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qcxi.

Module Qaer.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q97 QahG QLv QaaY QaiN Qn2 Qbw Qae1 QUy Qxj Qbp Qad Qae Qlp Qdv QG Qaa Qaf QJ Qan Qa9 Q7C QdR QU Qay Qbc Qdb QxA QzM QP7 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagk QanF QtS QX5.
Import Qcj Qag1 QalP Qhv Qbj Qar Qam Qg5 QaX.

Import QaoU Qamx Qaea QXF QaeL Qcc Qjx QeX Qmf Qag Qac QbC Qbg QbP.
Import Qbo Qanl QmH Qnh Qvn Qah Qcm QcO QZ Qb5 QPf Qvk.
Import QanG QxW Qb0 QGu QY Qcq.
Import QYm QalQ Q8T QalD QahH.
Import Qam3 Qawo Qawp Qawq QawN QawO Qa4 QFL Qap Qie QgV Qjr QmK QcK Qgh QaN Qr8 QQw.

Import QcT QhN Qcxi.
Definition written_binding:=DecCall(strlit "written") One(strlit "htab_new")authorization_table_args written_tail.
Theorem written_allocation_origin {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists pre,reached QG.entry_call start written_binding pre /\heap_ptr_at pre written /\reached written_binding pre after_set_for gate.
Proof.
intros M Base Root Path W;pose proof(lr0 deleg_body en)as P.
rewrite written_prefix_shape in Path;rewrite written_prefix_shape in P at 2.
do 3 (let T:=fresh in let R:=fresh in destruct(tdecl _ _ _ _ _ _ _ _ _ P Path)as[(T & _)|(? & _ & R & T)];
[discriminate T|clear Path P;rename R into P;rename T into Path]).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P Path)as[(Bad & _)|(b & ls & rt & val & z & Entry & Run & _ & _ & Tail)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P))as At.
lazymatch type of At with reached _ _ _ ?u=>set(pre:=u)in * end.
set(binding:=DecCall(strlit "written") One(strlit "htab_new")authorization_table_args written_tail).
destruct constructor_heap_checks as(Wr & Init & End).
destruct(source_heap_region start pre constructor_binding binding M Base Wr Init eq_refl eq_refl End eq_refl At)
as(tab & Ptr & Low & High & Align).
pose proof(path_mapped _ _ _ _ M At)as Mp.
destruct(authorization_table_entry _ _ _ _ (proj1 Mp)Entry)as(-> & K & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock pre)) z tab 20 24 4 val Mp Ptr Low High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(-> & _).
unfold has_word in W;rewrite(lreach_lkeep(strlit "written")written_tail _ _ _ ltac:(vm_compute;reflexivity) Tail)in W.
rewrite setv_here in W;injection W as <-.
exists pre;split;[exact At|split;[exact Ptr|exact(lreach_reached _ _ _ _ Path)]].
Qed.
End Qaer.

Module QaE4.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt Qp1 QG Qa1 Qlm Qao.
Import QcJ Qcb QcL Qbh Qaf.
Import Qhe QdV Qbb Qbr QaV Qor Qch Qbv Qga QcK Qcl Qdy Qai QiQ Qih Qdx Qap Qax QbF Qal4 Qae QQ Qa5 QaY Qab Qbq QaP Qbc QbV Qaa.
Local Opaque guestAst.
Import Qaer Qcxi.
Theorem written_nibble_workspace {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start written_binding u ->heap_ptr_at u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached written_binding u p st ->
FLOOKUP(globals st)nibble_key=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry written_binding u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_written_workspace first_initializer _ entry u written_binding (proj1 M0) eq_refl eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_written_workspace sha_start _ a u written_binding (proj1 Ma) eq_refl eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_written_workspace sponge_start _ b u written_binding (proj1 Mb) eq_refl eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_written_workspace mpt_ssz_start _ c u written_binding (proj1 Mc) eq_refl eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_written_workspace mpt_start _ d u written_binding (proj1 Md) eq_refl eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ written_workspace_mark workspace_floor_writers Marks Writes Floor written_binding u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After (reached_trans _ _ _ _ _ _ T5 Visit)));exact Word.
Qed.
End QaE4.

Module Qaxy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q97 QahG QLv QaaY QaiN Qn2 Qbw Qae1 QUy Qxj Qbp Qad Qae Qlp Qdv QG Qaa Qaf QJ Qan Qa9 Q7C QdR QU Qay Qbc Qdb QxA QzM QP7 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagk QanF QtS QX5.
Import Qcj Qag1 QalP Qhv Qbj Qar Qam Qg5 QaX.

Import QaoU Qamx Qaea QXF QaeL Qcc Qjx QeX Qmf Qag Qac QbC Qbg QbP.
Import Qbo Qanl QmH Qnh Qvn Qah Qcm QcO QZ Qb5 QPf Qvk.
Import QanG QxW Qb0 QGu QY Qcq.
Import QYm QalQ Q8T QalD QahH.
Import Qam3 Qawo Qawp Qawq QawN QawO Qa4 QFL Qap Qie QgV Qjr QmK QcK Qgh QaN Qr8 QQw.

Import QcT QhN Qcxi Qaer.
Theorem written_workspace_for_gate {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists ws,w2n ws+640<=w2n written /\forall p u,reached after_set_for gate p u ->FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros M Base Root Zero Path W.
destruct(written_allocation_origin start en gate written M Base Root Path W)as(pre & At & Ptr & Rest).
destruct(authorization_digit_workspace start pre written_binding M Base Zero eq_refl At)as(ws & Keep & top & H & Bound).
change(heap_ptr_at pre top)in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists ws;split;[exact(proj1 Bound)|intros p u R;exact(Keep p u(reached_trans _ _ _ _ _ _ Rest R))].
Qed.
End Qaxy.

Module Qaxz.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatu.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW Qa0 Qaoi Qch QcK Qcl Qdx Qce QQ QG.
Import Qarh QKL Qx6 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qaue Qaqx.
Import Qauz Qyk.
Import QavB QavY Qjv.
Import QavZ Qawk QZ.
Import QQw QatP Qawj QavA.
Theorem authorization_decompression_output {F}(start s u:state 64 F) low:code start=guest_table ->
reached QG.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
reached recovery_body s(function_body guestFn_secp256k1_decompress_r)u ->
exists b,has_word u(strlit "out")b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U & Written & Decl & Parents & _).
destruct(reached_incoming decompressor_entry(fun _=>false)decompress_name Decl Parents recovery_body s u (function_body guestFn_secp256k1_decompress_r) Cs eq_refl eq_refl At eq_refl)
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:decompress_caller p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;change(guest_sites decompress_caller recovery_body)with[decompress_call]in In;destruct In as[<-|[]].
destruct(reached_allocated_slot recovery_body [] decompress_mark pr_alloc_mark (strlit "pr") 96 decompress_call decompress_call
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity) eq_refl C Root Floor Site)as(b & Hb & L & H).
exists b;split;[exact(decompressor_out st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto].
Qed.

Theorem authorization_point_pointer {F} k(start s u:state 64 F) low:code start=guest_table ->
reached QG.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
reached recovery_body s(point_use_site k)u ->exists b,has_word u(point_key k)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(reached_allocated_slot recovery_body (point_use_route k)(point_use_mark k)(point_alloc_mark k)(point_key k)
96(point_alloc_tail k)(point_use_site k)start s u low U ltac:(destruct k;vm_compute;reflexivity) Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.

Theorem authorization_point_entry {F}wide(start s u:state 64 F)low:code start=guest_table ->
reached QG.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
reached recovery_body s(point_body wide)u ->
exists b,has_word u(point_formal wide)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D & Parents & Sites).
destruct(reached_incoming(point_decl_mark wide)(fun _=>false)(fun f=>bool_decide(f=point_name wide))D Parents recovery_body s u (point_body wide) Cs
ltac:(destruct wide;reflexivity) ltac:(destruct wide;reflexivity) At ltac:(destruct wide;vm_compute;reflexivity))
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:calls_point wide p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[calls_point];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;assert(SitesHere:guest_sites(calls_point wide)recovery_body=(if wide then [point_use_site multiply_out] else [point_use_site normalize_sum;point_use_site normalize_out]))by(destruct wide;vm_compute;reflexivity);rewrite SitesHere in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _ (point_use_site ?k) _=>
destruct(authorization_point_pointer k start s st low C Root Floor Site)as(b & Hb & L & H);
exists b;split;[exact(entered_point_pointer k st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto]end.
Qed.
End Qaxz.

Module QaxA.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatu.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW Qa0 Qaoi Qch QcK Qcl Qdx Qce QQ QG.
Import Qarh QKL Qx6 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qaue Qaqx.
Import Qauz Qyk.
Import QavB QavY Qjv.
Import QavZ Qawk QZ.
Import QQw Qawj QavA.
Import Qdv Qh8 QMd Qh0 QawL QatP QjT Qdb Qa9 Qcj.
Definition emission_helpers:=Eval vm_compute in grow_preparation 20(source_callees curve_recovery).
Definition emission_member f:=existsb(fun k=>bool_decide(k=f))emission_helpers.
Definition emission_mark q:=link_mark emit_x q || link_mark emit_y q.
Example curve_emission_checks:
forallb(excluded_entry emission_mark emission_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)emission_member)(functions guestAst)=true /\
excludes_site(fun _=>false)emission_member curve_recovery=true /\
keeps_local(strlit "out")curve_recovery&&nobind(strlit "out")curve_recovery=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem curve_emission_from_output {F}(start e u:state 64 F) low:
code start=guest_table ->reached QG.entry_call start curve_recovery e ->
buffer_region e(strlit "out")low 64 ->reached curve_recovery e be32_emitter u ->buffer_region u(strlit "out")low 32.
Proof.
intros C Root (b & B & Lo & Hi) At;pose proof(path_code _ _ C _ _ Root)as Ce.
destruct(reached_link emitter_stage start e u C Root At)as(k & st & args & ls & rt & K & Site & Call & Ent & ->).
destruct curve_emission_checks as(Marks & Closed & Calls & Safe).
destruct K as[<-|[<-|[]]].
all:assert(L:lreach curve_recovery e _ st)by(exact(reached_mark_is_lexical emission_mark emission_member _ _ _ _ Marks Closed Calls Ce Site eq_refl)).
all:assert(H:has_word st(strlit "out")b)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Safe L);exact B).
- exists b;split;[exact(forwarded_output emit_x st args ls rt b (path_code _ _ Ce _ _ Site) H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(forwarded_output emit_y st args ls rt b (path_code _ _ Ce _ _ Site) H Call Ent)|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
End QaxA.

Module Qaw9.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatu.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW Qa0 Qaoi Qch QcK Qcl Qdx Qce QQ QG.
Import Qarh QKL Qx6 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qaue Qaqx.
Import Qauz Qyk.
Import QavB QavY Qjv.
Import QavZ Qawk QZ.
Import QQw QatP Qawj QavA.
Import QaN Qaxz QaxA QawL QyR Qyw Qaw6 QcT QhN Qdg QavX Qvb Q8t Qr8 QjT Qdv Qpy Qa4 Qjw Qp8 Qdb Qa9 QaeX QxA.

Theorem recovery_curve_older_word {F}(start en u t:state 64 F) q xs b ls rt out cell ws:
mapped start ->reached QG.entry_call start recovery_body en ->allocated_through (w2n cell+8)(globals en) ->
w2n ws+640<=w2n cell ->(forall p z,reached recovery_body en p z ->FLOOKUP(globals z)workspace_key=Some(ValWord ws)) ->
lreach recovery_body en q u ->calls_here q(strlit "secp256k1_recover")xs ->
QJ.entry_call u(strlit "secp256k1_recover")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->
finish_or_error out ->memory t cell=memory u cell.
Proof.
intros M Root Floor Ws Keep Lex Here Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(lreach_code _ _ _ _ Ce Lex)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Enter as(vs & _ & Look & _);rewrite Cu in Look;exfalso.
exact(primitive_evm_safe_callee_sound 24 (strlit "secp256k1_recover") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
assert(Use:use_buffer point_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(recovery_buffer_at_use point_buffer en u q _ Ce Floor Lex Use)as(dst & Pt & Low & High).
assert(Fn:FLOOKUP guest_table(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(curve_recovery,One)))by(vm_compute;reflexivity).
pose proof(in_map (fun es:list(exp 64)=>nth_error es 4) _ _ (allcalls_reach _ _ _ _ _ _ Lex Here))as Arg.
change(In(nth_error xs 4)[Some(Var Local(strlit "pt"))])in Arg;destruct Arg as[Arg|[]].
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 4%nat _ _ Cu Enter Fn eq_refl (eq_sym Arg))as(z & -> & Z & Out).
change(has_word u(strlit "pt")z)in Z;change(has_word u(strlit "pt")dst)in Pt.
unfold has_word in Pt,Z;rewrite Pt in Z;injection Z as <-.
set(e:=set_locals ls(dec_clock u))in *.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here Enter _ _ (reached_root _ _))as Curve.
pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
apply(curve_recovery_from_product e t cell rv (path_mapped _ _ _ _ M Full));[| |exact Run].
- intros f vs pc locals target_shape Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look (function_body guestFn_fn_mul).
exact(reached_scalar_product_word start v z ws cell res M (reached_trans _ _ _ _ _ _ Full Site)
(Keep _ _ (reached_trans _ _ _ _ _ _ Curve Site)) Ws Body).
- pose proof(w2n_lt heap_limit)as Fit;split;[|split;[|split]];intros st At.
+ destruct(authorization_decompression_output start en st _ (proj1 M) Root Floor
(reached_trans _ _ _ _ _ _ Curve At))as(p & P & L & H);exists p;split;[exact P|lia].
+ pose proof(reached_trans _ _ _ _ _ _ Curve At)as Path.
destruct(authorization_point_entry true start en st _ (proj1 M) Root Floor Path)as(p & P & L & H).
destruct(observed_output_floor (point_decl_mark true) recovery_body en st mul2 (w2n cell+8)
multiplication_entry_observed Ce (proj1 alloc_floor_checks) Floor Path ltac:(vm_compute;reflexivity))as(hp & Hp & Gap & Cap).
exists hp,p;repeat split;try assumption;lia.
+ destruct(authorization_point_entry false start en st _ (proj1 M) Root Floor
(reached_trans _ _ _ _ _ _ Curve At))as(p & P & L & H);exists p;split;[exact P|lia].
+ destruct(curve_emission_from_output start e st (w2n cell+8)(proj1 M) Full (ex_intro _ dst (conj Out(conj Low High))) At)as(p & P & L & H).
exists p;split;[exact P|lia].
Qed.
End Qaw9.

Module Qanm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q97 QahG QLv QaaY QaiN Qn2 Qbw Qae1 QUy Qxj Qbp Qad Qae Qlp Qdv QG Qaa Qaf QJ Qan Qa9 Q7C QdR QU Qay Qbc Qdb QxA QzM QP7 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagk QanF QtS QX5.
Import Qcj Qag1 QalP Qhv Qbj Qar Qam Qg5 QaX.

Import QaoU Qamx Qaea QXF QaeL Qcc Qjx QeX Qmf Qag Qac QbC Qbg QbP.
Import Qbo Qanl QmH Qnh Qvn Qah Qcm QcO QZ Qb5 QPf Qvk.
Import QanG QxW Qb0 QGu QY Qcq.
Import QYm QalQ Q8T QalD QahH.
Import QcT Qaxy Qaw9 Qam3 Qawo Qawp Qawq QawN QawO Qa4 QFL Qap Qie QgV Qjr QmK QcK Qgh QaN Qr8 QQw.

Import Qaer.

Theorem written_above_sponge {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->w2n sponge_frontier<=w2n written.
Proof.
intros M Base Root Path W.
destruct(written_allocation_origin start en gate written M Base Root Path W)as(pre & At & Ptr & _).
destruct(proj1(authorization_runtime_layout start pre written_binding M Base eq_refl At))as(top & H & Bound).
change(heap_ptr_at pre top)in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H as <-.
Qed.

Theorem recovery_cells_at_gate {F}(start en gate:state 64 F)site xs written second:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->calls_here site(strlit "recover_authority")xs ->
recovery_old_cells after_set_for gate site xs written second.
Proof.
intros M Base Root Prefix W Zero Here u b ls rt out t hp Path Enter Pair H Run Good cell Low High.
pose proof(written_above_sponge _ _ _ _ M Base Root Prefix W)as Above.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path)))as At.
destruct(written_workspace_for_gate start en gate written M Base Root Zero Prefix W)as(ws & Before & Keep).
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At)Enter)as Id.
change(b=recovery_body)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
assert(C:code e=guest_table)by exact(path_code _ _ (proj1 M) _ _ At).
assert(Floor:allocated_through (w2n cell+8)(globals e)).
{ exists hp;split;[exact H|split;[exact High|]].
destruct Pair as(h & a & d & Ptr & _ & Cap & _);unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr as <-. }
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Enter _ _ (reached_root _ _))as Full.
eapply(recovery_older_cells start e cell M Base Full Floor ltac:(lia)).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+ exact(recovery_header_older_word e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+ destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
* exact(recovery_bytes_older_word e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
* destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(recovery_nonce_older_word e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++ exact(recovery_scalar_older_word e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++ assert(Id:f=strlit "secp256k1_recover").
{ unfold recovery_pending in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;refine(recovery_curve_older_word start e pre fin q args body loc ret rr cell ws M Full Floor ltac:(lia) _ Lex Call Entry Eval Flow).
intros p z R;apply(Keep p z);exact(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Enter _ _ R).
- exact Run.
- destruct out as[r|];[exact Good|contradiction].
Qed.
End Qanm.

Module QaAn.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan QgG Qbb Qoa Qay QbX Qpf Qp9 Qhe Qcb Qad QG QZ Qaa QQ Qc8 Qbh QU Qa8 QaG Qf0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qwr QIZ QvU Qbh Qi4 QhY Qah ProtectedGlobal Qcl Qce QcK Qea Qao.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Import Qajy QaE4 Qaer Qarq QpB QNM Qau QdK QafS QeT Qa4.
Lemma witness_nibble_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached query en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy receipt_family_member (proj1 Qajy.lookup_nibble_arguments)
query en p s C ltac:(vm_compute;reflexivity) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.

Theorem witness_nibbles_preserve_word {F}(en u t:state 64 F)buf ret:
code en=guest_table ->w2n buf+64<=dimword 64 ->
(forall p v,reached query en p v ->FLOOKUP(globals v)nibble_buffer=Some(ValWord buf)) ->
reached query en nib u ->evaluate(nib,u)=(Some(panSem.Return ret),t) ->
forall a,w2n buf+64<=w2n a ->memory t a=memory u a.
Proof.
intros C Fit Ready At Run.
destruct deploy_nibble_origin as(Decl & Parents & Mark).
destruct(reached_incoming nib_header (fun _=>false)nib_name Decl Parents query en u nib C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;pose proof(witness_nibble_args en caller site args C Visit Here)as ->.
pose proof(Ready _ _ Visit)as Buffer.
destruct Enter as(vs & A & L & Tick).
change(FLOOKUP(globals caller)nibble_buffer=Some(ValWord buf))in Buffer.
cbn [trie_key_args extra.OPT_MMAP eval]in A;rewrite Buffer in A;destruct(FLOOKUP(locals caller)(strlit "key_hash32"))as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ Visit),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(nibble_output_range entry t buf(n2w 32)ret eq_refl eq_refl
ltac:(change(36<18446744073709551616);lia) ltac:(change(w2n buf+64<=dimword 64);lia) Run)as(_ & Keep)end.
intros a Cell;apply Keep;right;exact Cell.
Qed.

Definition witness_output_writer(f:funname):=bool_decide(f=strlit "decode_account_from_leaf")||bool_decide(f=strlit "keccak256").
Definition witness_mutation(f:funname):=witness_output_writer f||nib_name f.
Example witness_mutations_checked:
checked_frame_control writes_global(frame_call witness_mutation 10)witness_optional=true.
Proof. vm_compute;reflexivity. Qed.

Theorem witness_older_word {F}(en t:state 64 F)cell buf out:
code en=guest_table ->w2n buf+64<=w2n cell ->
(forall p v,reached witness_optional en p v ->FLOOKUP(globals v)nibble_buffer=Some(ValWord buf)) ->
returning_frame_calls witness_optional en (fun v=>holds(word_points_to cell(memory en cell))(memory v))witness_output_writer ->
evaluate(witness_optional,en)=(out,t) ->finish_or_error out ->memory t cell=memory en cell.
Proof.
intros C Bound Nib Writers Run Good;destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(checked_returning_heap_frame witness_optional en (word_points_to cell(memory en cell)) witness_mutation 10
witness_optional C _ witness_mutations_checked en t rv (reached_root _ _) Run eq_refl).
intros f vs b ls rt Leaf L u z ret At E Live;apply Bool.orb_true_iff in Leaf as[W|N].
+ exact(Writers f vs b ls rt W L u z ret At E Live).
+ apply bool_decide_spec in N;subst f.
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(memory z cell=memory en cell);rewrite(witness_nibbles_preserve_word en u z buf ret C ltac:(pose proof(w2n_lt cell);lia) Nib At E cell Bound);exact Live.
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr") err (witness_optional,en)t Run)as(label & e & u & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed witness_optional en (Raise(strlit "EvmErr")e)u C ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
Qed.

Import QaCd Qam3 Qanm Qcl QcK Qa1 Qap Qie QaaY QLv QQw Qa9 Qn2 QX5.
Definition witness_decoder {F}(en:state 64 F)cell:=
returning_frame_calls witness_optional en (fun v=>holds(word_points_to cell(memory en cell))(memory v))
(fun f=>bool_decide(f=strlit "decode_account_from_leaf")).

Theorem initialized_witness_word {F}(start parent gate en t:state 64 F)written cell out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate witness_optional en ->w2n written<=w2n cell ->pointer_property(above_floor(w2n cell+8))en ->
witness_decoder en cell ->evaluate(witness_optional,en)=(out,t) ->finish_or_error out ->memory t cell=memory en cell.
Proof.
intros M Base Root Prefix W At Low Floor Decoder Run Flow.
destruct(written_allocation_origin start parent gate written M Base Root Prefix W)as(pre & Alloc & Ptr & Rest).
destruct(written_nibble_workspace start pre written M Base Alloc Ptr)as(buf & Buf & Nib).
pose proof(reached_trans _ _ _ _ _ _ Rest At)as Query.
pose proof(reached_trans _ _ _ _ _ _ Alloc Query)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
refine(witness_older_word en t cell buf out C ltac:(lia)
(fun p u Visit=>Nib _ _ (reached_trans _ _ _ _ _ _ Query Visit)) _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(witness_hash_preserves_word en u z (w2n cell+8) ret C Floor _ Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|pose proof(written_above_sponge _ _ _ _ M Base Root Prefix W);lia|intros v P;exact(proj2(authorization_runtime_layout start v Qs1.account_hash M Base eq_refl (reached_trans _ _ _ _ _ _ All P)))].
Qed.
End QaAn.

Module QaDQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh Qs1 QrF Qoi Qat Qad Qae QU Qce QbN Qbr QbA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QvO Qch Qcl QcK Qdx.
Lemma source_sole_parent {F} root mark parent (start wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
mark root=false ->reached QG.entry_call start root wrapper ->code start=guest_table ->
reached root wrapper q u ->mark q=true ->
exists x,reached root wrapper parent x /\child_run parent x q u.
Proof.
intros ((D & P) & Only & _) Good Off Source C At Mark.
destruct(reached_incoming mark _ _ D P root wrapper u q (path_code _ _ C _ _ Source) Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Source Visit) Here)as I.
rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma source_fresh_destination {F} root (start wrapper caller:state 64 F)(floor:N) call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qce.writer_family)(functions guestAst)=true) ->
reached QG.entry_call start root wrapper ->output_tail_floor_check root=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code start=guest_table ->pointer_property(above_floor floor)wrapper ->
reached root wrapper call caller ->
exists dst,has_word caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table Source FloorCheck Neq Diff Fit Cs Floor At.
pose proof(path_code _ _ Cs _ _ Source)as C.
destruct(source_sole_parent root mark seq start wrapper caller call Parent Ex Off Source Cs At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(source_sole_parent root seqmark bind start wrapper mid seq Grand Gex Goff Source Cs Visit Ghit)as(en & Alloc & Step).
destruct(observed_output_floor allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(path_code _ _ C _ _ Alloc)as Ce.
unfold bind,packet_alloc_bind in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(heap_ptr_at en dst)in Old;unfold heap_ptr_at in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.


Import Qarq QaqM Qwf Qse Qwb Qab5 QbS QdK QaG QwV QTM QKG Qa5 QafS Qb7.
Theorem witness_decode_destination {F}(start en caller:state 64 F)low:
code start=guest_table ->reached QG.entry_call start witness_optional en ->
pointer_property(above_floor low)en ->reached witness_optional en decode_call caller ->
exists dst,has_word caller(strlit "a")dst /\ low<=w2n dst /\ w2n dst+56<=w2n heap_limit.
Proof.
intros C Source Floor Path;apply(source_fresh_destination witness_optional start en caller low decode_call decode_tail
(strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|assumption|reflexivity|vm_compute;discriminate].
Qed.

Import QaAn Qax QpG Qab5 Qse QwV Qan Qae Qs1 Qb7 Qp2.
Theorem witness_decoder_from_arenas {F}(start en:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k root_constants ->global_word start k) ->
reached QG.entry_call start witness_optional en ->pointer_property(above_floor(w2n cell+8))en ->
(forall v,reached witness_optional en decode_call v ->guest_arenas v) ->witness_decoder en cell.
Proof.
intros M B Constants Source Floor Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof(path_code _ _ (proj1 M) _ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl & Parents & Mark).
destruct(reached_incoming decoder_header (fun _=>false)decoder_name Decl Parents witness_optional en u decoder_body C eq_refl eq_refl At Mark)
as(site & v & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Source Visit)as All.
assert(Mat:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mat)as ->.
destruct(witness_decode_destination start en v _ (proj1 M) Source Floor Visit)as(out & A & Low & End).
pose proof(receipt_decoder_output_args v args _ ls rt out (path_code _ _ C _ _ Visit) A Here Enter)as Out.

pose proof(Arena v Visit)as Arenas.
destruct Arenas as(h & f & sc & P & O).
destruct(observed_output_floor decode_site witness_optional en v decode_call _ decoder_call_allocations C ltac:(vm_compute;reflexivity) Floor Visit eq_refl)as(hp & Heap & Old & Hi).
pose proof(proj1 P)as Ph;rewrite Heap in Ph;injection Ph as <-.

refine(older_decoder_cell start v t decode_call args decoder_body ls rt ret cell out M B All Here Enter Constants Out ltac:(lia)
ltac:(pose proof(w2n_lt heap_limit);lia) _ E).
exists hp,f,sc;split;[exact P|split;[exact O|lia]].
Qed.
End QaDQ.

Module QaE5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qan QgG Qbb Qoa Qpf Qp9 Qhe Qcb QZ Qc8 Qa8 QaG Qf0.
Import Qwr QIZ QvU Qi4 QhY Qah ProtectedGlobal Qea Qao.
Import Qajy QaE4 Qaer Qarq QpB QNM Qau QdK QafS QeT Qa4.
Import QaCd Qam3 Qanm Qa1 Qap Qie QaaY QLv QQw Qa9 Qn2 QX5.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh Qs1 QrF Qoi Qat Qad Qae QU Qce QbN Qbr QbA.
Import QvO Qch Qcl QcK Qdx.
Import alignment.
Import Qan Qp9 Qp2 Qw2 Qa1 QsM QdD QeE QbU Qap QZ QgG QaG Qf0.
Import Qwd QapG Qi4 Qie Qah Qc8.
Import QkI QCB QAd QaqM Qajy Qawh.
Import QaAn QaCd.
Import Qs1.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Open Scope N_scope.

 
Theorem witness_cell_frame {F}(en t:state 64 F)cell buf out:
code en=guest_table ->w2n buf+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->
(forall p v,reached witness_optional en p v ->FLOOKUP(globals v)nibble_buffer=Some(ValWord buf)) ->
pointer_property(above_floor(w2n cell+8))en ->
(forall v,reached query en account_hash v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier) ->
witness_decoder en cell ->
evaluate(witness_optional,en)=(out,t) ->finish_or_error out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Nib Floor Lay Decoder Run Flow.
refine(witness_older_word en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(witness_hash_preserves_word en u z (w2n cell+8) ret C Floor Lay Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|lia].
Qed.
End QaE5.

Module QaGf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo QN QJ Qaf Qaa QaP QnX Qiy QOb Qd6 QnS Qd2 Qay QhL QiC Qan QiJ.
Import QN3 Qb6 Qj8 Q3R Qeq Qag.
Import Qaaz QJL.
Open Scope N_scope.

 
Definition witness_call_site(p:prog 64):bool:=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "ws_get_account_optional")
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")
|_=>false end.
Example witness_call_outside_arena_writers:
forallb(excluded_entry witness_call_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem depth_witness_call_order {F}(en st:state 64 F) cap q:
code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en q st ->witness_call_site q=true ->scratch_order cap(globals st).
Proof.
intros Code Init To Mq.
assert(Prior:before_depth_marks en cap 0).
{ intros u sh tail At _;exact(depth_reached_order en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached depth_prepare en p s ->
(directly_safe p /\scratch_order cap(globals s)) \/excludes_site witness_call_site arena_family p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(depth_child_order en cap 0 Code Prior _ _ _ _ Path Safe Range H (N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body witness_call_site arena_family witness_call_outside_arena_writers _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step witness_call_site arena_family witness_call_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(excluded_reach _ _ witness_call_outside_arena_writers _ st _ st (path_code _ _ Code _ _ To) Bad(reached_root _ _))as E.
rewrite Mq in E;discriminate E.
Qed.

 
Theorem witness_call_scratch_cap {F}(start after depth st:state 64 F)frame q:
code start=guest_table ->reached QG.entry_call start depth_prepare depth ->
memory_globals depth=memory_globals after ->opened_child_layout after frame ->
reached depth_prepare depth q st ->witness_call_site q=true ->
exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame.
Proof.
intros C At Eq (_ & _ & r & Cr & Gap) To Mq.
destruct(reached_depth_record_order start depth C At)as(_ & rec & Name & Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as <-.
destruct(depth_witness_call_order depth st _ q(path_code _ _ C _ _ At)Order To Mq)as(fp & sp & Fp & Sp & Range).
exists sp;split;[exact Sp|lia].
Qed.

Import Parameters.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh Qs1 QrF Qoi Qat Qad Qae QU Qce QbN Qbr QbA.
Import QvO Qch Qcl QcK Qdx.
Import alignment.
Import extra.
Import Qan Qp9 Qp2 Qw2 Qa1 QsM QdD QeE QbU Qap QZ QgG QaG Qf0.
Import Qwd QapG Qi4 Qie Qah Qc8.
Import QkI QCB QAd QaqM Qajy Qawh.
Import QaCd Qs1.
Local Opaque evaluate guest_table guestAst.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).
 
Theorem witness_hash_high {F}(en u t:state 64 F)(low:N) ret:
code en=guest_table ->pointer_property(above_floor low)en ->
(forall v,reached query en account_hash v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier) ->
reached query en hash_body u ->
evaluate(hash_body,u)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n heap_limit<=w2n a ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(reached_incoming sponge_header (fun _=>false)sponge_name Decl Parents query en u hash_body C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply exact_account_hash in Mat;subst site;cbn [calls_here]in Here;destruct Here as[_ <-].
destruct(witness_hash_destination en caller _ C Initial Visit)as(dst & Out & Low & End).
destruct(Layout _ Visit)as(St & Pad & As_ & Ap & Rs & Rp).
destruct Enter as(vs & A & L & Tick).
change(extra.OPT_MMAP(eval caller)account_hash_args=Some vs)in A;cbn [account_hash_args extra.OPT_MMAP eval]in A;unfold has_word in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ Visit),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
intros a Floor Pos;pose proof(w2n_lt a)as HLa.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address dst 20 ret
(path_code _ _ C _ _ Visit) St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia) As_ Ap
ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.

Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh Qs1 QrF Qoi Qat Qad Qae QU Qce QbN Qbr QbA.
Import QvO Qb6 Qch QuB Qcl QcK Qdx.
Import panSem.
Import Qae Qat QN QU.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau QeC.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Import QlO Qmm QhJ.
Import QmI.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qbc Qiu Qkt QG Qak Qav.

Import QhL.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import Qah QcB.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import QmK Qp2 QgG.
Import Qs1 QadT QsM QdD QeE QaG Qa1 Qjw Qm1 Qp8 Qa4.
Import list.
Import QaaT QvO Qao QY.
Import QT QN QJ Qaf Qan QgG Qbb Qoa Qay QbX Qpf Qp9 Qhe Qcb QG Qaa QQ Qc8 Qbh QU Qa8 QaG Qf0.
Import Qae Qwb QbS QrF Qai QbN Qse QpG QfE Qp2.
Import QhF Qwf QIy Qbt QG5 Qh1 QaS Qak QasT Qe0 Qax QZ Qad Qav.
Import SourceSemantics.
Import QsR Qco Qax Qa4 Qaa Qnh Q4Q Qjw.

Import Qch Qdx Qdy QfE.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam QZ.
Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE QcE QeN.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import QjZ Qej QbH Qqk.
Import Qfe Qa0 Qhk QaR.
Import Qjx Qcc Qbp QG5 QbG QeX Qbt Qan Qaf Qag Qbo Qh8.
Import QhN Qao4 QnX Qa3 QgG Qbn.
Import Qaw3.
Import QaAH QtR.
Import Qao QY Qce Qbv QaS QaoA QMp QdV Qbb Qcb Qhe Qpf Qab QIy Qqt QcU.
Import Qai.
Import Qb6 QdP Qs2 Qah.
Import Base.
Import QjM QI1 Qde Qdn Qlf Qcb Qb6 Qcg QaP Qai QaN Qah Qay QeK QQ QG QJ Qaf QN QT Qbc Qab Qaa Qak Qav Qad Qax Qae Qap QcJ Qatd QvF.
Import Qs1.
Import ffi.
Import QvA Qb5 QrM.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL.
Import QDN Qvd QsN Qev Qee QaU Qag Qac.
Import QpP QoA.
Import QaS Qco Qau QeW Qbs Qaf QG.
Import Qao.
Import Qah Qcm Qbo QbG Qbt Qan Qa4.
Import QeS QrK Qoe Qck Qx7 QmT.
Import QoU Qbm QgG QEs QcY Qab.
Import QFs.
Import QOA QcD Q1x Qjx Q3j QeX Quk Qbp Qcc Q8a QbC Qaq QaC QaI QkW Qd2 Qca.
Import QhG QGQ Q2b Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4D.
Import Qe0 QPf QKR.
Import Qlx.
Import QtR Qnh Qo8 Qaa.
Import QBM QBN.
Import QIy Qbv Qqt QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6J.
Import Qpf.
Import QCG QmH.
Import Qvn QF1 QGk Qn2.
Import QG5.
Import Qagx Qcr Qe9 Qqk Qal3 Qa5 Qbs Qab5 QpG QaoP QhF Qaot.
Import Qcb Qfg Qe3 Qb6 QaaT QaG.
Import QbN QeY QaL QrF QaBB Qay.
Import words alignment.
Import QN Qae Qat QQ QJ QG Qaa QaV QmK Qp2 QgG Qay QnQ Qq4 Qan QbR Qe8 QeU Qad Qaf QbG Qcx.
Import QT Qbm QU QhL QgZ.
Import Qadc QaDM QrF.
Lemma witness_sole_parent_ws {F} mark parent (wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)ws_optional=true ->
mark ws_optional=false ->collect_sites(immediate_mark mark)ws_optional=[parent] ->code wrapper=guest_table ->
reached ws_optional wrapper q u ->mark q=true ->
exists x,reached ws_optional wrapper parent x /\child_run parent x q u.
Proof.
intros ((D & P) & Only & _) Good Off Empty C At Mark.
destruct(reached_incoming mark _ _ D P ws_optional wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Visit Here)as I.
unfold guest_sites in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map (collect_decl(immediate_mark mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[<-|[]]];exists x;auto.
Qed.

Example ws_decode_parent_checks:
excludes_site(disallowed_parent decode_site(immediate_mark decode_site))(fun _=>true)ws_optional=true /\
decode_site ws_optional=false /\collect_sites(immediate_mark decode_site)ws_optional=[decode_seq].
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma witness_direct_decoder_sp {F}(e u:state 64 F):
code e=guest_table ->reached ws_optional e decode_call u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals e)(strlit "scratch_ptr").
Proof.
intros C At.
destruct ws_decode_parent_checks as(Good & Off & Empty).
destruct(witness_sole_parent_ws decode_site decode_seq e u decode_call(proj1 decode_sources)Good Off Empty C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
exact(caller_prefix_key _ _ _(proj1 predecode_key_checks)_ _ _ _(spine_caller_path _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks)e m decode_seq C Visit eq_refl)C(proj2 predecode_key_checks)).
Qed.

Import Qarq QaqM Qwf Qwb QbS QdK QTM QKG Qa5 QafS.
Import QaAn Qse QwV Qs1 Qb7.
Import QrF Qb6 Qah Qab5 Qp2 Qav Qak QaG QQ QG5 Qcb Qai QaDM Qaf QfE Qan QJ Qaa QN Qad Qa4 QG Qao Qe3 QaBC QaE1 Qae Qfg.
Import QaDQ QPi Qaot QaoP QpG Qax.

 
Theorem witness_decoder_high {F}(start en:state 64 F)cell(sp:word 64):
mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k root_constants ->global_word start k) ->
reached QG.entry_call start witness_optional en ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n cell ->scratchStart<=w2n cell ->
(forall v,reached witness_optional en decode_call v ->guest_arenas v) ->witness_decoder en cell.
Proof.
intros M B Constants Source Sp Cap Start Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof(path_code _ _ (proj1 M) _ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl & Parents & Mark).
destruct(reached_incoming decoder_header (fun _=>false)decoder_name Decl Parents witness_optional en u decoder_body C eq_refl eq_refl At Mark)
as(site & v & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Source Visit)as All.
assert(Mat:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mat)as ->.
assert(Lane:=initialized_lane_room start v decode_call args _ ls rt M B All Here Enter).
destruct(Arena v Visit)as(h & fp & sc & P & O).
assert(Room:decoder_entry_room(set_locals ls(dec_clock v))cell).
{ apply(decoder_room_globals v);[reflexivity|].
exists h,fp,sc;split;[exact P|split;[exact O|]].
pose proof(proj2(proj2 P))as S;rewrite(witness_direct_decoder_sp en v C Visit),Sp in S;injection S as <-;exact Cap. }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock v))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
exact(initialized_decoder_field_width start v field_state decode_call args _ ls rt i e val (proj1 M) Constants All Here Enter Seen Read). }
exact(decoder_entry_frame start v t decode_call args decoder_body ls rt _ cell M B All Here Enter Start Room Fields E I).
Qed.

Import QaE5.
 
Theorem witness_high_cell_frame {F}(en t:state 64 F)cell buf out(low:N):
code en=guest_table ->w2n buf+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n heap_limit<=w2n cell ->
(forall p v,reached witness_optional en p v ->FLOOKUP(globals v)nibble_buffer=Some(ValWord buf)) ->
pointer_property(above_floor low)en ->
(forall v,reached query en account_hash v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier) ->
witness_decoder en cell ->
evaluate(witness_optional,en)=(out,t) ->finish_or_error out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Hl Nib Floor Lay Decoder Run Flow.
refine(witness_older_word en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[exact(witness_hash_high en u z low ret C Floor Lay Visit E cell Sp Hl)|exact Live].
Qed.
End QaGf.

Module QBn.
Import QbL Qb7 QgN QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QdB Qhh QaQ Qbk QfC Qbfp Qbfq QaK Qco QaL Qd2 Qjp Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qak QU Qad Qae Qai QbS Qaq QgC QaS Qu0 Qbg Qbs Qab Qmz Qam.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition startup_geometry {F}(en:state 64 F) child :=
active_child en child /\frame_record child /\empty_word en /\
exists rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.

Definition snapshot_cells {F}(s t:state 64 F):=globals t=globals s /\forall rec,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a.
Theorem registered_prepared_driver input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock t ->active_child s child ->
let registered:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
registered s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
exists launch en mid rv head last out,
reached prepared s process_launch_tail launch /\
reached process_launch_tail launch (function_body guestFn_frame_start)en /\state_frame en=state_frame launch /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail launch driver head /\state_frame head=state_frame mid /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\lower<=clock last /\state_frame t=state_frame last /\
(exists hp,table_heap_frame s launch hp hp /\snapshot_cells s launch) /\registered en /\(forall b len a,owns b len ->contained_word b len a ->memory en a=memory s a) /\
gas_cell en child 112=gas_cell s child 112 /\startup_geometry en child /\
(quiet_system_message en child ->registered head /\forall b len a,owns b len ->contained_word b len a ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev registered Init Owned Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared s) Run)
as(launch & launched & Path & Visit & _ & Actual).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Actual)as(z & Back & Frame);rewrite Run in Back;injection Back as <-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(reached_return_time _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(snapshot_older_words input ctxt s0 k lower s launch D U P At ltac:(lia) Path)as(Names & Keep).
assert(Active:active_child launch child)by(unfold active_child;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Root.
destruct(launch_driver_older_words input ctxt s0 k lower launch launched child D U P Root ltac:(lia) Active Actual)
as(en & mid & rv & head & last & out & Entry & In & InitRun & Head & HeadFrame & Drive & End & _).
pose proof(reached_return_time _ _ _ _ Head)as TDrive;rewrite Actual,Drive in TDrive;cbn[snd]in TDrive.
pose proof(proj1 Init)as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
assert(Hp:heap_ptr_at launch hp)by(unfold heap_ptr_at;now rewrite Names).
assert(HF:table_heap_frame s launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
- exact(reached_domain _ _ _ _ Visit).
- exact(Qbg.reached_byte_order _ _ _ _ Visit).
- intros a Bound;apply Keep;change(w2n hp<=scratchStart)in High;lia. }
assert(Reg:registered launch).
{ refine(registered_table_heap_frame s launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Init Owned Room HF _ _);now rewrite Names. }
assert(RegEn:registered en)by(exact(registered_message_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ In Reg)).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a Region [_ Small];pose proof(proj2(proj2(Fits b len Region)));transitivity(memory launch a);[exact(f_equal(fun z=>memory z a)In)|].
exact(table_older_words _ _ _ _ HF a ltac:(lia)). }
assert(Cells:snapshot_cells s launch).
{ split;[exact Names|]. intros rec Cur a Away.
destruct(before_mark_state _ _ _ _ _ Path)as(atmark & Prefix & Data).
destruct(snapshot_effect s atmark rec (proj1 Ms) Cur Prefix)as(_ & Words).
rewrite <-(f_equal fst Data:memory atmark=memory launch);exact(Words a Away). }
exists launch,en,mid,rv,head,last,out;split;[exact Visit|split;[exact Entry|split;[exact In|split;[exact InitRun|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[lia|split;[exact(eq_trans Frame End)|split;[exact(ex_intro _ hp(conj HF Cells))|split;[exact RegEn|split;[exact W|]]]]]]]]]]]].
destruct(initialized_launch_record input ctxt s0 k lower launch child D U P Root ltac:(lia) Active)
as(rec & Fr & Cur & Floor & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root Entry)as RootEn.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call _ en(strlit "evm_empty") D RootEn ltac:(cbn;auto))as Empty.
assert(EvEn:active_child en child)by(change(active_child(state_frame en)child);now rewrite In).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(state_frame en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(CurS:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite <-Names).
split.
{ destruct(before_mark_state _ _ _ _ _ Path)as(atmark & Prefix & Data).
destruct(snapshot_effect _ _ _ (proj1 Ms) CurS Prefix)as(_ & Kept).
transitivity(gas_cell launch child 112);[exact(f_equal(fun z=>gas_cell z child 112)In)|].
pose proof(f_equal fst Data:memory atmark=memory launch)as Mem;unfold gas_cell;rewrite <-Mem;apply Kept.
intro Bad;apply(f_equal w2n)in Bad.
assert(Fit:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
rewrite !frame_slot_offset in Bad by lia;lia. }
split;[exact(conj EvEn(conj Fr(conj Empty(ex_intro _ rec(conj CurEn(conj Floor Gap))))))|intro Quiet].
destruct(registered_quiet_start en mid child rec rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M RootEn) Empty EvEn CurEn Fr Floor Gap Quiet RegEn Owned Room InitRun)as(RegMid & Words).
split;[exact(registered_message_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HeadFrame RegMid)|].
intros b len a Region Small;transitivity(memory mid a);[exact(f_equal(fun z=>memory z a)HeadFrame)|].
exact(eq_trans(Words b len a Region Small)(W b len a Region Small)).
Qed.
End QBn.

Module QdE.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qao Qml QbZ QcC QaA Qau Qcz Qai.
Open Scope N_scope.

Lemma returning_transaction_strict_clock {F}(en t:state 64 F)rv:
evaluate(tx_body,en)=(Some(panSem.Return rv),t) ->clock t<clock en.
Proof.
intros Run;change tx_body with (Seq QcC.fresh_tx_call (transaction_after_fresh false))in Run.
destruct(returning_sequence QcC.fresh_tx_call (transaction_after_fresh false) en t rv eq_refl Run)as(mid & Fresh & Rest).
pose proof(evaluate_clock _ _ _ _ Rest)as Later.
pose proof(returned_discard_has_clock _ _ _ _ Fresh)as Positive.
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & val & z & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock t<=clock z)in Later;lia.
Qed.
Lemma raised_transaction_cut {F} root(start:state 64 F)lower:
unpaired_releases_from root start lower ->saved_pair_words root start lower ->
unpaired_releases_from root start (lower+1) /\ saved_pair_words root start (lower+1).
Proof.
intros U P;split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia) A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia) X Y).
Qed.
End QdE.

Module Q8D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ QeA Qc7 Qeq Qa5 QaS QawJ QgM Qhh QaQ QgX QrN Qaw Qbl Qas QfU Qad QpZ QX4 QY Qab QZ Qbk Qfm Qae Qai QdE Qak QT QN QU.
Import QaJ Qar Qbe QaH Qbi QiI QdB.
Open Scope N_scope.

Lemma runtime_access_handles {F}(s:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->
exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Group & _) i I.
assert(Row:exists row,List.In row message_access_rows /\record_offset row=i).
{ destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|
exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]. }
destruct Row as(row & R & <-);destruct(row_binding_member _ _ _ _ _ Warm R)as(pre & item & post & Eq & ((Dom & Field) & _)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group item Member)as((Base & Width & Stride & Live) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Stride (table_address item) 88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
exists(table_address item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.

Section RegisteredTail.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).



End RegisteredTail.

Theorem registered_process_return_reached input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached QG.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,heap_ptr_at en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,reached process_body en process_child_tail after ->table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
registered last /\forall a,watch a ->memory last a=memory after a) ->
registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Name MsgEnd Span Before (Group & Catalog) Tail.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(process_heap_after_open input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia) Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower process_child_tail after msg packet).
{ destruct Origin as(site & ls & ret & R & E & V & T & Local & Heap & To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(registered_table_heap_frame en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog) PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
destruct(Tail after last hp Visit Frame Keys OriginAfter
(reached_trans _ _ _ _ _ _ Root Visit) Exec Time Cur Child Named Layout Saved Link (Handles(runtime_access_handles en bs tx msg fence first owns Group)) MsgEnd Span After)as(Result & Keep).
split;[exact(registered_message_frame last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Result)|].
intros a W;transitivity(memory last a);[exact(f_equal(fun z=>memory z a)Exit)|rewrite (Keep a W);apply(table_older_words _ _ _ _ Frame)].
exact(Before hp Ptr a W).
Qed.

Theorem registered_process_return_for input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached QG.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,heap_ptr_at en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
registered last /\forall a,watch a ->memory last a=memory after a) ->
registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Name End Span Before Init Tail.
refine(registered_process_return_reached input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Name End Span Before Init _).
intros after last hp _;exact(Tail after last hp).
Qed.
End Q8D.

Module Qcxj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaL Qcv QUV QN QT Qd2 QaS QQ QoP Qeq Qc7 Qag QG Qaf Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaT Qaa Qeu QZT Qajx.
Lemma decl_return_read_exit {F} root (start:state 64 F) key sh e q (s t:state 64 F) v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\state_frame t=state_frame u.
Proof.
intros At E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & X & B & Exit).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At E)as(y & z & Y & R & Call & _).
rewrite X in Y;injection Y as <-;rewrite B in Call;injection Call as <-.
exists x,u;split;[exact X|split;[exact R|split;[exact B|rewrite Exit;reflexivity]]].
Qed.
End Qcxj.

Module QaLg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaL Qcv QUV QN QT Qd2 QaS QQ QoP Qeq Qc7 Qag QG Qaf Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaT Qaa Qeu QZT.
Import Qcxj QuV Qad4 Qpj Qazf Qajx Qbz Qca QhD QgC QaW QaA QaB6 QY Qavy Qk3 Qeq QQ QbG Qab.
Import Qbn QU QaX Qad Qae QaK Qaj Qar Q1R Qal7 Qam QZ.


Lemma catch_read_locals {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(catch_prepare,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,state_frame en=state_frame s /\ reached catch_prepare s depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
state_frame handler=state_frame failed /\(forall key,key<>strlit "perr" ->FLOOKUP(locals handler)key=FLOOKUP(locals s)key) /\ reached catch_prepare s prep_handler handler /\
evaluate(prep_handler,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold catch_prepare in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End QaLg.

Module QFU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaL Qcv QUV QN QT Qd2 QaS QQ QoP Qeq Qc7 Qag QG Qaf Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaT Qaa Qeu QZT.
Import Qcxj QuV Qad4 Qpj Qazf Qajx Qbz Qca QhD QgC QaW QaA QaB6 QY Qavy Qk3 Qeq QQ QbG Qab.
Import Qbn QU QaX Qad Qae QaK Qaj Qar Q1R Qal7 Qam QZ.
Import Qc9 QAh QeA QPI Qh0.
Lemma snapshot_catch_saved_reservoir {F}(s t:state 64 F) ret msg:
has_word s(strlit "msg")msg -> code s=guest_table ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s catch_prepare caller /\state_frame caller=state_frame s /\snapshot_matches caller /\has_word caller(strlit "msg")msg /\(exists bank,has_word caller(strlit "prep_reservoir")bank /\gas_cell s msg 48=Word bank) /\
evaluate(catch_prepare,caller)=(Some(panSem.Return ret),last) /\ state_frame t=state_frame last.
Proof.
intros Nm C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s prep_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run prep_guard snapshot_arm panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s snapshot_arm s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & A & L & _ & Snap & R & E & M & Clock).
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as <- <-|discriminate Snap].
pose proof E as Bound.
destruct(decl_return_read_exit _ _ _ _ _ _ _ _ _ R E)as(loaded & u & LoadedValue & R1 & B & Mu).
destruct(decl_return_read_exit _ _ _ _ _ _ _ _ _ R1 B)as(v1 & z & _ & R2 & H & Mz).
assert(Shape:shape_of loaded=One).
{ unfold reservoir_binding in Bound.
rewrite evaluate_eqn in Bound;cbn[evaluate_body]in Bound;rewrite LoadedValue in Bound;lazymatch type of Bound with context[if bool_decide ?cond then _ else _]=>destruct(bool_decide cond)eqn:Sh end;[apply bool_decide_spec in Sh;symmetry;exact Sh|discriminate Bound]. }
destruct(shaped_one loaded Shape)as[bank ->].
destruct(local_field_pointer _ (strlit "msg")48 bank LoadedValue)as(base & Named & Saved).
assert(Id:base=msg).
{ unfold has_word in Named,Nm;cbn[set_var set_locals dec_clock locals]in Named;rewrite FLOOKUP_UPDATE in Named;change(FLOOKUP(locals s)(strlit "msg")=Some(ValWord base))in Named;rewrite Nm in Named;now injection Named. }
subst base.
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[|split;[|split;[exact H|congruence]]]]]].
all:unfold snapshot_matches,has_word in *;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;auto;try exact(eq_sym J).
all:exists bank;split;[reflexivity|exact Saved].
Qed.
Import QaLg.
Definition saved_reservoir {F}(s handler:state 64 F)msg:=
exists bank,has_word handler(strlit "prep_reservoir")bank /\gas_cell s msg 48=Word bank.

Lemma saved_child_preparation_path {F}(s t:state 64 F)ret msg:
code s=guest_table ->has_word s(strlit "msg")msg ->evaluate(process_child_tail,s)=(Some(panSem.Return ret),t) ->
journal_child_exit false s s t ret \/exists raised depth finish val,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
evaluate(depth_prepare,depth)=(preparation_outcome raised val,finish) /\
(if raised then exists h last,reached process_child_tail s prep_handler h /\state_frame h=state_frame finish /\
evaluate(prep_handler,h)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\saved_reservoir s h msg /\
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->snapshot_matches h)
else child_prepare_exit false s finish t ret).
Proof.
intros C Msg Run;destruct(journal_child_preparation_path_with_outcome s t ret C Run)
as[Skip|([] & d & fail & v & Prep & To & Eq & Body & Result & Outcome)].
- now left.
- destruct(snapshot_catch_saved_reservoir s t ret msg Msg C(Outcome eq_refl))
as(caller & last & At & Frame & Snap & Named & (bank & Name & Cell) & Catch & End).
destruct(catch_read_locals caller last ret (path_code _ _ C _ _ At)Catch)
as(depth & finish & exn & h & Entry & In & Throw & H & Loc & Handler & Back).
right;exists true,depth,finish,exn;split;[exact Prep|split;[exact(reached_trans _ _ _ _ _ _ At In)|]].
assert(Fr:state_frame depth=state_frame s)by congruence.
split;[change(memory_globals(state_frame depth)=memory_globals s);rewrite Fr;reflexivity|split;[exact Throw|]].
exists h,last;split;[exact(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ At Handler))|].
split;[exact H|split;[exact Back|split;[exact End|split]]].
+ unfold has_word in Msg,Named;rewrite Loc by discriminate;congruence.
+ split;[exists bank;split;[unfold has_word;rewrite Loc by discriminate;exact Name|exact Cell]|].
intro Kept;unfold snapshot_matches in *;rewrite Loc by discriminate;rewrite Snap,
(f_equal (@globals _ _) H:globals h=globals finish),Kept,(f_equal (@globals _ _) Frame:globals caller=globals s);reflexivity.
- right;exists false,d,fail,v;exact(conj Prep(conj To(conj Eq(conj Body Result)))).
Qed.
End QFU.

Module QcPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qaq QQ QN QT QU QY Qlu QZ Qfd QfH Qca QbL QsN Qad QaG Qab Qas0 Qb19 QaW Qah Qe6 Qbz QaK.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QfC Qac QBb Qjy Qvd Qcu Qee Qag.
Import QcON QRF.
Theorem quiet_start_scratch_vector {F}(s t:state 64 F) ev rec ret:
mapped s ->empty_word s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratch_log_vector_from s ev (w2n rec+104) ->
quiet_system_message s ev ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
scratch_log_vector_from t ev (w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Q Run.
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
apply(scratch_vector_same last t ev _ (f_equal fst End)).
enough(B:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\scratch_log_vector_from before ev (w2n rec+104))
by(exact(tail_scratch_vector before last ev rec ret Fr (proj1 B)(proj2 B) Tail)).
destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body))as Data.
split;[rewrite(f_equal snd Data:globals before=globals s);exact Cur|exact(scratch_vector_same s before ev _ (f_equal fst Data) Live)].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body)as Same.
pose proof(eq_trans(f_equal (@memory_globals F) Hst) Same)as Data.
assert(Es:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal snd Data:globals st=globals s);exact Ev).
assert(Cs:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Data:globals st=globals s);exact Cur).
assert(Em:empty_word st)by(unfold empty_word;rewrite(f_equal snd Data:globals st=globals s);exact Empty).
split;[rewrite(f_equal (@globals _ _) Res:globals before=globals u);exact(proj1(proj2(handler_stops_pc st u ev rec rv (proj1 Mst) Es Cs Hand)))|].
exact(scratch_vector_same u before ev _ (f_equal memory Res)
(exception_scratch_vector st u ev rec err rv Mst Em Fr Es Cs (scratch_vector_same s st ev _ (f_equal fst Data) Live) Loc Hand)).
Qed.
End QcPc.

Module QB7.
Import Qjy.
Import QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qhh QaQ QBn QuV Q8D QgM Qaw Qbl Qas QfU Qfm Qam Qeq Qc7 QiI Qbk Qad QY QZ Qae QPI QAh QgC Qh0 Qajx QfC QaK Qco QaL Qd2 Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qab QaS QeA QU Qak Qai Qbg Qbs QdE ProtectedGlobal Qah QaW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition preparation_or_driver_writer {F}(after:state 64 F)(p:prog 64)(en:state 64 F) frame r:Prop:=
(p=depth_prepare /\memory_globals en=memory_globals after /\exists raised v,r=preparation_outcome raised v) \/
((p=driver \/p=function_body guestFn_frame_start /\~quiet_system_message en frame /\startup_geometry en frame) /\exists v,r=Some(panSem.Return v)).




Section Child.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\len=receipt_region_size bo arr)).



End Child.

Import QFU.
Import Qav QbjL QbhD Qcu QdM QeH.
Import QcPc QRF.
Theorem registered_child_return_with_link (track:Prop)(Q:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Q after ->
(forall s t,state_frame t=state_frame s ->Q s ->Q t) ->
(forall s t h,registered s ->table_heap_frame s t h h ->snapshot_cells s t ->Q s ->Q t) ->
(forall st,Q st ->track ->placed_stack st frame /\gas_cell st frame 16=Word(n2w 0)) ->
(forall st rec,Q st ->track ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->scratch_log_vector_from st frame (w2n rec+104)) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall p en r z,preparation_or_driver_writer after p en frame r ->reached process_child_tail after p en ->evaluate(p,en)=(r,z) ->
lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->(track ->p=function_body guestFn_frame_start ->gas_cell en frame 112=Word msg) ->((p=depth_prepare \/p=function_body guestFn_frame_start) ->Q en) ->(track ->p=driver ->driver_stack_placed en /\continuation_log_vector en frame /\gas_cell en frame 16=Word(n2w 0) /\active_child en frame /\gas_cell en frame 112=Word msg) ->registered en ->(registered z /\forall a,watch a ->memory z a=memory en a) /\(track ->p=depth_prepare ->gas_cell z frame 112=Word msg) /\(p=depth_prepare ->Q z) /\(track ->p=function_body guestFn_frame_start ->(forall a,startup_observed_field frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->scratch_log_vector_from z frame (w2n rec+104)))) ->
(forall depth finish v handler done,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
reached process_child_tail after prep_handler handler ->state_frame handler=state_frame finish ->
FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->snapshot_matches handler) ->
saved_reservoir after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->
evaluate(prep_handler,handler)=(Some(panSem.Return(ValWord frame)),done) ->
registered handler ->registered done /\forall a,watch a ->memory done a=memory handler a) ->
registered last /\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init InitQ LiftQ HeapQ StackQ VectorQ Away Sites HandlerSite.
set(Good:=fun s=>registered s /\forall a,watch a ->memory s a=memory after a).
assert(Initial:Good after)by(split;[exact Init|reflexivity]).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(Exit:forall s t,state_frame t=state_frame s ->Good s ->Good t).
{ intros s t Fm [Reg W];split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)Fm)(W a A)). }
assert(Pass:forall p en r z,preparation_or_driver_writer after p en frame r ->reached process_child_tail after p en ->
evaluate(p,en)=(r,z) ->(track ->p=function_body guestFn_frame_start ->gas_cell en frame 112=Word msg) ->((p=depth_prepare \/p=function_body guestFn_frame_start) ->Q en) ->(track ->p=driver ->driver_stack_placed en /\continuation_log_vector en frame /\gas_cell en frame 16=Word(n2w 0) /\active_child en frame /\gas_cell en frame 112=Word msg) ->Good en ->Good z /\(track ->p=depth_prepare ->gas_cell z frame 112=Word msg) /\(p=depth_prepare ->Q z) /\(track ->p=function_body guestFn_frame_start ->(forall a,startup_observed_field frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->scratch_log_vector_from z frame (w2n rec+104)))).
{ intros p en r z Kind To Ev StartLink Extra Placed [Reg W].
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,Ev in T;cbn[snd]in T.
destruct(Sites p en r z Kind To Ev ltac:(lia) W StartLink Extra Placed Reg)as((End & Same) & SavedLink);split;[|exact SavedLink].
split;[exact End|intros a A;exact(eq_trans(Same a A)(W a A))]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte ((Group & Cat) & W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat) Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(MoveQ:forall s t,registered s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Reg Eq Dom Byte Qs.
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(HeapQ s t h Reg _ (conj Gl (fun _ _ a _=>f_equal(fun m=>m a)Mem)) Qs);constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
assert(Prepared:forall post,reached process_child_tail after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->(track ->gas_cell post frame 112=Word msg) ->Q post ->Good post ->Good last).
{ intros post To Ev Active PostLink PostQ (Reg & W).
destruct(registered_prepared_driver input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (reached_trans _ _ _ _ _ _ Root To) Cut Active Reg Owned Room Ev)
as(launch & en & mid & rv & head & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & MessageLink & Geometry & Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(G:Good en).
{ split;[exact RegEn|intros a A;destruct(Away a A)as(b & len & R & Fit);exact(eq_trans(Older b len a R Fit)(W a A))]. }
assert(Qen:Q en)by exact(LiftQ launch en In (HeapQ post launch h Reg HF Cells PostQ)).
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof Geometry as(ActiveEn & Fr & Empty & rec & Name & Low & Gap).
assert(StackEn:track ->startup_stack en frame rec)by(intro Yes;exact(conj ActiveEn(conj Name(conj Empty(proj1(StackQ en Qen Yes)))))).
assert(NameHead:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal (@globals _ _) Fh:globals head=globals mid);exact(startup_continuation en mid rec rv Me Name InitRun). }
assert(HeightField:operand_stack_field frame (frame+n2w 16)%w)by(exists 16;split;[cbn;auto|reflexivity]).
assert(HeadFields:(forall a,startup_observed_field frame a ->memory mid a=memory en a) ->track ->
gas_cell head frame 16=Word(n2w 0) /\active_child head frame /\gas_cell head frame 112=Word msg).
{ intros Keep Yes;split.
- change(gas_cell(state_frame head)frame 16=Word(n2w 0));rewrite Fh.
exact(eq_trans(Keep _ (or_introl HeightField))(proj2(StackQ en Qen Yes))).
- split;[change(active_child(state_frame head)frame);rewrite Fh;exact(startup_active_child en mid frame rv Me ActiveEn InitRun)|].
change(gas_cell(state_frame head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(Keep _ (or_intror eq_refl))(eq_trans MessageLink(PostLink Yes))). }
assert(Gh:Good head /\(track ->driver_stack_placed head /\continuation_log_vector head frame /\gas_cell head frame 16=Word(n2w 0) /\active_child head frame /\gas_cell head frame 112=Word msg)).
{ destruct(classic(quiet_system_message en frame))as[IsQuiet|NQ].
- split.
+ destruct(Quiet IsQuiet)as(R & K);split;[exact R|intros a A;destruct(Away a A)as(b & len & Rb & Fit);
exact(eq_trans(K b len a Rb Fit)(W a A))].
+ intro Yes;split.
2:{ split.
2:{ apply HeadFields;[|exact Yes]. intros a Field.
apply(proj2(quiet_start_table_words en mid frame rec rv Me Empty ActiveEn Name Fr Gap IsQuiet InitRun)).
exact(proj1(startup_field_offset frame rec a Fr Gap Field)). }
exists rec;exact(conj NameHead(conj Low(scratch_vector_same mid head frame _ (f_equal memory Fh)
(quiet_start_scratch_vector en mid frame rec rv Me Empty Fr ActiveEn Name (VectorQ en rec Qen Yes Name) IsQuiet InitRun)))). }
exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(startup_stack(state_frame head)frame rec);rewrite Fh.
exact(quiet_start_stack en mid frame rec rv Me Fr Gap (StackEn Yes) IsQuiet InitRun).
- assert(Writer:preparation_or_driver_writer after (function_body guestFn_frame_start) en frame (Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
destruct(Pass _ en _ mid Writer (reached_trans _ _ _ _ _ _ ToLaunch Entry) InitRun
(fun T _=>eq_trans MessageLink(PostLink T)) (fun _=>Qen) ltac:(intros _ Eq;discriminate) G)
as(Gmid & _ & _ & Fields).
split;[exact(Exit mid head Fh Gmid)|intro Yes].
split.
2:{ split;[exists rec;exact(conj NameHead(conj Low(scratch_vector_same mid head frame _ (f_equal memory Fh)(proj2(Fields Yes eq_refl)rec Name))))|].
exact(HeadFields (proj1(Fields Yes eq_refl)) Yes). }
exact(start_driver_stack_layout start en mid head lower frame rec rv M (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToLaunch Head))
(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive)) Fh Me (StackEn Yes) Fr Low Gap InitRun (fun a Fld=>proj1(Fields Yes eq_refl) a (or_introl Fld))). }
apply(Exit finish last Fend);refine(proj1(Pass driver head (Some(panSem.Return out)) finish _ (reached_trans _ _ _ _ _ _ ToLaunch Head) Drive ltac:(intros _ Bad;discriminate Bad) ltac:(intros [Bad|Bad];discriminate Bad) (fun T _=>proj2 Gh T)(proj1 Gh))).
right;split;[now left|eexists;reflexivity]. }
pose proof(proj1(proj2 Layout))as Active.
change(Good last).
destruct(saved_child_preparation_path after last (ValWord frame)msg(proj1 Ma) Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold active_child;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ intro _T;unfold gas_cell;rewrite(f_equal fst Same:memory post=memory after);exact Link.
+ exact(MoveQ after post Init Same (reached_domain _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At) InitQ).
+ exact(Move after post Ma Same (reached_domain _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At) Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
assert(Kind:preparation_or_driver_writer after depth_prepare depth frame (preparation_outcome raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
destruct(Pass _ _ _ _ Kind Depth Body ltac:(intros _ Bad;discriminate Bad) (fun _=>MoveQ after depth Init Eq Dom Byte InitQ) ltac:(intros _ Bad;discriminate Bad) Gd)as(Gf & DepthLink & Qfinish & _).
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
destruct(Exit finish handler Same Gf)as(RegH & WordsH).
destruct(HandlerSite depth finish v handler done Depth Eq Body Entry Same Msg Snap SavedBank WordsH Handler RegH)as(RegD & WordsD).
apply(Exit done last End);split;[exact RegD|intros a W;exact(eq_trans(WordsD a W)(WordsH a W))].
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold active_child;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
* intro T;unfold gas_cell;rewrite(f_equal fst Same:memory post=memory finish);exact(DepthLink T eq_refl).
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(MoveQ finish post (proj1 Gf) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(Move finish post (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.

Theorem registered_child_return_with_reservoir input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall p en r z,preparation_or_driver_writer after p en frame r ->reached process_child_tail after p en ->evaluate(p,en)=(r,z) ->
lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->registered en ->registered z /\forall a,watch a ->memory z a=memory en a) ->
(forall depth finish v handler done,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
reached process_child_tail after prep_handler handler ->state_frame handler=state_frame finish ->
FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->snapshot_matches handler) ->
saved_reservoir after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->
evaluate(prep_handler,handler)=(Some(panSem.Return(ValWord frame)),done) ->
registered handler ->registered done /\forall a,watch a ->memory done a=memory handler a) ->
registered last /\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(registered_child_return_with_link False (fun _=>True) input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Logic.I (fun _ _ _ _=>Logic.I) (fun _ _ _ _ _ _ _=>Logic.I) (fun _ _ Bad=>False_rect _ Bad) (fun _ _ _ Bad=>False_rect _ Bad) Away _ Handler).
intros p en r z Kind To Ev T W _ _ _ Reg;split;[exact(Sites p en r z Kind To Ev T W Reg)|split;[intros []|split;[intros _;exact Logic.I|intros []]]].
Qed.

Theorem registered_child_return_for input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall p en r z,preparation_or_driver_writer after p en frame r ->reached process_child_tail after p en ->evaluate(p,en)=(r,z) ->
lower<=clock z ->registered en ->registered z /\forall a,watch a ->memory z a=memory en a) ->
(forall depth finish v handler done,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
reached process_child_tail after prep_handler handler ->state_frame handler=state_frame finish ->
FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->snapshot_matches handler) ->
evaluate(prep_handler,handler)=(Some(panSem.Return(ValWord frame)),done) ->
registered handler ->registered done /\forall a,watch a ->memory done a=memory handler a) ->
registered last /\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(registered_child_return_with_reservoir input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away _ _).
- intros p en r z K At Ev Time0 _;exact(Sites p en r z K At Ev Time0).
-
intros depth finish v h done Dp Eq Ev At Same Msg Snap _ _ Ex G;exact(Handler depth finish v h done Dp Eq Ev At Same Msg Snap Ex G).
Qed.
End QB7.

Module QKC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QVe Qdf QjX Qds QdH Qcw Qas Qdu Qn6 QiP QfF QdI Qbhy QBR QQG QOM QkL QaH Qaw QaQ Qar Qbi QgX Qbe Qad QJ QU QQ Qab Qd7 QdC QaX Qby Qaz QbI Qpx Qae Qam QY Qa2 Qnz Qjd QAp Qbj QbE QPk.
Open Scope N_scope.

Definition warm_row_floor {F}(s:state 64 F)msg (fence:word 64):=
forall i,i=152 \/i=160 ->w2n fence<=w2n(load_table(memory s)msg i).

Lemma warmed_rows_above_fence {F}(s:state 64 F)msg fence first:
warmed_message_tables s msg fence first ->warm_row_floor s msg fence.
Proof.
intros(top & rows & Ptr & A & High & Low & M & End & Warm & Gr & ND & Bound) i I.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(gas_cell s msg 152=Word(table_address r))in R;change(gas_cell s msg 160=Word(table_address q))in Q.
unfold load_table,gas_cell in *;destruct I as[->| ->];[rewrite R;cbn;specialize(Bound r (or_introl eq_refl))|
rewrite Q;cbn;specialize(Bound q (or_intror(or_introl eq_refl)))];lia.
Qed.

Lemma warm_row_addresses_above {F}(s:state 64 F)msg fence ws:
warm_row_floor s msg fence ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
forall r,List.In r ws ->w2n fence<=w2n(table_address r).
Proof.
intros Floor Warm.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(gas_cell s msg 152=Word(table_address r))in R;change(gas_cell s msg 160=Word(table_address q))in Q.
intros item [<-|[<-|[]]];[specialize(Floor 152(or_introl eq_refl))|specialize(Floor 160(or_intror eq_refl))];
unfold load_table,gas_cell in *;[now rewrite R in Floor|now rewrite Q in Floor].
Qed.

Lemma runtime_warm_catalog_above_fence {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
catalog_protected_region parts records zones fence (w2n hp-w2n fence) ->warm_row_floor s msg fence ->
catalog_warm_rows s hp parts records zones msg.
Proof.
intros(h & os & fs & ws & H & Al & High & Bs & Tx & Low & M & End & Bg & Tg & Rows & Tr & Warm & Gr & _) Ptr Slab Floor.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
split;[apply(protected_inside_region _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
pose proof(warm_row_addresses_above s msg fence ws Floor Warm)as Bound.
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(protected_inside_region _ _ _ _ _ _ _ Slab).
- pose proof(Bound r I);pose proof(reusable_table_start s hp r p n Ready Seg);lia.
- destruct Ready as(Base & Width & Wide & Live);pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.

Theorem register_ordinary_scan {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->
warm_row_floor s msg fence ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX) Heat.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tx & Fence & After & Top & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(more:=protect_early_region parts fence (w2n hp-w2n fence)).
destruct(protect_catalog_later_region s hp dir parts records zones fence (w2n hp-w2n fence) Dir (proj1 Reads) Zones ltac:(lia) ltac:(lia) ltac:(lia))as(D & Slab).
assert(Ret:forall p len,catalog_protected_region parts records zones p len ->catalog_protected_region more records zones p len)
by(intros p len R;exact(retain_catalog_region _ _ _ _ _ _ _ R)).
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs & TxR & Ce & Bu & Ky);exact(conj(Ret _ _ Bs)(conj(Ret _ _ TxR)(conj(Ret _ _ Ce)(conj(Ret _ _ Bu)(Ret _ _ Ky))))).
- split;[apply(protected_inside_region _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(runtime_warm_catalog_above_fence s hp more records zones msg fence first bs tx owns Tables H Slab Heat).
Qed.

Import QjX QalA QrN.
Theorem ordinary_catalog_from_allocation {F}(e s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence top packet bytes:
mapped e ->active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=w2n arr+128 ->w2n bs<=floor ->heap_ptr_at e fence ->heap_ptr_at s top ->aligned 3 top ->
w2n fence<=w2n top<=w2n heap_limit ->memaddrs s=memaddrs e ->be s=be e ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory s x=memory e x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals s)k=FLOOKUP(globals e)k) ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Order Below H T A Span Dom Byte Keep Names Gap.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts e s bs pl rows n bo arr tx log buf dir floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & Pieces).
assert(Reads:catalog_reads_before s top dir seg rec zones(w2n h)).
{ destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix h os fs (proj1 Dir) Block Tx Full)as(index & Global & _ & Low & Ready & _).
apply(catalog_reads_before_frame e s h top dir seg seg rec zones (w2n h) index
Dir (catalog_reads_before_frontier e h dir seg rec zones (w2n h) Dir (N.le_refl _)) Pieces Global
(Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame e s h top _ _ _ (table_lanes index) _ Content (proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg [Lo End];pose proof(instance_span e h index b len (conj Base(conj Width(conj Wide Content))) Seg).
apply Keep;lia. }
destruct S as(old & fresh & B & Tr & Full & Sep).
destruct(I top old fresh T B Tr Full)as(index & Name & Width & Low & Ready & Apart & Scratch & Safe).
exists top,seg,rec,zones,old,fresh,index.
split;[exact T|split;[exact D|split;[exact B|split;[exact Tr|split;[exact(seed_runtime_group s top _ _ Full)|]]]]].
split;[intros r In _;exact(proj1(proj1 Full r In))|].
split;[exact Sep|split;[exact Name|split;[exact Width|split;[exact Low|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split.
- split;[exact Reads|exact(catalog_limit _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Dir))))))].
- intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia.
Qed.

Import QNe QbZ Qap Qbk QZ.
Import Qep.

Lemma bounded_scan_index_separation {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet bytes msg first owns:
bounded_scan_catalog s bs pl rows n bo arr tx log buf ws dir floor fence packet bytes ->
runtime_tables_owning s bs tx msg fence first owns ->warm_row_floor s msg fence ->index_message_separation s msg.
Proof.
intros(h & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & Fence & _) Heat hp index Ptr Nm Ri b len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(warm_row_addresses_above s msg fence warm Heat Warm r In).
pose proof(reusable_table_start s _ r p k R Piece);lia.
Qed.

Definition wrapper_scan_seed {F}(site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:=
forall en packet stop msg first owns,
warmed_message_tables site msg fence first ->table_heap_frame site en packet stop ->
(forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->
runtime_tables_owning en bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
registered_scan_tables en bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
index_message_separation en msg /\
bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor fence packet(w2n stop-w2n packet) /\
w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg.

Theorem warmed_wrapper_scan_seed {F}(e site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:
mapped e ->warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->heap_ptr_at e fence ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence.
Proof.
intros M ((f & h & Fp & Hp & Span) & Path & Dom & Byte & Globals) Words Group Scan Fence Sponge Ord Floor
en packet stop msg first owns Warm Frame Keys Runtime Owned.
destruct Frame as[Heap Top Al Size BG TG DomEn ByteEn Older].
pose proof(eq_trans(eq_sym Fp)Fence)as E;injection E as <-.
pose proof(eq_trans(eq_sym Hp)Heap)as E;injection E as ->.
assert(C:bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor f packet(w2n stop-w2n packet)).
{ refine(ordinary_catalog_from_allocation e en _ _ _ _ _ _ _ _ _ _ _ _ f stop packet _ M Group Scan Ord
ltac:(lia) Fp Top Al ltac:(lia) (eq_trans DomEn Dom)(eq_trans ByteEn Byte) _ _ ltac:(lia)).
- intros x B End;rewrite Older by lia;apply(Words f x Fp);lia.
- intros k [<-|[<-|[<-|[<-|[]]]]];[rewrite BG|rewrite TG|rewrite(Keys _ (or_introl eq_refl))|
rewrite(Keys _ (or_intror(or_introl eq_refl)))];apply Globals;cbn[List.In decoder_catalog_globals];tauto. }
assert(Heat:warm_row_floor en msg f).
{ intros i Off;pose proof(warmed_rows_above_fence site msg f first Warm i Off)as K.
destruct Warm as(top & warm & Ptr & A & High & Low & Before & Bound & _).
pose proof(eq_trans(eq_sym Ptr)Heap)as E;injection E as <-.
unfold load_table in *;rewrite Older;[exact K|destruct Off as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia]. }
split;[exact(register_ordinary_scan en _ _ _ _ _ _ _ _ _ _ _ _ packet _ msg f first owns Runtime Owned ltac:(lia) C Heat)|].
split;[exact(bounded_scan_index_separation en _ _ _ _ _ _ _ _ _ _ _ _ f packet _ msg first owns C Runtime Heat)|split;[exact C|]].
destruct Group as(h & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)Fp)as E;injection E as <-.
destruct Runtime as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & _).
assert(Pl:w2n pl+64<=w2n h)by(apply(proj2(proj2(Fits pl 64 ltac:(left;right;left;auto))))).
assert(Bo:w2n bo+72<=w2n h)by(apply(proj2(proj2(Fits bo 72 ltac:(left;right;right;right;left;left;right;left;auto))))).
split;lia.
Qed.

Lemma wrapper_scan_after_open {F}(site en after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns:
wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->
warmed_message_tables site msg fence first ->table_heap_frame site en packet stop ->table_heap_frame en after hp hp ->
(forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->
(forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals after)k=FLOOKUP(globals en)k) ->
runtime_tables_owning after bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
index_message_separation after msg) /\w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg.
Proof.
intros Seed Warm [P End Al Span B T D Byte Old] [Start Top Al2 Span2 B2 T2 D2 Byte2 Old2] K J Gr Owned.
pose proof(eq_trans(eq_sym Start)End)as E;injection E as <-.
assert(Frame:table_heap_frame site after packet hp).
{ constructor;try assumption;try congruence;intros a Small;rewrite Old2 by lia;exact(Old a Small). }
destruct(Seed after packet hp msg first owns Warm Frame (fun k I=>eq_trans(J k I)(K k I)) Gr Owned)
as(Scan & Ix & Bounded & Pl & Bo).
exact(conj(conj Scan Ix)(conj Pl Bo)).
Qed.
End QKC.

Module Qxv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbk QY QZ.
Open Scope N_scope.

Import QAp QaH Qar Qef QaX Qam Qad Qaw Qbe Qbw Qae.
Definition ordinary_warm_target {F}(en:state 64 F)msg tab:=
gas_cell en msg 152=Word tab /\gas_cell en tab 72=Word(n2w 0).

Definition bounded_warm_target {F}(s:state 64 F)msg (hp:word 64):=
exists tab,ordinary_warm_target s msg tab /\w2n msg+176<=w2n tab /\w2n msg+176<=w2n hp /\w2n tab+88<=w2n hp.
Theorem warmed_free_head {F}(s:state 64 F)msg fence first hp:
warmed_message_tables s msg fence first ->heap_ptr_at s hp ->bounded_warm_target s msg hp.
Proof.
intros(top & rows & Ptr & A & Max & Floor & Msg & Bound & Bind & Group & Unique & Older) H.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & Slot) & _);change(gas_cell s msg 152=Word(table_address item))in Slot.
destruct(proj1(proj1 Group item (or_introl eq_refl)))as(L & Width & Wide & Live).
pose proof(table_contents_segments _ _ _ _ _ _ Live L Wide (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Size.
pose proof(Older item (or_introl eq_refl))as FloorTab.
exists(table_address item);split;[exact(conj Slot (table_contents_free_head _ _ _ _ _ _ Live))|lia].
Qed.
Theorem bounded_warm_target_frame {F}(s t:state 64 F)msg hp stop:
bounded_warm_target s msg hp ->table_heap_frame s t hp stop ->bounded_warm_target t msg stop.
Proof.
intros(tab & (Slot & Head) & FloorTab & Msg & Tab) Frame;pose proof(table_heap_span _ _ _ _ Frame)as Range.
exists tab;split;[|lia];unfold ordinary_warm_target,gas_cell in *;split;rewrite(table_older_words _ _ _ _ Frame);
try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qxv.

Module QJx.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ QeA Qc7 Qeq Qa5 QaS QawJ QgM Qhh QaQ QgX QrN Qaw Qbl Qas QfU Qad QpZ QX4 QY Qab QZ Qbk Qfm Qae Qai QdE Qak QT QN QU.
Import QKC QdI Qep QAp Q8D Qby Qax QaJ Qar Qbe QaH Qbi QiI QdB.
Import QtP.
Import Qxv.
Open Scope N_scope.

Section RegisteredTail.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).

Definition scan_child_tail_for msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop):=forall after last frame packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation after msg) ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->ordinary_recipient_cells after msg bs ->bounded_warm_target after msg stop ->registered after ->
registered last /\forall a,watch a ->memory last a=memory after a.


End RegisteredTail.

Theorem ordinary_registered_process_for input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall site ls msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop),
scan_child_tail_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg) ->
(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->warmed_message_tables site msg fence first ->ordinary_recipient_cells site msg bs ->
registered_process_returns_at_for start lower bo arr pl rows n bs ws (set_locals ls(dec_clock site)) msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch Tail Earlier ArrTx Seed Warm Recipient
en mid frame packet stop owns registered Origin Root Run Cut Named Room Span Prefix Keys Init.
assert(SiteFrame:table_heap_frame site en packet stop).
{ destruct Prefix as[Ptr Top Al End BG TG Dom Byte Older];constructor;assumption. }
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
refine(registered_process_return_for input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch
Origin Root Run Cut Named Room Span _ Init _).
{ intros hp Ptr a A;destruct(Seed en packet stop msg first owns Warm SiteFrame
(fun key I=>Keys key (or_intror(or_intror I))) (proj1 Init) Owned)as(_ & _ & _ & Pl & Bo).
pose proof(table_heap_after _ _ _ _ SiteFrame)as End;unfold heap_ptr_at in Ptr,End;rewrite Ptr in End;injection End as <-.
pose proof(Earlier a Pl Bo A);lia. }
intros after last hp Frame Names After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Reg.
assert(Names2:forall key,List.In key [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key [<-|[<-|[]]];apply Names;cbn;tauto. }
destruct(wrapper_scan_after_open site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns
Seed Warm SiteFrame Frame (fun key I=>Keys key (or_intror(or_intror I))) Names2 (proj1 Reg) Owned)as(Scan & Pl & Bo).
pose proof(ordinary_recipient_cells_frame site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as Stop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold heap_ptr_at in Stop,Before;rewrite Stop in Before;injection Before as <-.
pose proof(ordinary_recipient_cells_frame en after msg bs stop stop InEn Frame ltac:(pose proof(table_heap_span _ _ _ _ SiteFrame);lia))as InAfter.
pose proof(warmed_free_head site msg fence first packet Warm (table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(bounded_warm_target_frame site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(bounded_warm_target_frame en after msg stop stop EntryHead Frame)as AfterHead.
exact(Tail after last frame packet stop After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Scan Pl Bo ArrTx InAfter AfterHead Reg).
Qed.
End QJx.

Module Qrq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QB7 QJx Qpj Qca Qbz Qav Qqn Qkw QdI Qep QuV QaH QgX QdB Qhh QaQ QBn Q8D QgM Qaw Qbl Qas QfU Qfm Qam Qeq Qc7 QiI Qbk Qad QY QZ Qae QPI QAh QgC Qh0 Qajx QfC QaK Qco QaL Qd2 Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qab QaS QeA QU Qak Qai Qbg Qbs QdE ProtectedGlobal Qah QaW.
Import QtP.
Import Qxv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section RegisteredTail.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).

Definition ordinary_child_writer_at msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop) (after last:state 64 F)(frame packet stop:word 64):=
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
scan after ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->ordinary_recipient_cells after msg bs ->bounded_warm_target after msg stop ->registered after ->
forall p en r z,
(preparation_or_driver_writer after p en frame r \/p=prep_handler /\~snapshot_matches en /\active_child en frame /\has_word en(strlit "msg")msg /\scan en /\
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->
reached process_child_tail after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->
(registered z /\forall a,watch a ->memory z a=memory en a) /\
(p=depth_prepare ->(exists v,r=preparation_outcome true v) ->scan en ->scan z).
Definition ordinary_child_writers_for msg tx log buf dir floor fence first base watch:=forall after last frame packet stop,
ordinary_child_writer_at msg tx log buf dir floor fence first base watch after last frame packet stop.



End RegisteredTail.

Theorem ordinary_child_writers_sound input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop),
base fence(w2n first-w2n fence) ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->
w2n a+8<=w2n msg /\exists b len,base b len /\contained_word b len a) ->
ordinary_child_writers_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
scan_child_tail_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P msg tx log buf dir floor fence first base watch SlabBase Watch Writers after last frame packet stop owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init.
pose proof(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init)as Sites.
refine(registered_child_return_for input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init _ _ _).
- intros a A;destruct(proj2(Watch a Pl Bo A))as(b & len & R & Within);exists b,len;split;[left;exact R|exact Within].
- intros p en r z Kind To Ev Time Reg;exact(proj1(Sites p en r z (or_introl Kind) To Ev Time Reg)).
- intros depth finish v handler done Depth Eq Body Entry Same Msg Snap Handler RegH.
pose proof(reached_return_time _ _ _ _ Entry)as T;rewrite Run,Handler in T;cbn[snd]in T.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
assert(Slab:owns fence(w2n first-w2n fence))by(left;exact SlabBase).
pose proof(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq)(reached_domain _ _ _ _ Depth)(Qbg.reached_byte_order _ _ _ _ Depth) Slab Scan)as Sd.
assert(ToHeap:forall s,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns ->registered s).
{ intros s (Gr & hp & parts & records & zones & old & fresh & index & H & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Gr|exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX]. }
pose proof(reached_return_time _ _ _ _ Depth)as A;rewrite Run,Body in A;cbn[snd]in A.
assert(Kind:preparation_or_driver_writer after depth_prepare depth frame (preparation_outcome true v))by(left;split;[reflexivity|split;[exact Eq|exists true,v;reflexivity]]).
pose proof(proj2(Sites depth_prepare depth _ finish (or_introl Kind) Depth Body ltac:(lia)(ToHeap depth (proj1 Sd)))
eq_refl (ex_intro _ v eq_refl) Sd)as Sf.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
assert(Sh:registered_scan_tables handler bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation handler msg).
{ refine(registered_scan_same_data finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mapped_preserved _ _ _ _ Body Md) _ _ _ _ Slab Sf);
[exact(f_equal (@memory _ _) Same)|exact(f_equal (@globals _ _) Same)|exact(f_equal (@memaddrs _ _) Same)|exact(f_equal (@be _ _) Same)]. }
assert(Active:active_child handler frame).
{ unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Hmsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite Msg).
destruct(classic(snapshot_matches handler))as[Match|No].
2:{ assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
exact(proj1(Sites prep_handler handler _ done (or_intror(conj eq_refl(conj No(conj Active(conj Hmsg(conj Sh(conj Auth eq_refl))))))) Entry Handler ltac:(lia) RegH)). }
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
destruct(matched_handler_registered_scan start handler done lower frame msg (ValWord frame) bs pl rows n bo arr tx log buf ws dir floor packet _ fence first owns
M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Entry) ltac:(pose proof(evaluate_clock _ _ _ _ Handler);lia)
(proj1 Layout) Active Hmsg Match Handler Slab (proj1 Sh)(proj2 Sh))as((Result & _) & Words).
split;[exact(ToHeap done Result)|].
intros a Seen;apply Words;exact(proj1(Watch a Pl Bo Seen)).
Qed.
End Qrq.

Module QaOW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QalN QdI QMS QPr QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qla QbF Qaz QLr QyI QdK Qdg QtI Qh2 Qaj Qa7 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q1y Qas Qaw QaH Qbi QajV Qcr Qe9 QaqP Qkq Qam Qar QaR Qa2 Qbj QbK Qad QY QaX QZ QaJ QU Qbl QiX Qbe Qbw QaG.
Import lemmas.
Import QkL Qbi Qkq QeM Qa3 QqG QuM Qbd.
Theorem transaction_set_keeps_warm_rows {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & target & post & Fresh & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s h hp msg _ _ _ Binding Warm Live (fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(front++target::tail))by apply in_elt.
assert(Ne:table_address target<>table_address r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(L & Size & Hi).
exact(reusable_set_segment s t hp target key value ret (proj1(proj1 Gr target U)) Ptr Max M T K V Run b len a L Size Hi
(proj1(apart_as_segments _ _)(proj2 Gr target r U R Ne) b len Seg) Cell).
Qed.
End QaOW.

Module QarP.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import Qdh QkL Qep Qah QHK.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaAN Q8A Qjd.
Import QaaV QaOW QHX Qkq.
Theorem registered_transaction_set_separation {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->index_message_separation t msg.
Proof.
intros owns (Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Stable Member Slot M T K V Run.
pose proof Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & Eq & (_ & Field) & Fmt & Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Qr:reusable_instance_ready s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(reusable_set_segment s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_memory_frame s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _) Name (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L & Size & End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:fresh=fs)by(apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tr Trow);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]).
apply in_or_app;left;apply in_or_app;right;rewrite <-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End (proj1(apart_as_segments owns q)(proj2(proj1 Gr q BoundQ)) _ _ Interval));unfold contained_word in *;lia.
- intros b k a Seg Cell;destruct Ready as(L & W & Wide & Live).
destruct(table_contents_segments s hp _ _ _ _ Live L Wide b k Seg)as(Lb & Min & End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(apart_as_segments(instance_segments index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs)))) Is);[right|left];assumption.
- exact(transaction_set_keeps_warm_rows s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))).
Qed.
End QarP.

Module Qan5.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QbH QOr QdI QYM Qn6.
Import QL4 QarP Qhu QgM Qfm Qep.

Theorem registered_transaction_set_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation t msg) /\
forall a,wrapper_saved_word pl bo a ->memory t a=memory s a.
Proof.
intros regular base Sub M Inv Ix Tin Mark Slot Fit Q D K V Run.
assert(Init:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first base)
by(exact(conj(runtime_table_restriction s bs tx msg fence first owns base Sub(proj1 Inv))(proj2 Inv))).
assert(Regular:forall b len,regular b len ->owns b len)by(intros;apply Sub;left;now left).
destruct(registered_transaction_owned_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Sub M Inv Tin Mark Slot Fit Q D K V Run)as(Full & Keep).
split;[split;[exact Full|]|].
- exact(registered_transaction_set_separation s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret Init Ix Tin Slot M D K V Run).
- assert(Pl:owns pl 64)by(apply Regular;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Regular;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
intros a [Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia) ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia) Early)as(b & len & O & C).
exact(Keep b len a(Regular b len(or_introl O))C).
Qed.
End Qan5.

Module QajH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QQ QU Qab QT QN QgM Qhu QdI Qep QaQ Qaw Qam Qad Qbl Qas QZ QY QfU QeL QdO Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qcr QaJ Qar Qan5 Qe9 QbH QbT QaR Qa3 Qb8 Qbe QaD Qnn Qaj Qbv Qah.
Import QaiJ QcjX QcQ QHX Qbd Qfm.
Definition dispatch_low_address {F}(x:state 64 F)(bs:word 64):=exists key,has_word x(strlit "addr")key /\88<=w2n key /\w2n key+20<=w2n bs.
Lemma low_address_query (bs key:word 64)(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->88<=w2n key ->w2n key+20<=w2n bs ->owned_query 20 owns key.
Proof.
intros O L U;split;[pose proof(w2n_lt bs);lia|].
intros a(j & J & ->);exists(n2w 88),(w2n bs+80-88);split;[exact O|].
unfold contained_word;rewrite(query_cell_address key 20 j ltac:(pose proof(w2n_lt bs);lia) J).
change(w2n(n2w 88:word 64))with 88;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem owned_dispatch_address_set {F}(x z:state 64 F) field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->mapped x ->(field=transaction_reads \/field=block_reads) ->(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases (key & Named & Query) En Eval Flow (Gr & Ix).
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
exact(registered_transaction_set_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (Build_record_table 8 20 24 32) dst key (n2w 1) v owns Sub M Gr Ix ltac:(left;reflexivity) ltac:(left;reflexivity) Slot(proj1 Query)(proj2 Query) D K V Eval).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;now left).
destruct(registered_block_query_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop account_index_table dst key (n2w 1) v owns Sub M Gr Member Slot (or_introl Query) D K V Eval)as(Full & Keep).
split;[split;[exact Full|]|].
+ refine(registered_block_set_separation call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first account_index_table dst key (n2w 1) v _ Ix Member Slot M D K V Eval).
exact(conj(runtime_table_restriction call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
+ assert(Pl:owns pl 64)by(apply Sub;left;left;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
intros a [Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia) ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia) Early)as(b & len & O & C).
exact(Keep b len a(Sub b len(or_introl(or_introl(or_introl O))))C).
Qed.

Theorem ordinary_dispatch_address_set {F}(x z:state 64 F) field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
mapped x ->(field=transaction_reads \/field=block_reads) ->dispatch_low_address x bs ->
QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan M Cases (key & Named & Lo & Hi) En Eval Flow Gr.
refine(owned_dispatch_address_set x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ M Cases _ En Eval Flow Gr).
- intros b len [I|I];[left;now left|now right].
- exists key;split;[exact Named|apply(low_address_query bs key owns);try assumption].
left;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
Qed.
End QajH.

Module QakO.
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
Import QG QJ Qaf QQ Qan Qaj Qab QT QN Qau QeJ Qa4 QbC Qcz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qe9 QrW QOL QFo Qdq Qbm QbN QaM7 QSP Qaa QU Qao Qah ProtectedGlobal QaW Qba.
Import Qbc QiQ Qbn QzO Qbh Qc0 QtP Qe0 QGq Q3m Qu1 Qrv Q2b Qay QKR QaM Qbq QZ QaI QY QoU QzF QaK.
Import Q6i Qaeq QajH.
Lemma recipient_call_shape q f args:
recipient_call_mark q=true ->calls_here q f args ->read_helper f=true /\args=[Var Local(strlit "recipient")].
Proof.
destruct q;cbn[recipient_call_mark];try discriminate;intros Test Here.
destruct Here as[<- <-];repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[K F];apply bool_decide_spec in K;subst.
apply orb_true_iff in F as[A|A];apply bool_decide_spec in A;subst;vm_compute;split;reflexivity.
Qed.
Theorem primary_dispatch_read_key {F}(en u a:state 64 F) ev msg bs q f args body ls rt tab:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->ordinary_recipient_cells en msg bs ->
reached dispatch_body en q u ->calls_here q f args ->recipient_call_mark q=true ->
QJ.entry_call u f args body ls rt ->
reached body (set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=Qe9.transaction_reads \/tab=block_reads) ->dispatch_low_address a bs.
Proof.
intros C Ev D Link Cells Visit Here Primary En It Cases.
destruct(dispatch_recipient_call_key en u ev msg bs q f args C Ev D Link Cells Visit Here Primary)as(ptr & Named & Lo & Hi).
destruct(recipient_call_shape q f args Primary Here)as(Name & ->).
pose proof(path_code _ _ C _ _ Visit)as Cu.
destruct(passed_read_key u f body ls rt ptr (strlit "recipient")Cu Named Name En)as(Check & Bind).
exists ptr;split;[|unfold sourceBase in Lo;lia].
apply(read_key_at_site body (set_locals ls(dec_clock u))ptr Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
Qed.
End QakO.

Module QaOX.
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
Import QG QJ Qaf QQ Qan Qaj Qab QT QN Qau QeJ Qa4 QbC Qcz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qe9 QrW QOL QFo Qdq Qbm QbN QaM7 QSP Qaa QU Qao Qah ProtectedGlobal QaW Qba.
Definition code_mark_sequence p:=match p with Seq a _=>matches_dispatch_set transaction_code a|_=>false end.
Local Abbreviation mark:=(dispatch_set_call transaction_code).
Local Abbreviation seqmark:=(Seq mark after_code_insert).
Example code_mark_parents:sole_parent(matches_dispatch_set transaction_code)seqmark /\sole_parent code_mark_sequence code_key_prefix.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example make_preserves_buffer:call_global_check(strlit "sk_buf")(preserves_key(strlit "sk_buf")4)(function_body guestFn_sk_make)=true.
Proof. vm_compute;reflexivity. Qed.
Example code_tail_distinct:mark<>after_code_insert /\seqmark<>function_body guestFn_sk_make.
Proof. vm_compute;split;discriminate. Qed.
Lemma reached_code_mark_key {F}(start s:state 64 F) buf:
code start=guest_table ->reached QG.entry_call start mark s ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->has_word s(strlit "k")buf.
Proof.
intros C At Buf Fit.
destruct(recover_sole_parent _ _ _ _ _ (proj1 code_mark_parents) C At eq_refl)as(mid & Seen & Edge).
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|exfalso;exact(proj1 code_tail_distinct Bad)].
destruct(recover_sole_parent _ _ _ _ _ (proj2 code_mark_parents) C Seen eq_refl)as(x & Root & Bind).
rewrite(proj1 code_insert_suffix)in Bind.
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ Root).
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct(binding_child_cases _ _ _ _ _ _ _ _ Bind)as[(ls & sh & (vs & A & L & T) & _)|
(b & ls & sh & v & fin & (vs & A & L & T) & Make & _ & ->)].
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;exfalso;apply(proj2 code_tail_distinct);congruence.
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L)as ->.
change(FLOOKUP(globals fin)(strlit "sk_buf")=Some(ValWord buf))in Buf.
pose proof(full_globals_sound (strlit "sk_buf") _ (preserves_key_sound _ 4) _ make_preserves_buffer (set_locals ls(dec_clock x)) fin _ Cx Make)as Stable.
rewrite Stable in Buf;rewrite(storage_key_result (set_locals ls(dec_clock x)) fin buf v Cx Buf Fit Make);apply bind_same.
Qed.
End QaOX.

Module Qakq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyX QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qla Qcd Qbb Qbv Qga Qbr QkA QaV QbF Qan Qbh QfB QaS QeA QgM QdO QTb Q8S Qhu Qik Qa7 QcP Qao QeL QaQ QdI Qep Qaw Qam Qad Qfm Qbl Qas QZ QY Qab QbI Qbd Qaz QfU QdB Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qcr QaJ Qar Qan5 QaOX Qe9 QrW QbH QbT QaR Qa3 Qb8 Qbe QaD Qnn Qaj Qbv Qah.
Local Abbreviation row:=(Build_record_table 40 52 56 8).

Theorem owned_dispatch_code_set {F}(start x z:state 64 F) body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At (bs0 & Bs0 & Sk) En Eval Flow (Gr & Ix).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
set(key:=block_key_address bs).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(registered_transaction_set_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop row dst key (n2w 1) v owns Sub Mx Gr Ix Tin ltac:(cbn;tauto) Slot ltac:(change(w2n key+52<=dimword 64);lia) _ Dst Key Val Eval).
- intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem ordinary_dispatch_code_set {F}(start x z:state 64 F) body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
mapped start ->reached QG.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan.
apply(owned_dispatch_code_set start x z body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len [I|I];[left;now left|now right].
Qed.
End Qakq.

Module QwS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyX QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qla Qcd Qbb Qbv Qga Qbr QkA QaV QbF Qan Qbh QfB QaS QeA QgM QdO QTb Q8S Qhu Qik Qa7 QcP Qao QeL QaQ QdI Qep Qaw Qam Qad Qfm Qbl Qas QZ QY Qab QbI Qbd Qaz QfU QdB Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(output_storage_key_binding input ctxt s0 k out p en D R
(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))).
Qed.

Theorem owned_storage_key_scan {F}(x z:state 64 F) args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base scan Sub M (bs0 & Name & Key) Pl Bound Early Tx Enter call Eval Flow (Gr & Ix).
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
set(key:=block_key_address bs)in *;assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range call z key v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
assert(Own:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Bo72:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Gr)as(h0 & os & fs & ws0 & Ptr0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits bo 72 Bo72)as(_ & _ & BoRoom).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Before:w2n key+52<=w2n tx)by lia.
assert(Order:storage_key_order bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
split;[split|].
- exact(registered_scan_scratch_frame call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 M Gr
(or_intror(conj eq_refl(conj eq_refl Size))) Low Before Own G D B W).
- refine(storage_key_index_separation call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Order Size G D B W).
exact(conj(runtime_table_restriction call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- intros a [L|[Lo Hi]];apply W;[|right;lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt tx);pose proof(w2n_lt h0);lia);[left|left|right|right];lia.
Qed.


Theorem ordinary_storage_key_scan {F}(x z:state 64 F) args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns scan.
apply(owned_storage_key_scan x z args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len [I|I];[left;now left|now right].
Qed.
End QwS.

Module QapM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyX Qa4 Qax Q9E QabP Q4Q Qjw Qp8 Qm1 Qat QJ QQ QeX QaQ QgM Qfm Qam Qkw QdI Qep Qae Qad Qbj Qa2 QZ QU QbG Qab Qak QN QT QG5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma bitmap_registered_frame {F}(x z:state 64 F) args body ls rt r:
mapped x ->guest_arenas x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
(forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)k=FLOOKUP(globals call)k) /\
forall a,w2n a+8<=scratchStart ->memory z a=memory call a.
Proof.
intros M (h & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Range & _) Enter call Eval Flow.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 M) Eval). }
destruct(bitmap_call_length x z args body ls rt v M Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 M) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
split;[|intros a Bound;apply Keep;left;lia].
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem bitmap_registered_scan {F}(x z:state 64 F) args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->guest_arenas x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros M A Enter call Eval Flow scan (Gr & Ix) Region Pl Bo.
destruct(bitmap_registered_frame x z args body ls rt r M A Enter Eval Flow)as(Keys & Words).
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
split.
- refine(registered_scan_message_field call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h h 48 ltac:(lia) ltac:(lia) ltac:(lia)
M Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) (fun k I=>Keys k(or_intror I)) Dom Byte _).
change(w2n h<=scratchStart)in Max;intros;apply Words;lia.
- intros a [L|[_ Bound]];apply Words;change(w2n h<=scratchStart)in Max;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End QapM.

Module QJR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4 QZo Qrq QkW Qs6 QmH QGQ Qan QdO Qcm QbG QB7 QJx Qpj Qca Qbz Qav Qqn Qkw QdI Qep QuV QaH QgX QdB Qhh QaQ QBn Q8D QgM Qaw Qbl Qas QfU Qfm Qam Qeq Qc7 QiI Qbk Qad QY QZ Qae QPI QAh QgC Qh0 Qajx QfC QaK Qco QaL Qd2 Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qab QaS QeA QU Qak Qai Qbg Qbs QdE ProtectedGlobal Qah QaW.
Import QtP.
Import Qxv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section RegisteredTail.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).









End RegisteredTail.
End QJR.

Module Q57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4 QkW QmH Qan Qcm QbG Qca Qbz Qav Qeq QZ QY Qd2 Qco QaL Qaa QJ Qaf QG QQ QN QT Qab QeA QU Qak Qai Qbs QaW.
Import Qag Qac QaS Qb8T QFs QhF QPg QCG Q3R Qj8 QoU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qs6 QasV QYf Qjx Qbp Qcc.
Example delegation_prefix_check:
reached_prefix_check delegation_site nested_prepare pure_statement (fun _=>false) depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.

Theorem delegation_entry_memory {F}(en u:state 64 F) q args:
code en=guest_table ->reached depth_prepare en q u ->calls_here q(strlit "set_delegation")args ->
memory_globals u=memory_globals en.
Proof.
intros C At Here.
refine(reached_prefix_sound delegation_site nested_prepare pure_statement (fun _=>false) depth_prepare en
(fun s=>memory_globals s=memory_globals en) _ _ _ nested_delegation_excluded _ delegation_prefix_check
en q u C (reached_root _ _) eq_refl At _).
- intros s t E H;exact(eq_trans E H).
- intros p Pure x o y Visit E Run _;exact(eq_trans(arithmetic_read_only_sound _ (@no_reads_sound _) p Pure x y o (path_code _ _ C _ _ Visit)Run)E).
- discriminate.
- destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
Qed.
End Q57.

Module Qakr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Local Opaque guest_table guestAst evaluate.
Import QyX Q2b Qay Qo8 Qe0 QxW Qa4 QeJ Qaf Qaa.
Open Scope N_scope.

Import QaM Qbq Qbc.
Import alist.
Fixpoint scoped_discard key (mark:prog 64->bool) allow (p:prog 64):bool:=match p with
|Seq a b=>framed key a &&scoped_discard key mark allow a &&scoped_discard key mark allow b
|If _ a b=>scoped_discard key mark allow a &&scoped_discard key mark allow b
|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_discard key mark allow b
|DecCall k _ f _ b=>allow f &&negb(bool_decide(key=k)) &&scoped_discard key mark allow b
|Call(Some(None,None))f _=>allow f
|Store _ _=>true
|_=>excludes_site mark allow p end.
Lemma scoped_discard_sound {F} key mark allow
(closed:forallb(excluded_entry mark allow)(functions guestAst)=true) p:
scoped_discard key mark allow p=true ->forall(s t:state 64 F) q,
code s=guest_table ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Check At);congruence];
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(a & u & Step & More)];try reflexivity;
pose proof(child_code _ _ _ _ C Step)as Cu;cbn[scoped_discard]in Check;repeat rewrite andb_true_iff in Check.
- destruct Check as(D & Ok);inversion Step;subst;rewrite(IHp Ok _ _ _ Cu More Q);apply slot_update_unequal,D.
- inversion Step.
- destruct Check as((Fr & L) & R);inversion Step;subst.
+ exact(IHp1 L _ _ _ Cu More Q).
+ rewrite(IHp2 R _ _ _ Cu More Q);eapply framed_sound;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try destruct dst;try destruct handler;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Check At);congruence].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Check)as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ Cu Safe More);congruence.
- destruct Check as((Allowed & D) & Ok);inversion Step;subst.
+ match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ Cu Safe More);congruence.
+ rewrite(IHp Ok _ _ _ Cu More Q);apply slot_update_unequal,D.
Qed.
Example copied_warm_key_scope:
forallb(excluded_entry copied_warm_call dispatch_member)(functions guestAst)=true /\
scoped_discard(strlit "daddr")copied_warm_call dispatch_member dispatch_copy_rest=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem copied_warm_execution {F}(mid u y:state 64 F) q key frame p ls rt o:
code mid=guest_table ->has_word mid(strlit "daddr")key ->reached dispatch_copy_rest mid q u ->copied_warm_call q=true ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->
let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->
evaluate(p,call)=(o,y) ->finish_or_error o ->
exists en fin tab ret,gas_cell call frame 168=Word tab /\
reached p call (function_body guestFn_htab_set) en /\state_frame en=state_frame call /\has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
has_word en(strlit "value")(n2w 1) /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) /\
state_frame y=state_frame fin /\clock y=clock fin.
Proof.
intros C Word At Mark Enter call Ev Run Flow.
pose proof(path_code _ _ C _ _ At)as Cu.
assert(K:has_word u(strlit "daddr")key).
{ unfold has_word;rewrite(scoped_discard_sound(strlit "daddr")copied_warm_call dispatch_member(proj1 copied_warm_key_scope)
dispatch_copy_rest(proj2 copied_warm_key_scope)mid u q C At Mark);exact Word. }
destruct(checked_scalar_call_argument u _ _ p ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "daddr"))Cu Enter warm_address_lookup eq_refl eq_refl)
as(w & -> & Arg & Bound).
change(has_word u(strlit "daddr")w)in Arg;unfold has_word in Arg,K;rewrite K in Arg;injection Arg as <-.
destruct o as[[| | | |v|tag v|]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_free_sound (function_body guestFn_warm_address,call)Cu ltac:(vm_compute;reflexivity) _ _ Run v eq_refl). }
destruct warm_address_facts as[Bd Lookup];rewrite Bd in Run.
pose proof(fun Fall=>returning_sequence _ _ call y v Fall Run)as Steps;destruct(Steps eq_refl)as(st & Ins & Exit).
destruct(call_none _ _ call st Ins)as(b & ll & sh & ret & fin & En & Body & ->).
destruct(checked_scalar_call_argument call _ _ b ll sh _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))Cu En Lookup eq_refl eq_refl)as(tab & -> & ReadSlot & T).
destruct(checked_scalar_call_argument call _ _ _ ll sh _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))Cu En Lookup eq_refl eq_refl)
as(kw & _ & Kw & Key).
change(has_word call(strlit "addr")kw)in Kw;unfold has_word in Kw,Bound;change(FLOOKUP(locals call)(strlit "addr")=Some(ValWord key))in Bound;rewrite Bound in Kw;injection Kw as <-.
destruct(checked_scalar_call_argument call _ _ _ ll sh _ _ _ 2%nat(strlit "value")(Const(n2w 1))Cu En Lookup eq_refl eq_refl)
as(vw & _ & Val & V);cbn[eval]in Val;injection Val as <-.
assert(EndFrame:state_frame y=state_frame fin /\clock y=clock fin).
{ rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;injection Exit as _ <-;split;reflexivity. }
assert(Reached:reached(function_body guestFn_warm_address)call(function_body guestFn_htab_set)(set_locals ll(dec_clock call))).
{ rewrite Bd;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact En]. }
exists(set_locals ll(dec_clock call)),fin,tab,ret.
exact(conj(load_glob_w call _ frame 168 tab Ev ReadSlot)(conj Reached(conj eq_refl(conj T(conj Key(conj V(conj Body EndFrame))))))).
Qed.

Import Qab.
Theorem copied_warm_preserves {F}(mid u y:state 64 F) q key frame p ls rt o lower
(P:state 64 F->Prop)(saved:word 64->Prop):
code mid=guest_table ->has_word mid(strlit "daddr")key ->reached dispatch_copy_rest mid q u ->copied_warm_call q=true ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->
let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->
evaluate(p,call)=(o,y) ->finish_or_error o ->lower<=clock y ->P call ->
(forall s t,mapped s ->state_frame t=state_frame s ->P s ->P t) ->mapped call ->
(forall en fin tab ret,reached p call (function_body guestFn_htab_set)en ->state_frame en=state_frame call ->
gas_cell en frame 168=Word tab ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
has_word en(strlit "value")(n2w 1) ->evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
lower<=clock fin ->P en ->P fin /\forall a,saved a ->memory fin a=memory en a) ->
P y /\forall a,saved a ->memory y a=memory call a.
Proof.
intros C Key At Mark Enter call Ev Run Good Cut Init Move Mc Insert.
destruct(copied_warm_execution mid u y q key frame p ls rt o C Key At Mark Enter Ev Run Good)
as(en & fin & tab & ret & Slot & Reach & Before & T & K & V & Exec & After & Time).
assert(SlotE:gas_cell en frame 168=Word tab).
{ unfold gas_cell in *;rewrite(f_equal (@memory _ _)Before:memory en=memory call);exact Slot. }
destruct(Insert en fin tab ret Reach Before SlotE T K V Exec ltac:(lia)(Move call en Mc Before Init))as(Post & Keep).
split;[apply(Move fin y (mapped_preserved _ _ _ _ Exec (path_mapped _ _ _ _ Mc Reach)) After Post)|].
intros a S;rewrite(f_equal (@memory _ _)After:memory y=memory fin), (Keep a S),(f_equal (@memory _ _)Before:memory en=memory call);reflexivity.
Qed.
End Qakr.

Module Qaf0.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbA Qbh Qaf QU Qai QbN QjK QiQ QSo QY QaG Qf0 Qih Qfb QG2 Qgc Qdg QSN QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe9 Qcr QcF Qib Qae QZ Qad QS2 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH5 QFk Qs6 Qbz Qca QkW QbG Qan QaK QTW Qco Qag QV7 QhP Qlu Qbf Qev Qeq Qd2 Qac QbS Qnh Qe0.
Import QMp QWY.
Import QNm QaJ Qbw QaD Qad Qax QJ0 Qpc QZ.
Import alignment.
Import QNU.
Import QN4 QzF Qe0 QzO QST Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3m QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGq Ql5 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOx Qac.
Import QQ5 Qo8 QuI Qbx QaZ Qae Qad QlC Qa8 QcP.
Import Q4F QaD Qcf QhI Qbp Qaj Qag.

Import QyX Qakr Qe0 Qbc Qay Q2b Qbq Qao Q4F QhI Qac Qan.
Import QNO.
Local Opaque guest_table evaluate.
Example warm_prefix_plan:
excludes_site copied_warm_call dispatch_member (fee_for 100)=true /\
excludes_site copied_warm_call dispatch_member (fee_for 3000)=true /\
excludes_site copied_warm_call dispatch_member after_warming=true /\
dispatch_member(strlit "warm_address")=true /\dispatch_member(strlit "is_warm_address")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem copied_warm_prefix {F}(copied paid:state 64 F) q frame:
code copied=guest_table ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord frame) ->
reached dispatch_copy_rest copied q paid ->copied_warm_call q=true ->
globals paid=globals copied /\forall a,a<>(frame+n2w 64)%w ->a<>(frame+n2w 184)%w ->memory paid a=memory copied a.
Proof.
intros C Ev At Mark.
destruct warm_prefix_plan as(Hot & Cold & Later & WarmFn & TestFn).
pose proof(proj1 copied_warm_key_scope)as Closed.
assert(Avoid:forall p (s:state 64 F),code s=guest_table ->excludes_site copied_warm_call dispatch_member p=true ->
reached p s q paid ->False).
{ intros p s Cs Check R;pose proof(excluded_reach _ _ Closed _ _ _ _ Cs Check R);congruence. }
rewrite(proj1 cold_access_shape)in At.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(p & st & Step & R)];[discriminate Mark|].
inversion Step;subst.
- exfalso;eapply Avoid;[| |exact R];[exact C|eapply excluded_body;[exact Closed|exact C|eassumption|exact TestFn]].
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as BodyEq;rewrite BodyEq in *.
match goal with E:evaluate(function_body guestFn_is_warm_address,?x)=(_,?z) |- _=>
pose proof(warm_lookup_data_frame x z _ C E)as Data end.
lazymatch type of R with reached _ ?x _ _=>set(mid:=x)in * end.
assert(Mem:memory mid=memory copied)by exact(f_equal fst Data).
assert(Glob:globals mid=globals copied)by exact(f_equal snd Data).
assert(Cm:code mid=guest_table)by exact(child_code _ _ _ _ C Step).
rewrite(proj2 cold_access_shape)in R.
destruct(reach_first _ _ _ _ R)as[(<- & _)|(p1 & s1 & SeqEdge & R1)];[discriminate Mark|].
inversion SeqEdge;subst.
2:{ exfalso;eapply Avoid;[exact(child_code _ _ _ _ Cm SeqEdge)|exact Later|exact R1]. }
destruct(reach_first _ _ _ _ R1)as[(<- & _)|(p2 & s2 & Choice & R2)];[discriminate Mark|].
inversion Choice;subst;match type of R2 with reached(if ?b then _ else _)_ _ _=>destruct b end.
{ exfalso;exact(Avoid _ _ Cm Hot R2). }
destruct(reach_first _ _ _ _ R2)as[(<- & _)|(p3 & s3 & Pay & R3)];[discriminate Mark|].
inversion Pay;subst.
{ exfalso;exact(Avoid _ _ Cm Cold R3). }
destruct(reach_first _ _ _ _ R3)as[(_ & <-)|(p4 & s4 & Warm & R4)].
2:{ inversion Warm;subst;exfalso;eapply Avoid;[exact(child_code _ _ _ _ (child_code _ _ _ _ Cm Pay) Warm)|eapply excluded_body;[exact Closed|exact(child_code _ _ _ _ Cm Pay)|eassumption|exact WarmFn]|exact R4]. }
match goal with E:evaluate(fee_for 3000,_)=(None,?z) |- _=>
destruct(returning_local_call mid z None _ _ E)as(pc & l & sh & rv & done_ & (vals & _ & L & _) & Call & Fr & Names)end.
assert(Fee:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cm Fee L)as BodyEq2;rewrite BodyEq2 in Call.
assert(Evm:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame))by(now rewrite Glob).
destruct(charge_gas_frame (set_locals l(dec_clock mid))done_ frame rv Evm Call)as(G & Word).
split;[change(globals(state_frame s3)=globals copied);rewrite Fr;exact(eq_trans G Glob)|].
intros a A B;change(memory(state_frame s3)a=memory copied a);rewrite Fr;exact(eq_trans(Word a A B)(f_equal(fun m=>m a)Mem)).
Qed.

Import Qxv Qaq QZ QY.
Import Parameters.
Definition copied_warm_header {F}(s:state 64 F)frame msg:=
exists tab,gas_cell s frame 168=Word tab /\ordinary_warm_target s msg tab /\
w2n msg+176<=scratchStart /\w2n tab+88<=scratchStart.

Theorem copied_warm_target_before_set {F}(mid u en:state 64 F) q frame msg tab:
code mid=guest_table ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame) ->frame_record frame ->
reached dispatch_copy_rest mid q u ->copied_warm_call q=true ->state_frame en=state_frame u ->
copied_warm_header mid frame msg ->gas_cell en frame 168=Word tab ->ordinary_warm_target en msg tab.
Proof.
intros C Ev (Lo & Hi & Al) At Mark Same (w & Handle & (Slot & Head) & Msg & Tab) Seen.
pose proof(proj2(copied_warm_prefix mid u q frame C Ev At Mark))as Keep.
assert(Dim:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(WordFrame:forall base off,w2n base+off+8<=dimword 64 ->
w2n base+off<>w2n frame+64 ->w2n base+off<>w2n frame+184 ->
gas_cell en base off=gas_cell mid base off).
{ intros base off Limit A B;unfold gas_cell;rewrite(f_equal (@memory _ _)Same:memory en=memory u);apply Keep;
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
rewrite(WordFrame frame 168 ltac:(lia) ltac:(lia) ltac:(lia)),Handle in Seen;injection Seen as <-.
split;[rewrite(WordFrame msg 152 ltac:(lia) ltac:(lia) ltac:(lia));exact Slot|
rewrite(WordFrame w 72 ltac:(lia) ltac:(lia) ltac:(lia));exact Head].
Qed.
End Qaf0.

Module QEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbk QY QZ.
Open Scope N_scope.

Import QAp QaH Qar Qef QaX Qam Qad Qaw Qbe Qbw Qae.
Import QaQ Qbi Qxv Qaf0 Qa8.
Import Qaq.
Definition dispatch_warm_header {F}(s:state 64 F)frame msg:=
exists tab,gas_cell s frame 168=Word tab /\ordinary_warm_target s msg tab.
Theorem allocated_warm_header {F}(gate mid:state 64 F)frame msg bs tx fence first key owns:
runtime_tables_owning gate bs tx msg fence first owns ->heap_ptr_at gate key ->
frame_record frame ->unchanged_around_bytes gate mid (w2n key)20 ->w2n key+24<=scratchStart ->
dispatch_warm_header gate frame msg ->copied_warm_header mid frame msg.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Ptr (Lo & Hi & Al) Keep Room (tab & Slot & (Field & Head)).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell gate msg 152=Word(table_address item))in S.
rewrite Field in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app (os++fs) (item::rest) item (or_intror(or_introl eq_refl)))))as(L & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live L Wide (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Size.
assert(FrameEnd:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
exists(table_address item);unfold ordinary_warm_target,gas_cell in *;split.
- rewrite Keep;[exact Slot|right;rewrite frame_slot_offset by lia;lia].
- split;[split|lia];rewrite Keep;try assumption;left;rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia.
Qed.
End QEu.

Module Qcxk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaM Qay Qbc Qbq.
Import QcR Qbt QaSC QeX Qag Qan Qa5.
Import QasY.
Section Prefix.
Variables (mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Fixpoint site_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else match p with
|Dec _ _ _ b=>site_prefix_check b
|Seq a b=>site_prefix_check a &&site_prefix_check b &&(excludes_site mark allow b ||site_invariant_check leaf callee a)
|If _ a b=>site_prefix_check a &&site_prefix_check b
|While _ b=>site_prefix_check b &&ordinary_with_bytes b &&site_invariant_check leaf callee b
|DecCall _ _ f _ b=>allow f &&(excludes_site mark allow b ||callee p f) &&site_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee p f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Theorem site_prefix_sound p:site_prefix_check p=true ->forall s q t,code s=guest_table ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[site_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(child_code _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st (set_var m val st) eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(excluded_reach mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(site_invariant_check_sound root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix & Ordinary) & Body).
destruct(reached_ordinary_while_entries root start P e p same Ordinary
(site_invariant_check_sound root start P same leaf callee leaves calls _ Body) st site fin Root Init At)
as(head & AtHead & Live & [(_ & ->)|(BodyAt & BodyLive & InBody)]).
+ exact Live.
+ assert(StartCode:code start=guest_table)by(rewrite <-(reached_code _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _ (path_code _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Effect) & Rest);inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(excluded_reach mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End Qcxk.

Module Qaj2.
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
Import QG QJ Qaf QQ Qan Qaj Qab QT QN Qau QeJ Qa4 QbC Qcz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qe9 QrW QOL QFo Qdq Qbm QbN QaM7 QSP Qaa QU Qao Qah ProtectedGlobal QaW Qba.
Import Qbc QiQ Qbn QzO Qbh Qc0 QtP Qe0 QGq Q3m Qu1 Qrv Q2b Qay QKR QaM Qbq QZ QaI QY QoU QzF QaK.
Import Q6i.
Definition creation_read_site(q:prog 64):=match q with
|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition noncreation_dispatch_tail:=Dec(strlit "recipient")One recipient_load recipient_reads.
Example noncreation_read_exclusion:
forallb(excluded_entry creation_read_site dispatch_member)(functions guestAst)=true /\
excludes_site creation_read_site dispatch_member noncreation_dispatch_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_creation_read_excluded {F}(en u:state 64 F) ev msg bs q f args:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->ordinary_recipient_cells en msg bs ->
reached dispatch_body en q u ->calls_here q f args ->creation_read_site q=false.
Proof.
intros C Ev D Link (ptr & Low & High & Target & Dest) Visit Here.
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
destruct(ProofBatch0054.QGq.past_skipped_branch _ _ _ _ _ _ _ _ Zero Here Tail)as(R1 & _).
exact(excluded_reach creation_read_site dispatch_member (proj1 noncreation_read_exclusion)
noncreation_dispatch_tail s q u C (proj2 noncreation_read_exclusion) R1).
Qed.
End Qaj2.

Module Qam4.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qaeo QayF Qo8 QtR Qnh Qe0 QasV Qan QeX Qbt QJ Qaf Qay QG5 Qjx Qbp Qcc QbG Qca Qbo Qah Qcm.
Open Scope N_scope.
Import QN QY QZ Qaq QEu Qaf0 Qxv QiI.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import Qcxk Q6i Qaj2.
Definition allocation_query_site q:=creation_read_site q ||recipient_call_mark q.
Definition allocation_prefix_call q f:=dispatch_reader f ||fee_entry f ||allocation_query_site q.
Example allocation_prefix_check:
forallb(excluded_entry dispatch_alloc_mark dispatch_member)(functions guestAst)=true /\
site_prefix_check dispatch_alloc_mark dispatch_member pure_statement allocation_prefix_call dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.




Definition warm_header_address (frame msg tab addr:word 64):=
addr=(frame+n2w 168)%w \/addr=(msg+n2w 152)%w \/addr=(tab+n2w 72)%w.
End Qam4.

Module QdgV.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac QbS.
Import QpP QoA.
Local Opaque evaluate.
Import Qck Qoe QaS Qco Qau QeW Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbG Qbt Qan Qa4.
Import QeS QrK Qoe QbS Qck Qx7 QmT.
Import QoU Qbm QgG QEs QcY Qab.
Import QFs.
Import QOA QcD Q1x Qjx Q3j QeX Quk Qbp Qcc Q8a QbC Qaq QaC QaI QkW Qd2 Qca.
Import QhG QGQ Q2b Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4D.
Import asm.
Import panLang.
Import Qe0 QPf QKR.
Import Parameters.
Import Qlx.
Import QtR Qnh Qo8 Qaa.
Import QBM QBN.
Import QIy Qbv Qqt QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6J.
Import Qpf.
Import QCG QYf.
Import QmH Qam4 QzF QbX QaV QaDF Qac.
Lemma authorization_saved_word {F}(en:state 64 F) ev msg addr:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->memory t addr=memory s addr) ->
dispatch_prefix_frame en addr depth_authorizations.
Proof.
intros M Ev Cells Value Below Apart Delegate initial final At Run.
set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en (ev+n2w 112)%w) by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:preserves_phrase depth_prepare en P depth_authorizations).
{ refine(invariant_check_sound depth_prepare en P Same direct_prepare authorization_call _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold direct_prepare in Q;apply orb_true_iff in Q as[Pure|Q].
+ exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) p Pure s t r (path_code _ _ (proj1 M) _ _ Visit) E) Prior).
+ pose proof(path_mapped _ _ _ _ M Visit) as Ms.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) depth_keeps_active Visit)) as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)) by exact(eq_trans Global Ev).
destruct(prepare_store_exact p Q) as[Eq|[Eq|Eq]];subst p;pose proof(normal_store_flow _ _ _ _ _ E Flow) as ->;unfold P in *.
* rewrite(store_above _ _ _ _ _ (w2n ev+200) Ms (gas_address_eval s _ ev 200 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|lia].
* rewrite(store_above _ _ _ _ _ (w2n ev+192) Ms (gas_address_eval s _ ev 192 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|lia].
* pose proof(reservoir_message_read en s ev msg (proj1 M) Ev Dom Value Visit)as Local.
destruct(gas_cell s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w) by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg (n2w 48) Local) (frame_slot_read s ev 72 w Active D W) E)as(_ & _ & Keep).
rewrite Keep;[exact Prior|exact Apart].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold authorization_call in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;
pose proof(path_code _ _ (proj1 M) _ _ Visit) as C;pose proof Enter as(vs & _ & L & _).
+ unfold P in *;rewrite(Delegate p s args b ls rt r t Visit Here Enter E Flow);exact Prior.
+ assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) (function_body guestFn_frame_state_gas_used) eq_refl (set_locals ls(dec_clock s)) t r C E) Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.

Theorem authorization_dispatch_word {F}(en call:state 64 F) ev msg addr:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->memory t addr=memory s addr) ->
reached depth_prepare en dispatch_body call ->memory call addr=memory en addr.
Proof.
intros M Ev Cells Link Lo Apart Del At.
destruct dispatch_call_origin as(D & Parents).
destruct(reached_incoming _ _ _ D Parents depth_prepare en call dispatch_body (proj1 M) eq_refl eq_refl At dispatch_body_marked)
as(site & s & R & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold dispatch_named in Name;apply bool_decide_spec in Name;subst f.
apply(dispatch_path_sound en addr depth_prepare (installed_dispatch_path en addr
(authorization_saved_word en ev msg addr M Ev Cells Link Lo Apart Del)) en site s (proj1 M)(reached_root _ _)R).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
Qed.
End QdgV.

Module QOH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4 QkW QmH Qan Qcm QbG Qca Qbz Qav Qeq QZ QY Qd2 Qco QaL Qaa QJ Qaf QG QQ QN QT Qab QeA QU Qak Qai Qbs QaW.
Import Qag Qac QaS Qb8T QFs QhF QPg QCG Q3R Qj8 QoU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaK Qe0 QtP QdgV Qxv Qaf0 Qam4 Qaq.
Definition authorization_header_address ev msg tab a:=
warm_header_address ev msg tab a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w.

Theorem dispatch_seed_from_delegation {F}(en call:state 64 F) ev msg bs tab:
mapped en ->active_child en ev ->handler_frame_cells ev ->frame_record ev ->
gas_cell en ev 112=Word msg ->ordinary_recipient_cells en msg bs ->
gas_cell en ev 168=Word tab ->ordinary_warm_target en msg tab ->
w2n msg+176<=w2n tab ->w2n tab+88<=scratchStart ->
(forall p s args b ls rt r t,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall a,authorization_header_address ev msg tab a ->memory t a=memory s a) ->
reached depth_prepare en dispatch_body call ->
ordinary_recipient_cells call msg bs /\gas_cell call ev 168=Word tab /\ordinary_warm_target call msg tab.
Proof.
intros M Ev Cells (Lo & Hi & Al) Link (ptr & Low & High & Src & Dest) Handle (Slot & Head) Floor Bound Del To.
assert(Dim:w2n ev+280<=dimword 64)by exact(proj1 Cells).
assert(Frame:forall a,authorization_header_address ev msg tab a ->memory call a=memory en a).
{ intros a Member;refine(authorization_dispatch_word en call ev msg a M Ev Cells Link _ _ _ To).
- destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite frame_slot_offset by lia;lia.
- intros E;apply(f_equal w2n)in E;destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite !frame_slot_offset in E by lia;lia.
- intros p s args b ls rt r t At H Enter Run Flow;exact(Del p s args b ls rt r t At H Enter Run Flow a Member). }
unfold ordinary_warm_target,ordinary_recipient_cells,gas_cell in *.
split;[exists ptr;split;[exact Low|split;[exact High|split]]|split;[|split]];
rewrite Frame by(unfold authorization_header_address,warm_header_address;tauto);assumption.
Qed.
End QOH.

Module Qapa.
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
Import QG QJ Qaf QQ Qan Qaj Qab QT QN Qau QeJ Qa4 QbC Qcz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qe9 QrW QOL QFo Qdq Qbm QbN QaM7 QSP Qaa QU Qao Qah ProtectedGlobal QaW Qba.
Import Qbc QiQ Qbn QzO Qbh Qc0 QtP Qe0 QGq Q3m Qu1 Qrv Q2b Qay QKR QaM Qbq QZ QaI QY QoU QzF QaK.
Import Q6i Qaeq QajH.
Import QyX QtR Qnh.
Lemma recipient_writer_site q f args:
recipient_call_mark q=true ->calls_here q f args ->
dispatch_data_writer f=true /\f<>strlit "memcpy" /\dispatch_outer_site q f=true.
Proof.
intros Primary Here.
assert(Outer:dispatch_outer_site q f=true).
{ unfold dispatch_outer_site;rewrite Primary;destruct(negb _),(bool_decide _);reflexivity. }
split;[|split;[|exact Outer]];clear Outer;
destruct q;cbn[recipient_call_mark]in Primary;try discriminate;destruct Here as[<- <-];
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end;
apply andb_true_iff in Primary as[_ FQ];apply orb_true_iff in FQ as[FQ|FQ];apply bool_decide_spec in FQ;subst;
first[reflexivity|discriminate].
Qed.
End Qapa.

Module Qcxl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qyn Qag QJ Qaf Qan QN QT.
Import QcR Qg7.
Import QQ QG Qaa Qac Qab QHL.
Import Qcxk Qay.
Theorem mapped_site_prefix_check {F} root(start:state 64 F)(P:state 64 F->Prop) mark allowed leaf allow p:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->preserves_phrase root start P q) ->
(forall site f args,allow site f=true ->calls_here site f args ->preserves_invocation root start P site f args) ->
forallb(excluded_entry mark allowed)(functions guestAst)=true ->
site_prefix_check mark allowed leaf allow p=true ->forall st site fin,
reached root start p st ->P st ->reached p st site fin ->mark site=true ->P fin.
Proof.
intros M Move Leaves Calls Closed Check.
set(Live:=fun x:state 64 F=>exists u,mapped u /\P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Live x ->Live y).
{ intros x y G (u & Mu & Pu & Du & Bu & Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At (u & Mu & Pu & Du & Bu & Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:forall st site fin,code st=guest_table ->reached root start p st ->Live st ->
reached p st site fin ->mark site=true ->Live fin).
{ refine(site_prefix_sound mark allowed leaf allow root start Live Same _ _ Closed p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t (mapped_preserved _ _ _ _ E Mx)).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Leaves q Leaf x r t At (Get q x At Prior) E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Calls q f args Test Here x b ls rt r t At (Get q x At Prior) Enter E Flow). }
intros st site fin At Prior To Mark.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Get site fin (reached_trans _ _ _ _ _ _ At To)).
exact(Run st site fin (proj1 Ms) At (Pack st Ms (reached_byte_order _ _ _ _ At) Prior) To Mark).
Qed.
End Qcxl.

Module Qapb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQZ Qbg QZ QaK Qac Qaa Qae QGQ Qa4 QYf QmH Qjx Qbp Qag Qcc Qd2 QkW QeX Qbt QG5 QbC Qca Qaq Qff QaC QaI Qaj QY QU Qcm Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbG QcD Qc0 Qao.

Open Scope N_scope.
Local Opaque evaluate.

Import QZo QG8 Qkw QdI Qep QaQ QgM Qfm Qam Qe0 QtR Qnh QKR Qakm QdO QeL Q5l Qhv Qby QgC QaW Qad Qbj Qa2 QBM QBN.
Import Qo8 QasI.
Import QyX Qcxl Qcxk Qam4 Q6i Qaj2 QayF.
Definition allocation_scan_call q f:=
if allocation_query_site q then true else if fee_entry f then true else arithmetic_reader 8 f.
Example allocation_scan_checked:site_prefix_check dispatch_alloc_mark dispatch_member pure_statement allocation_scan_call dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem allocation_scan_prefix {F}(en gate:state 64 F) ev msg tab bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns:
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg in
let words:=fun s:state 64 F=>forall a,warm_header_address ev msg tab a ->memory s a=memory en a in
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->
owns fence(w2n first-w2n fence) ->scan en ->
(forall q f args,allocation_query_site q=true ->calls_here q f args ->
preserves_invocation dispatch_body en (fun s=>scan s /\ words s) q f args) ->
reached dispatch_body en dispatch_alloc gate ->scan gate /\words gate.
Proof.
intros scan words M Ev Rec Cells Msg Tab Region Seed Data AtGate.
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
scan s /\words s ->scan t /\words t).
{ intros s t Ms Eq D B (Gr & Keep);split.
- exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ms(f_equal fst Eq)(f_equal snd Eq)D B Region Gr).
- intros a Member;rewrite(f_equal fst Eq:memory t=memory s);now apply Keep. }
refine(mapped_site_prefix_check dispatch_body en (fun s=>scan s /\words s) dispatch_alloc_mark dispatch_member
pure_statement allocation_scan_call dispatch_body M Same _ _ (proj1 allocation_prefix_check) allocation_scan_checked
en dispatch_alloc gate (reached_root _ _) (conj Seed(fun a _=>eq_refl)) AtGate eq_refl).
- intros q Pure x o y At Prior Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
exact(Same x y Mx (arithmetic_read_only_sound no_reads no_reads_sound q Pure x y o (proj1 Mx)Run) D B Prior).
- intros q f args Test Here;unfold allocation_scan_call in Test.
destruct(allocation_query_site q)eqn:Query;[exact(Data q f args Query Here)|].
destruct(fee_entry f)eqn:Fee.
+ intros x p ls rt o y At (Gr & Keep) Enter Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Gr))as(hp & os & fs & warm & Ptr & Al & Max & _).
pose proof(dispatch_fee_names x y _ _ _ _ _ _ (proj1 Mx) Fee Enter Run)as G.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Ev).
assert(Outside:forall a,(forall i,List.In i [64;72;184;192] ->a<>(ev+n2w i)%w) ->memory y a=memory x a).
{ intros a Sep;exact(run_memory_cell p(set_locals ls(dec_clock x))a (proj1 Mx)
(fee_outside_offsets x f args p ls rt ev a (proj1 Mx)Cur Cells Sep Fee Enter)
(_,_) (reached_root _ _)(Qbo.checked_callee _ _ _ _ _ _ (proj1 Mx)Enter)o y Run). }
pose proof(proj1 Rec)as Lo;pose proof(proj1 Cells)as Hi;change(w2n hp<=scratchStart)in Max.
split.
* refine(registered_scan_message_field x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia) ltac:(lia) ltac:(lia) Mx (proj1 Gr)(proj2 Gr) Region Ptr Top Al(conj(N.le_refl _)Max)
(fun k I=>G k(or_intror I)) D B _).
intros a Fit _;apply Outside;intros i I E;apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];
rewrite frame_slot_offset in E by lia;lia.
* intros a Member;rewrite Outside;[now apply Keep|].
intros i I E;apply(f_equal w2n)in E;destruct Member as[Eq|[Eq|Eq]];subst a;
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
+ intros x p ls rt o y At Prior (vs & Args & Look & Tick) Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same x y Mx (arithmetic_reader_sound 8 f Test vs p ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx)Run) D B Prior).
Qed.
End Qapb.

Module QD4.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qao Qo8 Qaeq QJ Qaf QrW Qe9 Q2b Qay QN QT Qbl QcQ Qahh Qe0 Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qan Q6i QyX Qnh QaqQ.
Definition outside_warm_set f:=dispatch_member f &&negb(bool_decide(f=strlit "warm_address")).
Example warm_set_exclusion:forallb(excluded_entry(matches_dispatch_set warm_addresses)outside_warm_set)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_warm_set_caller {F}(x a:state 64 F) f args body ls rt:
code x=guest_table ->dispatch_data_writer f=true ->QJ.entry_call x f args body ls rt ->
reached body (set_locals ls(dec_clock x))(dispatch_set_call warm_addresses)a ->f=strlit "warm_address".
Proof.
intros C W En At;destruct(decide(f=strlit "warm_address"))as[E|N];[exact E|].
assert(Out:outside_warm_set f=true).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
pose proof(excluded_body _ _ warm_set_exclusion _ _ _ _ _ _ C En Out)as Safe.
pose proof(excluded_reach _ _ warm_set_exclusion body (set_locals ls(dec_clock x)) _ _ C Safe At)as Bad;discriminate Bad.
Qed.

Lemma copied_warm_shape q f args:
copied_warm_call q=true ->calls_here q f args ->f=strlit "warm_address" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[copied_warm_call];try discriminate;intros Test [<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Lemma delegated_read_shape q f args:
delegated_key_call q=true ->calls_here q f args ->f=strlit "ext_code_of" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[delegated_key_call];try discriminate;intros Test [<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Theorem copied_account_set_query {F}(mid u a:state 64 F)q f args p ls rt key top owns tab:
code mid=guest_table ->aligned 3 key ->w2n key+24<=w2n top ->has_word mid(strlit "daddr")key ->
reached dispatch_copy_rest mid q u ->dispatch_data_writer f=true ->dispatch_buffer_site q f=true ->
calls_here q f args ->QJ.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=transaction_reads \/tab=block_reads) ->has_word a(strlit "addr")key /\owned_query 20(add_interval owns key top)key.
Proof.
intros C Al Size Word At W Mark Here En Inside Read.
unfold dispatch_buffer_site in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Delegated|Warm].
- destruct(delegated_read_shape q f args Delegated Here)as[-> ->].
exact(delegated_read_query mid u a q p ls rt tab key top owns C Word Al Size At Delegated En Inside Read).
- destruct(copied_warm_shape q f args Warm Here)as[-> ->].
pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body _ _ read_helpers_closed _ _ _ _ _ _ Cu En eq_refl)as Safe.
pose proof(excluded_reach _ _ read_helpers_closed p (set_locals ls(dec_clock u)) _ _ Cu Safe Inside)as Bad.
destruct Read as[->| ->];discriminate Bad.
Qed.

Lemma outer_dispatch_cold q f args:
dispatch_data_writer f=true ->dispatch_outer_site q f=true ->calls_here q f args ->f<>strlit "warm_address".
Proof.
intros W Test H ->.
unfold dispatch_outer_site in Test;rewrite W in Test.
change((recipient_call_mark q ||plain_dispatch_read q)=true)in Test.
apply orb_true_iff in Test as[T|T].
- destruct q;cbn[recipient_call_mark]in T;try discriminate T.
destruct H as[-> _];repeat match type of T with context[match ?v with _=>_ end]=>destruct v;try discriminate T end.
apply andb_true_iff in T as[_ Bad];discriminate Bad.
- destruct q;cbn[plain_dispatch_read]in T;try discriminate T;destruct H as[-> _];discriminate T.
Qed.
End QD4.

Module QdgW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QalN QdI QMS QPr QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qla QbF Qaz QLr QyI QdK Qdg QtI Qh2 Qaj Qa7 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q1y Qas Qaw QaH Qbi QajV Qcr Qe9 QaqP Qkq Qam Qar QaR Qa2 Qbj QbK Qad QY QaX QZ QaJ QU Qbl QiX Qbe Qbw QaG.
Import lemmas.
Import QkL Qbi Qkq QeM Qa3 QqG QuM Qbd.
Import Qam4 Qaq Qae.
Lemma warm_header_ranges {F}(s:state 64 F)bs tx msg fence first owns frame tab:
runtime_tables_owning s bs tx msg fence first owns ->gas_cell s msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->
exists hp,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\forall a,warm_header_address frame msg tab a ->
(a=(frame+n2w 168)%w /\w2n a=w2n frame+168 /\scratchStart<=w2n a) \/
(w2n msg<=w2n a /\w2n a+8<=w2n hp).
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot (Lo & Hi & Al) Floor.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & Stride);change(gas_cell s msg 152=Word(table_address item))in S.
rewrite Slot in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app (os++fs) (item::rest) item (or_intror(or_introl eq_refl)))))as(L & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live L Wide (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Size.
exists hp;split;[exact H|split;[exact Max|]].
intros a [E|[E|E]];subst a.
- left;split;[reflexivity|];rewrite frame_slot_offset by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QdgW.

Module Q5d.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsR QbS Qav QdK Qfx Qeu Qbo Qab QQ Qak Qaf QJ Qan QG Qaa Qac QeC QN QT.

Open Scope N_scope.
Local Opaque evaluate.

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=
Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example empty_decl:
FLOOKUP guest_table(strlit "acct_empty")=
Some([],(function_body guestFn_acct_empty,One)).
Proof. vm_compute;reflexivity. Qed.

Local Definition read_account_helpers f:=
bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "acct_empty").

Local Example read_account_checked:
checked_frame_control (fun _=>false) read_account_helpers (function_body guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_empty_account_keeps_high input ctxt initial k s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)(function_body guestFn_acct_empty)s ->
scratchStart<=w2n a ->
evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Decls Visit Above Run.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Make & Rest & Tail & Frame & Tick).
lazymatch type of Args with extra.OPT_MMAP _ ?es = _=>set(operands:=es)in * end.
assert(Here:calls_here (function_body guestFn_acct_empty)(strlit "acct_new")operands)
by(split;reflexivity).
assert(Entry:QJ.entry_call s(strlit "acct_new")operands body ls rt).
{ exists vs;split;[exact Args|split;[exact Lookup|eapply returned_bind_has_clock;exact Run]]. }
assert(Root:global_word start(strlit "empty_trie_root")).
{ change(global_word initial(strlit "empty_trie_root")).
eapply(install_word _ guestAst _ initial false);[discriminate|exact Decls|vm_compute;reflexivity]. }
pose proof(account_constructor_writes start s _ _ body ls rt a Map
(Qav.declaration_base _ _ _ Decls)Root Visit Here Entry Above)as Writes.
pose proof(run_memory_cell body (set_locals ls(dec_clock s))a Code Writes
(body,set_locals ls(dec_clock s))(reached_root _ _)
(Qbo.checked_callee _ _ _ _ _ _ Code Entry)_ _ Make)as Keep.
change(memory(state_frame t)a=memory s a).
rewrite Frame,(direct_return_frame _ _ _ _ Tail);exact Keep.
Qed.

Definition returning_optional_account_cell_from {F} root(start:state 64 F)a:Prop:=
forall s t value,
reached root start(function_body guestFn_get_account_optional)s ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.




Theorem initialized_scoped_get_account_keeps_high input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start root scope ->
returning_optional_account_cell_from root scope a ->
reached root scope(function_body guestFn_get_account)s ->
scratchStart<=w2n a ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Decls start Root Optional Visit Above Run.
assert(Code:code start=guest_table).
{ change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial Decls). }
pose proof(path_code QG.entry_call start Code _ _ Root)as ScopeCode.
set(P:=fun u:state 64 HostMemory.HostMemory=>memory u a=memory s a).
assert(Calls:returning_frame_calls root scope P read_account_helpers).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold read_account_helpers in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f.
- unfold lookup_code in Lookup;rewrite optional_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold P in *;change(memory v a=memory s a).
rewrite(Optional u v value At Eval);exact Before.
- unfold lookup_code in Lookup;rewrite empty_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold P in *;change(memory v a=memory s a).
rewrite(initialized_empty_account_keeps_high input ctxt initial k u v value a Decls (reached_trans _ _ _ _ _ _ Root At) Above Eval);
exact Before. }
exact(checked_normal_frame_control root scope P ScopeCode(fun _=>false)read_account_helpers
Calls ltac:(intros p No;discriminate No) _ read_account_checked s t _ Visit Run Logic.I eq_refl).
Qed.
End Q5d.

Module QdgX.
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
Import QrF Qb6 Qah Qab5 Qp2 Qav Qak QaG QaoP QpG QQ QG5 Qcb Qai QaDM Qaf QfE Qan QJ Qaa QN Qad Qa4 Qaot QG Qao Qe3 QaBC QaE1 Qae Qfg.

Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Import QT Qam4 QdgW QaQ Qaq QZ QY Qq5 Q5d QcP QPi Qap.

Theorem primary_witness_header input ctxt s0 k en last rv nib frame msg tab bs tx fence first owns sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
runtime_tables_owning en bs tx msg fence first owns ->gas_cell en msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n frame+168 ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n msg ->w2n sponge_frontier<=w2n msg ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,warm_header_address frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At Gr Slot Rec Order Room Sp Cap Nib NBound Sponge U P Run Time a Member.
destruct(warm_header_ranges en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
destruct(Bounds a Member)as[(_ & Off & High)|(Lo & End)].
- exact(reached_witness_high_cell input ctxt s0 k en last rv nib a hp sp lower D At High H Max Sp ltac:(lia) U P Time Nib ltac:(lia) Run).
- refine(witness_word_kept en last a rv (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At) _ Run).
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib ltac:(lia) ltac:(lia) U P Run Time).
Qed.

Theorem primary_empty_header input ctxt s0 k en last rv frame msg tab bs tx fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_acct_empty)en ->
mapped en ->runtime_tables_owning en bs tx msg fence first owns ->gas_cell en msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->
evaluate(function_body guestFn_acct_empty,en)=(Some(panSem.Return rv),last) ->
forall a,warm_header_address frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At M Gr Slot Rec Order Run a Member.
destruct(warm_header_ranges en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
destruct(Bounds a Member)as[(_ & _ & High)|(Lo & End)].
- exact(initialized_empty_account_keeps_high input ctxt s0 k en last rv a D At High Run).
- exact(empty_account_preserves_older en last hp rv M H Max Run a ltac:(lia)).
Qed.

Theorem primary_key_header {F}(en last:state 64 F)rv buf frame msg tab bs tx fence first owns:
code en=guest_table ->runtime_tables_owning en bs tx msg fence first owns ->gas_cell en msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n msg ->
evaluate(function_body guestFn_sk_make,en)=(Some(panSem.Return rv),last) ->
forall a,warm_header_address frame msg tab a ->memory last a=memory en a.
Proof.
intros C Gr Slot Rec Order Room Buf Before Run a Member.
destruct(warm_header_ranges en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
apply(proj2(storage_key_range en last buf rv C Buf ltac:(pose proof(w2n_lt msg);lia) Run));right.
destruct(Bounds a Member)as[(_ & _ & High)|(Lo & End)];lia.
Qed.
End QdgX.

Module QcPd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QalN QdI QMS QPr QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qla QbF Qaz QLr QyI QdK Qdg QtI Qh2 Qaj Qa7 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q1y Qas Qaw QaH Qbi QajV Qcr Qe9 QaqP Qkq Qam Qar QaR Qa2 Qbj QbK Qad QY QaX QZ QaJ QU Qbl QiX Qbe Qbw QaG.
Import lemmas.
Import QkL Qbi Qkq QeM Qa3 QqG QuM Qbd.
Definition warm_peer_frame {F}(s t:state 64 F)msg:=forall h ws,
List.Forall2(represents_block_row s msg)message_access_rows ws ->
(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->
contained_word b len a ->memory t a=memory s a.

Theorem warm_peer_header_cells {F}(s t:state 64 F)bs tx msg fence first owns tab:
runtime_tables_owning s bs tx msg fence first owns ->
gas_cell s msg 152=Word tab ->
(forall a,contained_word fence(w2n first-w2n fence)a ->memory t a=memory s a) ->
warm_peer_frame s t msg ->
gas_cell t msg 152=gas_cell s msg 152 /\gas_cell t tab 72=gas_cell s tab 72.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Words Peers.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & Stride);change(gas_cell s msg 152=Word(table_address item))in S.
rewrite Slot in S;injection S as ->.
assert(Ready:forall r,List.In r(item::rest) ->reusable_instance_ready s hp r).
{ intros r InR;exact(proj1(proj1 Gr r(in_or_app (os++fs) (item::rest) r (or_intror InR)))). }
destruct(Ready item(or_introl eq_refl))as(L & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live L Wide (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Size.
unfold gas_cell;split.
- apply Words;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- refine(Peers hp (item::rest) Warm Ready item (or_introl eq_refl) (table_address item) 88 _ (or_introl(conj eq_refl eq_refl)) _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import Qup Qaq Qae.
Theorem account_row_set_high {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
((List.In spec(block_rows++[account_index_table]) /\gas_cell s bs(record_offset spec)=Word dst) \/
(List.In spec tx_rows /\gas_cell s tx(record_offset spec)=Word dst)) ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Choice M D K V Run a Hi.
assert(Bound:exists r,List.In r((os++fs)++ws) /\table_address r=dst).
{ destruct Choice as[(InS & Slot)|(InS & Slot)].
- destruct(row_binding_member s bs _ _ spec Block InS)as(pre & r & post & -> & ((_ & S) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;now left|rewrite Slot in S;congruence].
- destruct(row_binding_member s tx _ _ spec Tx InS)as(pre & r & post & -> & ((_ & S) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;apply in_or_app;right;now left|rewrite Slot in S;congruence]. }
destruct Bound as(r & InR & <-).
exact(reusable_set_high s t hp r key value ret (proj1(proj1 Gr r InR)) H Max M D K V Run a Hi).
Qed.
End QcPd.

Module QdgY.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QbH QcPd QOr QHX Qam4 Qaq.
Import Parameters.
Theorem account_set_header_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) owns frame tab spec dst key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->frame_record frame ->gas_cell s msg 152=Word tab ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
((List.In spec(block_rows++[account_index_table]) /\gas_cell s bs(record_offset spec)=Word dst /\block_set_query s tx spec owns key) \/
(List.In spec tx_rows /\gas_cell s tx(record_offset spec)=Word dst /\List.In(record_offset spec)[8;24;40;56] /\
w2n key+record_key_size spec<=dimword 64 /\
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x))) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
forall a,warm_header_address frame msg tab a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M Rec Tab Scan Choice D K V Run a Member.
destruct(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan)as(Runtime & Cat).
destruct Member as[->|Low].
- refine(account_row_set_high s t bs tx msg fence first owns spec dst key value ret Runtime _ M D K V Run _ _).
+ tauto.
+ destruct Rec as(Lo & Hi & _);change(w2n heap_limit)with scratchStart;
rewrite frame_slot_offset by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Frame:(forall x,contained_word fence(w2n first-w2n fence)x ->memory t x=memory s x) /\warm_peer_frame s t msg).
{ destruct Choice as[(Bin & BSlot & Query)|(Tin & TSlot & Mark & Fit & Query)].
- destruct(bound_block_query_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Bin BSlot Query D K V Run)as(_ & Words).
split;[exact(fun x=>Words fence _ x Fence)|exact(block_set_keeps_warm_rows s t bs tx msg fence first owns spec dst key value ret Runtime Bin BSlot M D K V Run)].
- destruct(bound_transaction_owned_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Tin Mark TSlot Fit Query D K V Run)as(_ & Words & Peers).
exact(conj(fun x=>Words fence _ x Fence)Peers). }
destruct(warm_peer_header_cells s t bs tx msg fence first owns tab Runtime Tab (proj1 Frame)(proj2 Frame))as(MsgWord & TabWord).
destruct Low as[->| ->];assumption.
Qed.
End QdgY.

Module QdgZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyX QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qla Qcd Qbb Qbv Qga Qbr QkA QaV QbF Qan Qbh QfB QaS QeA QgM QdO QTb Q8S Qhu Qik Qa7 QcP Qao QeL QaQ QdI Qep Qaw Qam Qad Qfm Qbl Qas QZ QY Qab QbI Qbd Qaz QfU QdB Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qcr QaJ Qar Qan5 QaOX Qe9 QrW QbH QbT QaR Qa3 Qb8 Qbe QaD Qnn Qaj Qbv Qah.
Local Abbreviation row:=(Build_record_table 40 52 56 8).

Import QcQ QajH Qakq QcPd QdgY Qam4 Qaq.
Theorem code_set_headers {F}(start x z:state 64 F) body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
frame_record frame ->gas_cell call msg 152=Word tab ->forall a,warm_header_address frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At (bs0 & Bs0 & Sk) En Eval Flow (Gr & Ix) Rec Handle.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
set(key:=block_key_address bs).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(account_set_header_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab row dst key (n2w 1) v BsO TxO FenceO Mx Rec Handle Gr _ Dst Key Val Eval).
right;split;[exact Tin|split;[exact Slot|split;[cbn;tauto|split;[change(w2n key+52<=dimword 64);lia|]]]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.

Theorem address_set_headers {F}(x z:state 64 F) field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->mapped x ->(field=transaction_reads \/field=block_reads) ->(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
frame_record frame ->gas_cell call msg 152=Word tab ->forall a,warm_header_address frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases (key & Named & Query) En Eval Flow (Gr & Ix) Rec Handle.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(account_set_header_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab (Build_record_table 8 20 24 32) dst key (n2w 1) v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
right;split;[left;reflexivity|split;[exact Slot|split;[left;reflexivity|exact Query]]].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(account_set_header_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab account_index_table dst key (n2w 1) v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
left;split;[apply in_or_app;right;now left|exact(conj Slot(or_introl Query))].
Qed.
End QdgZ.

Module Qaps.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4 QZo Qrq QkW Qs6 QmH QGQ Qan QdO Qcm QbG QB7 QJx Qpj Qca Qbz Qav Qqn Qkw QdI Qep QuV QaH QgX QdB Qhh QaQ QBn Q8D QgM Qaw Qbl Qas QfU Qfm Qam Qeq Qc7 QiI Qbk Qad QY QZ Qae QPI QAh QgC Qh0 Qajx QfC QaK Qco QaL Qd2 Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qab QaS QeA QU Qak Qai Qbg Qbs QdE ProtectedGlobal Qah QaW.
Import QtP Q6i QakO QzF.
Import Qxv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QajH Qakq Qe9 QrW Q1T QdJ Qap Qik Qb6 QwS Qaz QaK QapM Qalh QJR QyX QhF Qao Qe0 Qnh QtR QBM QBN.
Import Qapa Qapb Qam4 Qaeo QG5 Qbt QEu Qaf0 Qakr Qaj2 QD4 Qo8 Qaeq Qbl.
Import QeL Qbd QbC Qcb Qcd Qaq QdgX QdgZ Q7j Q4d QJL Qcr Qqk QcQ QzO.

Theorem primary_query_headers input ctxt s0 k x z lower site fn argv body ls rt r frame tab bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first key:
let start:=set_clock k s0 in let en:=set_locals ls(dec_clock x)in
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->
reached QG.entry_call start body en ->mapped x ->recipient_call_mark site=true ->calls_here site fn argv ->
QJ.entry_call x fn argv body ls rt ->has_word en(strlit "addr")key ->sourceBase<=w2n key ->w2n key+20<=w2n bs ->
frame_record frame ->gas_cell en msg 152=Word tab ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n(block_key_address bs)+52<=w2n bo ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall q u,reached body en q u ->installed_key_address u) ->
(forall u,reached body en after_block_read u ->exists nib,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl) ->
(forall u o t,reached body en after_block_read u ->evaluate(after_block_read,u)=(o,t) ->launch_flow o ->lower<=clock t ->
exists sp,FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168) ->
evaluate(body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->scan en ->
forall a,warm_header_address frame msg tab a ->memory z a=memory en a.
Proof.
intros start en base owns scan D M Global Mx Primary Here Enter Key Low High Rec Slot Order Room
Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo KeyBo KeyArr ArrTx U P KeyAt NibAt SpAt Eval Flow Cut Init.
pose proof(recipient_writer_site site fn argv Primary Here)as(Writer & NC & _).
assert(Names:fn=strlit "is_account_alive" \/fn=strlit "ext_code_of").
{ destruct site;cbn[recipient_call_mark]in Primary;try discriminate;destruct Here as[<- <-].
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end.
apply andb_true_iff in Primary as[_ Pass];apply orb_true_iff in Pass as[Eq|Eq];apply bool_decide_spec in Eq;auto. }
assert(Non:account_leaf fn=false)by(destruct Names as[->| ->];reflexivity).
assert(NB:fn<>strlit "compute_jumpdests")by(destruct Names as[->| ->];discriminate).
assert(Reg:owns fence(w2n first-w2n fence))by(left;left;right;auto).
assert(Sub:forall b len,add_interval base packet stop b len ->owns b len)by(intros b len [I|I];[left;now left|now right]).
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,warm_header_address frame msg tab a ->memory u a=memory en a).
assert(HSlot:forall u,W u ->gas_cell u msg 152=Word tab).
{ intros u Keep;unfold gas_cell;rewrite Keep;[exact Slot|right;now left]. }
assert(Move:forall u t,mapped u ->memory_globals t=memory_globals u ->memaddrs t=memaddrs u ->be t=be u ->
scan u /\W u ->scan t /\W t).
{ intros u t Mu E Dom B (Gr & Old);split.
- exact(registered_scan_same_data u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)Dom B Reg Gr).
- intros a Member;rewrite(f_equal fst E:memory t=memory u);exact(Old a Member). }
assert(Tree:scan z /\W z).
{ refine(checked_callee_tree x z fn argv body ls rt r (fun s=>scan s /\W s) lower account_atom account_leaf 5
Mx Move _ _ Non (account_writer_checked fn Writer NC NB) Enter Eval Flow Cut (conj Init(fun a _=>eq_refl))).
- intros q u o t Mark At Run Out Time (Gr & Old).
pose proof(path_mapped _ _ _ _ (Mx:mapped en) At)as Mu.
apply orb_true_iff in Mark as[Witness|SetterMark].
+ apply account_witness_site_exact in Witness;subst q.
destruct(NibAt u At)as(nib & Nw & Below).
destruct(SpAt u o t At Run Out Time)as(sp & SPtr & Cap).
pose proof(reached_trans _ _ _ _ _ _ Global At)as All.
split;[exact(proj1(ordinary_witness_scan input ctxt s0 k u t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o D All Nw Below Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo U P Run Out Time Gr))|].
destruct(witness_flow_return u t o(proj1 Mu) Run Out)as[v ->].
intros a InA;rewrite(primary_witness_header input ctxt s0 k u t v nib frame msg tab bs tx fence first owns sp lower D All (proj1(proj1 Gr)) (HSlot u Old) Rec Order Room SPtr Cap Nw ltac:(lia) ltac:(lia) U P Run Time a InA);exact(Old a InA).
+ destruct(dispatch_set_site_exact q SetterMark)as[field ->].
destruct(dispatch_set_exit field u t o (proj1 Mu) Run Out)as(pc & l & sh & v & fin & En & SetRun & ->).
set(sub:=set_locals l(dec_clock u))in *.
destruct(Move u sub Mu eq_refl eq_refl eq_refl(conj Gr Old))as(SG & WO).
assert(Post:scan fin /\W fin).
{ assert(Keep: (scan fin /\forall a,wrapper_saved_word pl bo a ->memory fin a=memory sub a) /\
(forall a,warm_header_address frame msg tab a ->memory fin a=memory sub a)).
{ destruct(decide(field=transaction_code))as[->|Other].
- pose proof(reached_trans _ _ _ _ _ _ Global At)as All;pose proof(KeyAt _ _ At)as Addr.
split;[exact(ordinary_dispatch_code_set start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M All Addr En SetRun I SG)|].
exact(code_set_headers start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub M All Addr En SetRun I SG Rec (HSlot sub WO)).
- assert(Cases:field=Qe9.transaction_reads \/field=block_reads).
{ destruct field;try tauto;exfalso;pose proof(dispatch_warm_set_caller x u fn argv body ls rt (proj1 Mx)Writer Enter At);destruct Names as[->| ->];congruence. }
destruct(recipient_call_shape site fn argv Primary Here)as(Read & Args).
destruct(read_helper_lookup fn Read)as(p0 & sh0 & Look & Check).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Look Found)as ->.
assert(Local:has_word u(strlit "addr")key).
{ apply(read_key_at_site p0 en key (proj1 Mx)Check Key _ u At);destruct Cases as[->| ->];reflexivity. }
assert(Lo:88<=w2n key)by(unfold sourceBase in Low;lia).
split;[exact(ordinary_dispatch_address_set u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Cases (ex_intro _ key(conj Local(conj Lo High))) En SetRun I SG)|].
refine(address_set_headers u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub Mu Cases _ En SetRun I SG Rec (HSlot sub WO)).
exists key;split;[exact Local|apply(low_address_query bs key owns);try assumption].
left;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
split;[exact(proj1(proj1 Keep))|intros a InA;exact(eq_trans(proj2 Keep a InA)(WO a InA))]. }
exact(Move fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl Post).
- intros q g xs u pc l sh o t Leaf At H En sub Run Out Time (Gr & Old).
pose proof(path_mapped _ _ _ _ (Mx:mapped en) At)as Mu.
pose proof(entry_reached body en q u g xs pc l sh At H En)as Into;fold sub in Into.
unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq);apply bool_decide_spec in Eq;subst g0.
cbn[List.map List.In]in Member;destruct Member as[<-|[<-|[]]].
+ pose proof(KeyAt _ _ At)as Addr.
split;[exact(proj1(ordinary_storage_key_scan u t xs pc l sh o bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Addr PlBs KeyBo KeyArr ArrTx En Run Out Gr))|].
destruct(quiet_call_finishes_as_return u t (strlit "sk_make") xs pc l sh o(proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
destruct En as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->;destruct Addr as(bs0 & Bs0 & Sk).
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
intros a InA;rewrite(primary_key_header sub t v (block_key_address bs)frame msg tab bs tx fence first owns (proj1 Mu)(proj1(proj1 Gr))(HSlot sub Old)Rec Order Room Sk ltac:(lia) Run a InA);exact(Old a InA).
+ split;[exact(proj1(empty_registered_scan u t xs pc l sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mu En Run Out Gr Reg Pl Bo))|].
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs pc l sh o(proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
destruct En as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
intros a InA;rewrite(primary_empty_header input ctxt s0 k sub t v frame msg tab bs tx fence first owns D
(reached_trans _ _ _ _ _ _ Global Into) Mu (proj1(proj1 Gr))(HSlot sub Old)Rec Order Run a InA);exact(Old a InA). }
exact(proj2 Tree).
Qed.
End Qaps.

Module QHP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4 QZo Qrq QkW Qs6 QmH QGQ Qan QdO Qcm QbG QB7 QJx Qpj Qca Qbz Qav Qqn Qkw QdI Qep QuV QaH QgX QdB Qhh QaQ QBn Q8D QgM Qaw Qbl Qas QfU Qfm Qam Qeq Qc7 QiI Qbk Qad QY QZ Qae QPI QAh QgC Qh0 Qajx QfC QaK Qco QaL Qd2 Qaa Qac Qag QaY QJ Qaf QG QQ QN QT Qab QaS QeA QU Qak Qai Qbg Qbs QdE ProtectedGlobal Qah QaW.
Import QtP Q6i QakO QzF.
Import Qxv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QajH Qakq Qe9 QrW Q1T QdJ Qap Qik Qb6 QwS Qaz QJL QaK QapM Qalh QJR QyX QhF Qao Qe0 Qnh QtR QBM QBN.
Import Q57 QOH Qaps Qaaz Qapa Qapb Qam4 Qaeo QG5 Qbt QEu Qaf0 Qakr Qaj2 QD4 Qo8 Qaeq Qbl.
Import Qaq QFg Qxj QUy QLv Qn2 Qbw Qhv Qh0 QbC Qc0.




Lemma authorization_words_outside (frame msg tab written pl bo a:word 64):
frame_record frame ->w2n msg+176<=w2n written ->w2n tab+88<=w2n written ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->
w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Proof.
intros(Lo & Hi & Al) Msg Tab Pl Bo WordAt;pose proof(w2n_lt written)as Wd;change(w2n heap_limit)with scratchStart.
destruct WordAt as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early as[<-|[<-|[<-|[<-|[]]]]];left;rewrite frame_slot_offset by lia;lia.
- destruct Inside;left;lia.
- subst a;right;rewrite frame_slot_offset by(pose proof(w2n_lt frame);unfold scratchEnd,scratchStart in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;left;rewrite frame_slot_offset by lia;lia.
- subst a;left;rewrite frame_slot_offset by lia;lia.
- subst a;left;rewrite frame_slot_offset by lia;lia.
- subst a;left;rewrite frame_slot_offset by lia;lia.
Qed.
End QHP.

Module QaaA.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QxQ.
Import Qall QBJ Qep QaaV.
Definition named_builder_index_covered {F}(s:state 64 F) hp (X:word 64->N->Prop):=
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len.
Theorem registered_scan_index_owned_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp top (owns X:word 64->N->Prop):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
index_message_separation s msg ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\index_message_separation t msg /\
covers_runtime_lookup t bs tx msg owns X /\named_builder_index_covered t top X.
Proof.
intros M Scan IxSep H Stop Al Span Cover IxCover G Dom Byte Keep.
split;[exact(registered_scan_keeps_read_cover s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Scan H Stop Al Span Cover IxCover G Dom Byte Keep)|].
destruct Scan as(Tables & h & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Rest).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Bound & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,lookup_layout_cell bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & k & Owned & Inside);exact(Keep b k a Owned Inside). }
assert(NewName:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index)))by(rewrite G by(cbn;tauto);exact Name).
assert(NewReady:instance_ready t top index).
{ destruct Ready as(L & W & S0 & Ct);split;[exact L|split;[exact W|split;[exact S0|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Ct (proj1 Span) W eq_refl Dom Byte).
intros b k a Seg C;exact(Keep b k a(IxCover index Name (conj L(conj W(conj S0 Ct))) b k Seg) C). }
assert(NewIndex:named_builder_index_covered t top X).
{ intros ix Ni Ri;rewrite NewName in Ni;injection Ni as Addr.
pose proof(reusable_address_unique t top top index ix (fresh_instance_is_reusable _ _ _ NewReady)
(fresh_instance_is_reusable _ _ _ Ri) Addr)as ->;exact(IxCover ix Name Ready). }
split;[|split;[|exact NewIndex]].
2:{ apply(lookup_coverage_return s t bs tx msg fence first hp top owns X Tables H (proj1 Span) Dom Byte Cover).
intros os1 fs1 ws1 B0 T0 W0 G0 a C;destruct(Cover hp os1 fs1 ws1 H B0 T0 W0 G0 a C)as(b & k & Owned & Inside);exact(Keep b k a Owned Inside). }
refine(index_separation_memory_frame s t msg hp top index ws0 IxSep H ltac:(lia) (proj1 Span)
Name (G (builder_index_name false) ltac:(cbn;tauto)) Ready Warm _ Dom Byte _ _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))).
- intros a C;apply Read;right;right;left;exact C.
- intros b k a Seg C;exact(Keep b k a (IxCover index Name Ready b k Seg) C).
- intros r I b k a Seg C;apply Read;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact I|auto].
Qed.
End QaaA.

Module QadM.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QxQ.
Import QBJ Qep QaaV.
Import QaaA QtS Qxj Qhv Qall Qef QUy QUQ.
Definition before_authorization_tables (written base:word 64)(len:N):=
88<=w2n base /\24<=len /\w2n base+len<=w2n written.

Lemma lookup_before_authorization {F}(s:state 64 F)bs tx msg fence first written owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s written ->88<=w2n bs ->
covers_runtime_lookup s bs tx msg owns (before_authorization_tables written).
Proof.
intros (h & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Rest) H Bs.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
intros hp os fs ws Ptr B T W Gr a Cell.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]].
- exists bs,80;split;[unfold before_authorization_tables;lia|exact C].
- exists tx,72;split;[unfold before_authorization_tables;lia|exact C].
- exists msg,176;split;[unfold before_authorization_tables;lia|exact C].
- destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Live).
exists b,len;split;[exact(reusable_table_contents_segments s written _ _ _ _ Live Base Stride b len Seg)|exact C].
Qed.

Lemma authorization_group_with_initial_cover {F}(s:state 64 F) written second:
authorization_tables s written second ->
exists hp a b,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
instance_group s hp (before_authorization_tables written)[auth_row written a;auth_row second b].
Proof.
intros(hp & a & b & H & A & Cap & Rows & Peers);exists hp,a,b;split;[exact H|split;[exact A|split;[exact Cap|]]].
split;[|exact Peers];intros row I;destruct(Rows row I)as(Ready & Sep);split;[exact Ready|].
intros base len ptr k (Low & Size & End) Seg.
pose proof(Sep prefix_base(w2n written-w2n prefix_base) ptr k (conj eq_refl eq_refl) Seg)as Apart.
unfold segment_apart in *;change(w2n prefix_base)with 88 in Apart;lia.
Qed.

Theorem authorization_catalog_at_loop_head {F}(s head:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first written top owns:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->88<=w2n bs ->heap_ptr_at s written ->written_frame s head written ->
heap_ptr_at head top ->aligned 3 top ->w2n top<=w2n heap_limit ->
let X:=before_authorization_tables written in
read_covered_scan head bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
index_message_separation head msg /\covers_runtime_lookup head bs tx msg owns X /\named_builder_index_covered head top X.
Proof.
intros M Scan Sep Bs H (Names & Dom & Byte & (old & new & Old & New & Span) & Frame) Top Al Cap X.
unfold heap_ptr_at in Old,New,H,Top;rewrite H in Old;injection Old as <-;rewrite Top in New;injection New as <-.
pose proof(lookup_before_authorization s bs tx msg fence first written owns (proj1 Scan) H Bs)as Cover.
assert(Keep:forall b len a,X b len ->contained_word b len a ->memory head a=memory s a).
{ intros b k a (_ & _ & Bound) In;apply Frame;left;unfold contained_word in In;lia. }
assert(IndexCover:forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s written ix ->forall b k,instance_segments ix b k -> X b k).
{ intros ix Name (Base & Width & Stride & Live) b k Seg.
exact(table_contents_segments s written _ _ _ _ Live Base Stride b k Seg). }
exact(registered_scan_index_owned_frame s head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first written top owns X M
(cover_current_directory s bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns X written Scan H
(fun p r z D=>directory_piece_bounds s written dir p r z D)) Sep H Top Al (conj Span Cap) Cover IndexCover Names Dom Byte Keep).
Qed.
End QadM.

Module QDZ.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QxQ.
Import Qhy QBJ Qep QaaV.

Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qan Qa9 QFg Qqk Qa4 QaW QmU Qi2 QkS Qbo QbH Qagh QG Qah ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf QJ QaX Qat Qar QaaA.
Import panLang.
Local Opaque evaluate guest_table guestAst.

Definition setter_scan_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example setter_scan_names_checked:forallb(fun k=>call_global_check k(preserves_key k 8)(function_body guestFn_htab_set))setter_scan_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem authorization_row_high {F}(s t:state 64 F)hp tab ar key rv:
instance_ready s hp(auth_row tab ar) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros(_ & Width & _ & Ct) H Cap M T K V Body a High.
change(table_contents s hp tab 20 24 ar)in Ct.
destruct Ct as(Min & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Range & Count)]).
- apply(empty_setter_outside s t tab (n2w 1) 20 24 (array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (array_capacity ar) (Word(n2w 1)) rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia) ltac:(change(0<2*array_half ar);lia) Lay Body);unfold outside_table;lia.
- pose proof Ready as(((Ranges & _) & _) & _);destruct Ranges as(Lo & Mid & Hi).
exact(public_set_high_cell s t tab hp _ _ _ pos 20 24 _ next (Word(n2w 1)) key rv Ready (proj1 Range)(proj2 Range)
ltac:(lia) ltac:(change(2<=2*array_half ar);lia) H ltac:(lia) Cap M T V K Width Body a High).
Qed.

Section Insert.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64)
(owns:word 64->N->Prop).
Local Definition scan (s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Definition authorization_layout (s:state 64 F)(extra:word 64->N->Prop):=
exists hp a b (X:word 64->N->Prop),heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
instance_group s hp (fun b len=>X b len \/extra b len)[auth_row written a;auth_row second b] /\
(forall base len,X base len ->88<=w2n base /\24<=len /\w2n base+len<=w2n hp) /\
X prefix_base(w2n written-w2n prefix_base) /\
covers_runtime_lookup s bs tx msg owns X /\
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b k,instance_segments ix b k ->X b k).
Definition authorization_regions_at (s:state 64 F) key:=authorization_layout s (fun b len=>b=key /\ len=24).
Lemma authorization_layout_forget (s:state 64 F) extra:
authorization_layout s extra ->authorization_layout s (fun _ _=>False).
Proof.
intros(hp & a & b & X & H & A & Cap & Group & Rest);exists hp,a,b,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R & Sep);split;[exact R|].
intros p k c m [O|[]] S;exact(Sep p k c m (or_introl O) S).
Qed.
Lemma authorization_layout_initial (s:state 64 F) top:
sourceBase<=w2n written ->authorization_tables s written second ->heap_ptr_at s top ->
let X:=before_authorization_tables written in
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
covers_runtime_lookup s bs tx msg owns X ->named_builder_index_covered s top X ->
authorization_layout s (fun _ _=>False).
Proof.
intros Low Pair H X Dir Lookup Index.
destruct(authorization_group_with_initial_cover s written second Pair)as(hp & a & b & Ptr & A & Cap & Group & Peers).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exists top,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|]]].
split.
- split;[|exact Peers];intros row I;destruct(Group row I)as(R & Apart);split;[exact R|].
intros q k p m [O|[]] S;exact(Apart q k p m O S).
- pose proof(authorization_tables_floor s written second top Pair H)as Floor.
split;[intros q k (L & Size & End);split;[exact L|split;[exact Size|lia]]|].
assert(P:X prefix_base(w2n written-w2n prefix_base))by(unfold X,before_authorization_tables;change(w2n prefix_base)with 88;unfold sourceBase in Low;lia).
exact(conj P(conj Lookup(conj Dir Index))).
Qed.

Lemma authorization_layout_heap_frame (s z:state 64 F) hp top extra:
authorization_layout s extra ->index_message_separation s msg ->mapped s ->
heap_ptr_at s hp ->heap_ptr_at z top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
authorization_catalog_names s z ->memaddrs z=memaddrs s ->be z=be s ->
(forall c,w2n c+8<=w2n hp ->memory z c=memory s c) ->authorization_layout z extra.
Proof.
intros(h & a & b & X & H & A & Cap & Gr & Bound & Prefix & Cover & Dir & Index) Sep M Ptr Top Al Span Names Dom Byte Mem.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Keep:forall p k c,X p k ->contained_word p k c ->memory z c=memory s c)by(intros p k c O C;apply Mem;destruct(Bound p k O)as(_ & _ & End);unfold contained_word in C;lia).
destruct(registered_scan_index_owned_frame s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dir Sep Ptr Top Al Span Cover Index Names Dom Byte Keep)as(Dz & _ & Cz & Iz).
exists top,a,b,X;split;[exact Top|split;[exact Al|split;[exact(proj2 Span)|]]].
split.
- refine(group_older_frame s z hp top _ _ Gr (proj1 Span) Dom Byte _);intros c Fit _;exact(Mem c Fit).
- split;[intros p k O;destruct(Bound p k O)as(L & Size & End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj Cz(conj Dz Iz))).
Qed.



Definition authorization_query_apart (s:state 64 F) key:=
forall hp row,heap_ptr_at s hp ->instance_ready s hp row ->
(table_address row=written \/table_address row=second) ->forall b len,instance_segments row b len ->segment_apart key 24 b len.
Lemma authorization_layout_with_query (s:state 64 F) key:
authorization_layout s (fun _ _=>False) ->authorization_query_apart s key ->authorization_regions_at s key.
Proof.
intros(hp & a & b & X & H & A & Cap & Group & Rest) Query.
exists hp,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R & Sep);split;[exact R|].
intros p k c m [O|(-> & ->)] S;[exact(Sep p k c m (or_introl O) S)|].
apply(Query hp row H R);[destruct I as[<-|[<-|[]]];cbn;auto|exact S].
Qed.


End Insert.
End QDZ.

Module Q8g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQZ Qbt QeX Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QG8 Qjx Qbp Qcc QN QT QaY QbC Qa4 QdO Qbg Qao.
Local Opaque evaluate guest_table guestAst.


Import Qn2 QFg.

Import SourceSemantics Parameters.
Import QtS QXF QaeL Qaea QdI Qkw Qep Qhv Qxj Qbw QZ Qad Qae Qbg.

Import Qvk Qa9 QDZ QUQ.
Section loop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:state 64 F):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s (fun _ _=>False).
Local Definition scan (u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg.
Definition authorization_invariant u:=layout u /\scan u /\authorization_tables u written second /\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma authorization_same_data s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B (Layout & Gr & Pair & Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0 & a0 & b0 & Ptr & Al & Max & _).
assert(Top:heap_ptr_at t h0)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp & a & b & H & A & Cap & _);assert(T:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
exact(authorization_tables_frame s t written second hp hp Pair H T A ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.



End loop.
End Q8g.

Module Q0l.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem warm_address_pair_linked {F}(s t:state 64 F) child warm hp key written second a b ret:
let pair:=[auth_row written a;auth_row second b] in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 168=Word(table_address warm) ->has_word s(strlit "addr")key ->
truncate_row s hp warm ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->
apart_from(fun c k=>c=key /\k=24)warm ->
instance_group s hp(below_owns prefix_base written)pair ->
(forall row,List.In row pair ->apart_from(instance_segments row)warm) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop moved,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address moved=table_address warm /\table_bytes moved=table_bytes warm /\table_stride moved=table_stride warm /\
truncate_row t stop moved /\instance_group t stop(below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)moved) /\
(forall X,apart_from X warm ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X moved) /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)warm ->
contained_word base bytes cell ->memory t cell=memory s cell) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros pair M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run.
destruct(warm_authorization_pair s t child warm hp key written second a b(Some(panSem.Return ret))M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run Logic.I)
as(stop1 & m1 & H1 & A1 & S1 & Ad1 & T1 & G1 & P1).
destruct(warm_address_linked s t child warm hp key ret M Ev Slot Key T H Al Lim W Ak Kh Ap Run)
as(stop2 & m2 & H2 & A2 & S2 & Ad2 & By2 & St2 & T2 & Tr2 & Keep2 & D2 & B2).
assert(E:stop1=stop2)by(unfold heap_ptr_at in H1,H2;rewrite H1 in H2;injection H2 as ->;reflexivity);subst stop2.
assert(Em:m1=m2)by exact(reusable_address_unique t stop1 stop1 m1 m2(proj1 T1)(proj1 T2)(eq_trans Ad1(eq_sym Ad2))).
subst m2.
exists stop1,m1;split;[exact H1|split;[exact A1|split;[exact S1|split;[exact Ad1|split;[exact By2|split;[exact St2|split;[exact T1|split;[exact G1|split;[exact P1|split;[exact Tr2|split;[exact Keep2|split;[exact D2|exact B2]]]]]]]]]]]].
Qed.
End Q0l.

Module QMz.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT.
Import Qxb Qa2 QbI.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Open Scope N_scope.

Lemma off_w48(m:word 64)o:w2n m+o<dimword 64 ->w2n(m+n2w o)%w=w2n m+o.
Proof. intro B;exact(frame_slot_offset m o B). Qed.
 
Lemma msg_rows_frame {F}(s t:state 64 F)msg items:
List.Forall2(represents_block_row s msg)message_access_rows items ->memaddrs t=memaddrs s ->
memory t(msg+n2w 152)%w=memory s(msg+n2w 152)%w ->memory t(msg+n2w 160)%w=memory s(msg+n2w 160)%w ->
List.Forall2(represents_block_row t msg)message_access_rows items.
Proof.
intros W D G1 G2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
constructor;[|constructor;[|constructor]].
- split;[split;[rewrite D;exact Da|change(gas_cell t msg 152=Word(table_address a));unfold gas_cell in *;rewrite G1;exact Sa]|exact(conj Wa Ta)].
- split;[split;[rewrite D;exact Db|change(gas_cell t msg 160=Word(table_address b));unfold gas_cell in *;rewrite G2;exact Sb]|exact(conj Wb Tb)].
Qed.

 
Lemma runtime_message_frame_x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite off_w48 by(pose proof(w2n_lt hp);lia);reflexivity).
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(msg_rows_frame s t msg warm Warm Dom);unfold gas_cell;apply Keep;
(rewrite off_w48 by(pose proof(w2n_lt hp);lia);lia)||(intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite !off_w48 in Ex by(pose proof(w2n_lt hp);lia);lia).
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;[lia|].
pose proof(proj2(proj1 Gr r I)(fence)(w2n first-w2n fence)b len(or_intror(conj eq_refl eq_refl))Seg)as Ap.
intros Ex;subst a;unfold segment_apart in Ap;lia.
Qed.

Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
 
Lemma warm_links_frame_x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
warm_link_at t msg 152 /\warm_link_at t msg 160.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & W & G & Unique & Bounds)Ptr L1 L2 Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,gas_cell s msg off=Word(table_address r) ->(off=152 \/off=160) ->
warm_link_at s msg off ->warm_link_at t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready & Ap).
pose proof(conj Ready(warm_link_instance s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold gas_cell in *;rewrite Keep;[exact Sr|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite frame_slot_offset in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);rewrite M48 in Ex;destruct Off as[-> | ->];lia.
- apply(truncate_row_segments s t hp r T Dom Byte).
intros b0 len cell Seg(C1 & C2);pose proof(row_segments_below s hp r b0 len T Seg)as Hb.
pose proof(Ap fence(w2n first-w2n fence)b0 len(or_intror(conj eq_refl eq_refl))Seg)as Sep.
apply Keep;[lia|intros Ex;subst cell;unfold segment_apart in Sep;lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.

 
Definition prep_links {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:=
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\child_message_links s ev msg /\
warm_link_at s msg 152 /\warm_link_at s msg 160.

Lemma prep_links_move {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:
frame_record ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first ev ->prep_links t bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Fr Gl Dom Byte Keep(G & (C1 & C2) & L1 & L2).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & _ & _ & _ & Msg & Top & _).
pose proof(proj1 Fr)as Low;change(w2n heap_limit<=w2n ev)in Low.
pose proof(proj1(proj2 Fr))as Upr;change(w2n ev+280<=2965299200)in Upr.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Kh:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)
by(intros a A N;apply Keep;[exact N|change(w2n heap_limit)with 2952790016 in Lim,Low;lia]).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
split;[apply(runtime_message_frame_x s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Lim));
[rewrite Gl;reflexivity|rewrite Gl;reflexivity|exact Dom|exact Byte|exact Kh]|].
assert(Cell:forall off,(off=168 \/off=176) ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off Off;apply Keep.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,frame_slot_offset in Ex by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);
change(w2n heap_limit)with 2952790016 in Lim,Low;lia.
- rewrite frame_slot_offset by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);destruct Off as[-> | ->];lia. }
assert(MsgCell:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply Kh.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,frame_slot_offset in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
split;[unfold child_message_links,load_table in *;split;[rewrite(Cell 168),(MsgCell 152) by auto;exact C1|rewrite(Cell 176),(MsgCell 160)by auto;exact C2]|].
exact(warm_links_frame_x s t bs pl rows n bo arr tx log builder msg fence first hp G H L1 L2 Dom Byte Kh).
Qed.
End QMz.

Module QagG.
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
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qaw Qbj QbH QbP Qci Qdj QlU QtY QY QT Qah QU QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap QZ Qcj Qda Qcl QcK Qce QaP Qgx QcR QbU QaD QaL QQ Qat QR1 Qa2 Qdx Qab QaB QcQ Qrs Qml QaZ QbQ QJ Qbw Qe4 Qa5 Qaa QN QcD Qej Qch Qad Qao QhZ Qn0 Qagg QAp QhX Q6g Qae.
Import Qhv QabT Qb0 Qd1 Qau QaH Qar Qac Qef QaX Qg5 Qcf Qlw Qam QcO Qjd Qbi Qafo Qpb.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Definition linked_companion {F}(s:state 64 F)(lo tab:word 64)size lanes:=
exists hp r,heap_ptr_at s hp /\table_address r=tab /\table_bytes r=size /\table_lanes r=lanes /\
truncate_row s hp r /\apart_from(below_owns lo tab)r.

Section InsertLinked.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis State:table_state u lo tab size stride.
Hypothesis Comp:linked_companion u lo tab size lanes.

Theorem table_insert_linked:linked_companion t lo tab size lanes.
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Comp as(hp & r & H & At & Bt & Lt & Tr & Ap).
destruct State as(hp' & a & H' & Al & Lim & Contents & _).
assert(Eh:hp'=hp)by(unfold heap_ptr_at in H,H';rewrite H in H';injection H' as ->;reflexivity);subst hp'.
assert(Owns:forall b len,below_owns lo tab b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len(-> & ->).
pose proof(table_contents_segments u hp tab size stride a Contents Base Str8)as Segs.
pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia. }
assert(Te:truncate_row e hp r)by(apply(truncate_row_frame u e hp r);[reflexivity|exact Tr]).
assert(He:heap_ptr_at e hp)by exact H.
assert(G:reusable_instance_group e hp(below_owns lo tab)[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,query_words kv(table_bytes r)cell ->exists b n,other_segments(below_owns lo tab)[]b n /\contained_word b n cell).
{ intros cell Q;rewrite Bt in Q;exists lo,(w2n tab-w2n lo);split;[left;split;reflexivity|exact(Cover cell Q)]. }
assert(Ft:w2n kv+table_bytes r<=dimword 64)by(rewrite Bt;exact Fit).
assert(Tt:has_word e(strlit "t")(table_address r))by(rewrite At;exact Ht).
destruct(insert_linked_row_with_reusable_peers e z hp(below_owns lo tab)r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Ft He Al Lim Me Tt Hk Hv Body)
as(stop & new & Hz & Alz & Span & _ & Tz & Gz & _).
exists stop,(replace_arrays r new);split;[exact Hz|split;[exact At|split;[exact Bt|split;[exact Lt|split]]]].
- apply(truncate_row_frame z _ stop _);[reflexivity|exact Tz].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
Qed.
End InsertLinked.

Lemma companion_frame {F}(s t:state 64 F)lo tab size lanes:
state_frame t=state_frame s ->linked_companion s lo tab size lanes ->linked_companion t lo tab size lanes.
Proof.
intros E(hp & r & H & A & B & L & T & Ap);exists hp,r.
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[unfold heap_ptr_at;rewrite G;exact H|split;[exact A|split;[exact B|split;[exact L|split;[exact(truncate_row_frame s t hp r E T)|exact Ap]]]]].
Qed.

 
Section PrecompilesL.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->query_words(base+n2w(j*20))%w 20 a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.





End PrecompilesL.

Section WarmLoopL.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
 
Definition warm_frameL(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0 /\
FLOOKUP(globals s)precompile_global=FLOOKUP(globals s0)precompile_global.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frameL s ->has_word s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frameL s ->has_word s i(n2w j) ->j<bound ->
exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64 /\
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.

Lemma warm_body_stepL(s t:state 64 F)j:
mapped s ->has_word s x tab ->j<bound ->warm_frameL s ->table_state s lo tab size stride ->linked_companion s lo tab size lanes ->has_word s i(n2w j) ->
evaluate(warm_body x i key,s)=(None,t) ->
has_word t i(n2w(j+1)) /\warm_frameL t /\table_state t lo tab size stride /\linked_companion t lo tab size lanes /\warm_effect lo tab s t.
Proof.
intros M Ax J Fr Ts Lc I Run;rewrite evaluate_eqn in Run;cbn [warm_body evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)) as[[r|] u] eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv & Ek & Fit & Cov).
destruct(table_insert_step s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)
as(Tu & Keep & Grow & Loc & Dom & Byte & Code & Keys).
pose proof(table_insert_linked s u x key lo tab kv size stride lanes M Insert Ax Ek Base Str8 Lo88 Gap Fit Cov Ts Lc)as Lu.
assert(Iu:has_word u i(n2w j))by(unfold has_word;rewrite Loc;exact I).
pose proof(run_keeps_key _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(increment_eval u i _ (n2w 1) Iu) in Run;destruct(is_valid_value _ _ _ _) in Run;[injection Run as <-|discriminate Run].
rewrite word_add_n2w;split;[apply bind_same|split;[split;[|split;[|split]]|split;[exact Tu|split;[(apply(companion_frame u);[reflexivity|exact Lu])|]]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.

Theorem warm_loop_stateL(s t:state 64 F)j:
mapped s ->has_word s x tab ->j<=bound ->warm_frameL s ->table_state s lo tab size stride ->linked_companion s lo tab size lanes ->has_word s i(n2w j) ->
evaluate(While g(warm_body x i key),s)=(None,t) ->
has_word t x tab /\warm_frameL t /\table_state t lo tab size stride /\linked_companion t lo tab size lanes /\warm_effect lo tab s t.
Proof.
remember(bound-j) as left;revert j s Heqleft;induction left as[left IH] using(well_founded_induction N.lt_wf_0).
intros j s -> M Ax Range Fr Ts Lc I Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g) as[[[w]| | ]|] eqn:Gd in Run;try discriminate.
destruct(negb _) eqn:On in Run.
2:{ injection Run as <-;split;[exact Ax|split;[exact Fr|split;[exact Ts|split;[exact Lc|]]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp & _ & H & _);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0) eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s)) as[[r|] u] eqn:Step in Run.
{ pose proof(byte_flow_sound _ Bytes(dec_clock s) u _ Step) as Ex;destruct r;try discriminate;contradiction. }
destruct(warm_body_stepL(dec_clock s)u j M Ax J Fr Ts(companion_frame s(dec_clock s)_ _ _ _ eq_refl Lc)I Step)as(Iu & Fu & Tu & Lu & Eff).
assert(Au:has_word u x tab)by(unfold has_word;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(mapped_preserved _ _ _ _ Step M)Au ltac:(lia)Fu Tu Lu Iu Run)as(At & Ft & Tt & Lt & Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|split;[exact Lt|exact(warm_effect_trans lo tab s u t Eff Eff2)]]]].
Qed.
End WarmLoopL.

 
Lemma companion_of_empty {F}(s:state 64 F)lo tab size lanes:
sourceBase<=w2n tab ->table_key_width size ->8<=8*lanes ->
table_state s lo tab size(8*lanes) ->root_known_empty s tab ->linked_companion s lo tab size lanes.
Proof.
intros Base Wid Str8(hp & a & H & Al & Lim & Contents & Out)Root.
exists hp,(Build_table_instance tab size lanes a);split;[exact H|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
- split;[split;[exact Base|split;[exact Wid|split;[exact Str8|exact(fresh_contents_reusable s hp tab size(8*lanes)a Contents)]]]|left;exact Root].
- intros b n c k(-> & ->)Seg.
unfold instance_segments,array_segments,table_segment in Seg;cbn[table_address table_stride table_arrays_at table_lanes]in Seg.
destruct Out as(O1 & O2 & O3 & O4).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.

 
Local Abbreviation lo:=(n2w 88:word 64).
Theorem level2_walkL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->created_table s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->
mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 ->
(exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) ->
(exists base,FLOOKUP(globals s1)precompile_global=Some(ValWord base) /\w2n lo<=w2n base /\w2n base+360<=w2n tab) ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) ->
(forall s3,table_state s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) ->
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->
reached root st0 ak_node s3 ->caller_path process_message_binding invoke_message site ak_node s3 ->result) ->
reached root st0 aa_cont s1 ->caller_path process_message_binding invoke_message site aa_cont s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv & Ls & Kl & Kh)(base & Bp & Bl & Bh)(nalv & Ln & Nb & KA)L3 Q R.
pose proof(frontier_gap m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n sponge_frontier)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)
by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n sponge_frontier)with 2701132496 in *;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Q R eq_refl)as(x0 & E0 & R0 & Q0);apply skip_run in E0;subst x0.
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1 & E1 & R1 & Q1).
destruct(table_insert_step s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(query_in_segment lo tab kv 20 aligned_88 At Kl Kh)
(created_state s1 lo tab stop 20 24 Created Gap))as(T1 & Keep1 & Grow1 & Loc1 & Dom1 & Byte1 & Code1 & Keys1).
assert(Cm0:linked_companion s1 lo tab 20 3).
{ apply(companion_of_empty s1 lo tab 20 3 Base ltac:(left;left;reflexivity)ltac:(lia)(created_state s1 lo tab stop 20 24 Created Gap)).
destruct Created as(_ & _ & _ & ks & ns & od & hf & _ & _ & Rt & _);exact Rt. }
pose proof(table_insert_linked s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(lia)Lo88 Gap ltac:(lia)(query_in_segment lo tab kv 20 aligned_88 At Kl Kh)(created_state s1 lo tab stop 20 24 Created Gap)Cm0)as Cm1.
pose proof(mapped_preserved _ _ _ _ E1 M1)as Mx1.
assert(Eff1:warm_effect lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(frozen_warm_gen m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1
ltac:(destruct T1 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(run_keeps_key _ _ protected_precompiles(sender_insert,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2 & E2 & R2 & Q2);apply skip_run in E2;subst x2.
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3 & E3 & R3 & Q3).
destruct(assignment_state _ _ _ _ E3)as(v3 & Ev3 & ->);cbn[eval]in Ev3;injection Ev3 as <-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in *.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite set_var_key by discriminate;rewrite Loc1;exact La).
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4 & E4 & R4 & Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)precompile_global=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:has_word x3(strlit "i")(n2w 0))by(apply bind_same).
assert(Cm3:linked_companion x3 lo tab 20 3)by(apply(companion_frame x1);[reflexivity|exact Cm1]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")precompile_key warm_guard lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)
eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x3)(t:=x4)(j:=0) as(L4a & Fr4 & T4 & Cm4 & Eff4).
- intros s j w _ I J Gd Nz;cbn[warm_guard eval]in Gd;unfold warm_index in Gd;unfold has_word in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;
rewrite small_lt_warm in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as <-;contradiction].
- intros s j(_ & _ & _ & Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite frame_slot_offset by lia;reflexivity).
split;[cbn[precompile_key eval extra.OPT_MMAP];unfold warm_index;rewrite Ps,Ptr3;unfold has_word in I;rewrite I;
change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply query_in_segment;[exact aligned_88|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact Cm3.
- exact I3.
- exact E4.
- pose proof(mapped_preserved _ _ _ _ E4 Mx3)as Mx4.
pose proof(frozen_warm_gen m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4
ltac:(destruct T4 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4 & Grow4 & Dom4 & Byte4 & Code4 & Keys4).
destruct Fr4 as(Loc4 & Mem4 & Adr4 & _).
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5 & E5 & R5 & Q5).
destruct(assignment_state _ _ _ _ E5)as(v5 & Ev5 & ->);cbn[eval]in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in *.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
 
assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite set_var_key by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;
rewrite set_var_key by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,contained_word lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6 & E6 & R6 & Q6).
unfold address_loop in E6.
assert(Cm5:linked_companion x5 lo tab 20 3)by(apply(companion_frame x4);[reflexivity|exact Cm4]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")address_key address_guard lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)
eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x5)(t:=x6)(j:=0) as(L6a & Fr6 & T6 & Cm6 & Eff6).
+ intros s j w(Fl & _ & _ & _)I J Gd Nz.
assert(Ns:has_word s(strlit "nal")nalv)by(unfold has_word;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s address_guard=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply eval_cmp_less;[cbn[eval];exact I|exact(increment_eval s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,small_lt_warm in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+ intros s j(Fl & Fm & Fa & _)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))
ltac:(rewrite Fa;exact Ad5)I J)as(kv' & Ek & K1 & K2).
exists kv';split;[exact Ek|split;[lia|apply query_in_segment;[exact aligned_88|exact At|lia|lia]]].
+ exact Mx5.
+ exact L5a.
+ lia.
+ split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+ exact T4.
+ exact Cm5.
+ apply bind_same.
+ exact E6.
+ pose proof(mapped_preserved _ _ _ _ E6 Mx5)as Mx6.
pose proof(frozen_warm_gen m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6
ltac:(destruct T6 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6 & Grow6 & Dom6 & Byte6 & Code6 & Keys6).
destruct Fr6 as(Loc6 & Mem6 & Adr6 & _).
destruct(path_seq_r _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7 & E7 & R7 & Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Cm6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
* intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
* intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.

 
Lemma truncate_row_mono {F}(s:state 64 F)hp hq r:truncate_row s hp r ->w2n hp<=w2n hq ->truncate_row s hq r.
Proof.
intros((Base & Width & Wide & Rep) & Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma companion_grow {F}(s t:state 64 F)lo tab size lanes(hs B ht:word 64):
linked_companion s lo tab size lanes ->heap_ptr_at s hs ->w2n hs<=w2n B ->heap_ptr_at t ht ->w2n hs<=w2n ht ->
memaddrs t=memaddrs s ->be t=be s ->(forall c:word 64,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->
linked_companion t lo tab size lanes.
Proof.
intros(hp & r & H & A & Bt & L & T & Ap)Hs HB Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold heap_ptr_at in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(truncate_row_segments s t hs r T Dom Byte).
intros b len cell Seg(C1 & C2).
destruct T as((Base & _ & Wide & Rep) & _).
destruct(reusable_table_contents_segments s hs _ _ _ _ Rep Base Wide b len Seg)as(B88 & _ & Hi).
apply Keep;lia.
Qed.

 
Theorem level3_table_keysL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->w2n h0<=w2n tab ->
table_state s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk<=w2n tab) ->
(forall s5 tab_ak,linked_companion s5 lo tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->table_state s5(n2w 88)tab_ak 52 56 ->table_state_in s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true ->
(exists hp,heap_ptr_at s5 hp /\aligned 3 hp=true /\w2n tab_ak+88<=w2n hp<=w2n heap_limit) ->
mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->
FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
(forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) ->
(forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->
reached root st0 empty_node s5 ->caller_path process_message_binding invoke_message site empty_node s5 ->result) ->
reached root st0 ak_node s3 ->caller_path process_message_binding invoke_message site ak_node s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 CmA3 M3 B3 P3(akv & nk & Lak & Lnk & Nb & A88 & Aend)L4 Q R.
pose proof(frontier_gap m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk & a3 & Hk & Alk & Limk & Ct3 & _).
pose proof(table_contents_segments s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_ & _ & Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(state_in_of s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>
destruct(returned_record_constructor ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> & stop & Created) end.
assert(Af:allocator_site(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(allocator_effect s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
pose proof(mapped_preserved _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs & Als & (Rg1 & Rg2) & _).
assert(Timid:table_state_in mid lo tab 20 24 hk).
{ apply(state_in_frame s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold heap_ptr_at in Hs',Hk;rewrite Hk in Hs';injection Hs' as <-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 ak_cont(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))
by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in *.
rewrite ak_cont_shape in Path,Qc.
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5 & E5 & R5 & Q5).
destruct(assignment_state _ _ _ _ E5)as(v5 & Ev5 & ->);cbn[eval]in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in *.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite set_var_key by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite set_var_key by(intros E;exact(Ni(eq_sym E)));unfold s4;
rewrite set_var_key by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:table_state_in x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:created_table x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
 
destruct(path_seq_r _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6 & E6 & R6 & Q6).
unfold key_loop in E6.
destruct(warm_loop_stateL(strlit "ak")(strlit "i")key_entry key_guard(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek
ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes
ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x5)(t:=x6)(j:=0)as(Lk6 & Fr6 & T6 & CmK6 & Eff6).
- intros s j w(Fl & _ & _ & _)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(eval_cmp_less s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s key_guard=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite small_lt_warm in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl & _ & _ & _)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold has_word in I;rewrite I;
change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply query_in_segment;[exact aligned_88|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply(companion_of_empty x5(n2w 88)hk 52 7 Basek ltac:(left;right;left;reflexivity)ltac:(lia)(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia))).
destruct Ck5 as(_ & _ & _ & ks & ns & od & hf & _ & _ & Rt & _);exact Rt.
- apply bind_same.
- exact E6.
- pose proof(mapped_preserved _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6 & a6 & H6 & Al6 & Lim6 & Ct6 & _).
pose proof(table_contents_segments x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_ & _ & Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)
by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n sponge_frontier)with 2701132496 in *;lia).
pose proof(frozen_warm_gen m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6
ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6 & (g5 & g6 & G5 & G6 & Gle) & Dom6 & Byte6 & Code6 & Keys6).
destruct Fr6 as(Loc6 & Mem6 & Adr6 & _).
assert(Ti6:table_state_in x6 lo tab 20 24 hk).
{ apply(state_in_frame x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold heap_ptr_at in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as <-;rewrite G6 in H6;injection H6 as <-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold contained_word;rewrite W88;lia. }
destruct(path_seq_r _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7 & E7 & R7 & Q7);apply skip_run in E7;subst x7.
assert(MemA:forall c,88<=w2n c ->w2n c+8<=w2n hk ->memory x6 c=memory s3 c).
{ intros c C1 C2;rewrite(Mem6 c ltac:(unfold contained_word;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2). }
assert(CmA6:linked_companion x6 lo tab 20 3).
{ apply(companion_grow s3 x6 lo tab 20 3 hk hk h6 CmA3 Hk(N.le_refl _)H6 ltac:(lia));
[rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|rewrite Byte6;unfold x5,s4;cbn[set_var set_locals be];exact Byte|exact MemA]. }
apply(L4 x6 hk CmA6 CmK6 T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6);
[| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+ intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+ intros c C1 C2;rewrite(Mem6 c ltac:(unfold contained_word;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.

 
Lemma companion_keep_above {F}(s t:state 64 F)tab size lanes(hs ht:word 64):
linked_companion s(n2w 88)tab size lanes ->heap_ptr_at s hs ->heap_ptr_at t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n hs ->memory t c=memory s c) ->linked_companion t(n2w 88)tab size lanes.
Proof.
intros(hp & r & H & A & Bt & L & T & Ap)Hs Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold heap_ptr_at in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(truncate_row_segments s t hs r T Dom Byte).
intros b len cell Seg(C1 & C2).
pose proof T as((Base & _ & Wide & Rep) & _).
destruct(reusable_table_contents_segments s hs _ _ _ _ Rep Base Wide b len Seg)as(B88 & L24 & Hi).
pose proof(Ap(n2w 88)(w2n tab-w2n(n2w 88:word 64))b len(conj eq_refl eq_refl)Seg)as Sa.
unfold segment_apart in Sa;change(w2n(n2w 88:word 64))with 88 in Sa.
pose proof Base as Bs;rewrite A in Bs;change(2701131776<=w2n tab)in Bs.
apply Keep;lia.
Qed.

 
Lemma insert_call_linked {F}(u t:state 64 F)x key tab kv hp r(owns:word 64->N->Prop):
mapped u ->evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t) ->
FLOOKUP(locals u)x=Some(ValWord tab) ->eval u key=Some(ValWord kv) ->
heap_ptr_at u hp ->aligned 3 hp=true ->w2n hp<=w2n heap_limit ->truncate_row u hp r ->table_address r=tab ->apart_from owns r ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words kv(table_bytes r)cell ->exists b n,owns b n /\contained_word b n cell) ->w2n kv+table_bytes r<=dimword 64 ->
exists stop new,heap_ptr_at t stop /\w2n hp<=w2n stop /\truncate_row t stop(replace_arrays r new) /\apart_from owns(replace_arrays r new) /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory u a.
Proof.
intros Mu Run Lx Ek H Al Lim Tr At Ap Owns Cover Fit.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")(table_address r))by(rewrite At;unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Te:truncate_row e hp r)by(apply(truncate_row_frame u e hp r);[reflexivity|exact Tr]).
assert(He:heap_ptr_at e hp)by exact H.
assert(G:reusable_instance_group e hp owns[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,query_words kv(table_bytes r)cell ->exists b n,other_segments owns[]b n /\contained_word b n cell).
{ intros cell Q;destruct(Cover cell Q)as(b & n & O & C);exists b,n;split;[left;exact O|exact C]. }
destruct(insert_linked_row_with_reusable_peers e z hp owns r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Fit He Al Lim Me Ht Hk Hv Body)
as(stop & new & Hz & Alz & Span & _ & Tz & Gz & Keep).
exists stop,new;split;[exact Hz|split;[exact(proj1 Span)|split;[apply(truncate_row_frame z _ stop _);[reflexivity|exact Tz]|split]]].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
- intros b n a O C;exact(Keep b n a(or_introl O)C).
Qed.

 
Theorem level4_reached_tablesL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:
heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->
table_state_in s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->linked_companion s5(n2w 88)tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->
(exists hp,heap_ptr_at s5 hp /\aligned 3 hp=true /\w2n tab_ak+88<=w2n hp<=w2n heap_limit) ->
mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->
FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->
eval u(tx_load 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)) ->
(forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->creation_call_at m h0 bo arr pl rows n bs cells u (clock site)) ->
(exists st pad,keccak_scratch_layout s5 st pad sponge_frontier) ->
caller_path process_message_binding invoke_message site empty_node s5 ->(table_state s5(n2w 88)tab_ak 52 56 ->
(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\(warmed_message_tables site mv h0 tab /\(eval s5(tx_load 152)=Some(ValWord(n2w 0)) ->created_warm_key_range site mv h0)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell site mv field=gas_cell s5 mv field) /\(forall recipient,eval s5(tx_load 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->gas_cell site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells m h0 site /\
forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->creation_lookup_word u (clock site) x) ->memory site x=memory s5 x.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk CmA5 CmK5(hp5 & Hp5 & Al5 & Lo5 & Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r & Er & Rr)GA(st & pad & Lay5)R.
pose proof(frontier_gap m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n sponge_frontier<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(alloc_call_frame s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p & nb & Hp & Av & -> & Mm6 & Dm6 & Bm6 & Cm6 & Gm6 & Hn6 & Room6 & Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as <-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in *.
set(H6:=heap_next hp5(n2w 8))in *.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:heap_ptr_at s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in *;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)
by(intros y Ny;unfold s6;rewrite set_var_key by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_ & _ & (q & Q & Ql & _) & _);unfold heap_ptr_at in Q;rewrite Hp5 in Q;injection Q as <-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(catalog_not_heap k In)). }
assert(Ti6:table_state_in s6(n2w 88)tab 20 24 tab_ak).
{ apply(state_in_frame_above s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold heap_ptr_at in Hs';rewrite Hp5 in Hs';injection Hs' as <-;exists H6;split;[exact Hs6|split;[exact(aligned_heap_next _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))
by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(tx_load 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:keccak_scratch_layout s6 st pad sponge_frontier).
{ destruct Lay5 as(Ks & Kp & Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
 
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7 & E7 & R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))
by exact(eval_cmp_eq s6(tx_load 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Post:(r=n2w 0 ->gas_cell s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell s7 mv field=gas_cell s6 mv field) /\(forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->creation_lookup_word u (clock site) x) ->memory s7 x=memory s6 x) /\frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\
FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\
FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
exists H7 kv,heap_ptr_at s7 H7 /\aligned 3 H7=true /\w2n H6<=w2n H7<=w2n heap_limit /\
memory s7(mv+n2w 32)%w=panSem.Word kv /\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\
(r=n2w 0 ->aligned 3 kv=true /\w2n H6<=w2n kv /\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv /\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv /\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(creation_branch,s6)=(None,s7))in E7.
assert(A6:reached empty_node s5 empty_cont s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached empty_node s5 if_piece s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached empty_node s5 creation_branch s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(creation_branch_words m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad (clock site) H0 Im Sp (GA s6 Qc Mem6 (Lc6 (strlit "sender") ltac:(discriminate))) T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh
Hs6 ltac:(exact(aligned_heap_next _ _))Lim6 Lay6 E7)as(Code7 & Field7 & W7 & P7 & M7 & B7 & Lc7 & D7 & K7 & (H7 & ctv & Hh7 & Ah7 & Act & Lc & Rc & Li7 & Mw) & Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[intros x A Z GAword;exact(W7 x A Z (GAword s6 Qc Mem6 (Lc6 (strlit "sender") ltac:(discriminate))))|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(call_branch,s6)=(None,s7))in E7.
destruct(call_branch_run m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)
as(Field7 & W7 & P7 & M7 & B7 & L7 & G7 & D7 & K7 & Mw & Dw).
split;[contradiction|].
split;[exact Field7|].
split;[intros x A Z _;apply W7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold heap_ptr_at;rewrite G7;exact Hs6|split;[exact(aligned_heap_next _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7 & Field7 & W7 & P7 & M7 & B7 & La7 & Lk7 & Lm7 & D7 & K7 & H7 & kv & Hh7 & Ah7 & (Lo7 & Hi7) & Mw7 & Dw & IfCreate & IfCall & Cov).
assert(Ti7:table_state_in s7(n2w 88)tab 20 24 tab_ak).
{ apply(state_in_frame_above s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold heap_ptr_at in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as <-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
 
destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7 & E8 & R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8 & E9 & R9).
destruct(m_store_frame s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as <-;eauto))
as(w136 & _ & K8 & _ & _ & L8 & G8 & D8 & B8 & C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c /\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)
by(intros c Oc E;subst c;rewrite off_word in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:table_state_in s8(n2w 88)tab 20 24 tab_ak).
{ apply(state_in_frame_above s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold heap_ptr_at in *;rewrite G8;exact Hs'|unfold heap_ptr_at in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as <-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite off_word by lia;lia]).
assert(Hh8:heap_ptr_at s8 H7)by(unfold heap_ptr_at;rewrite G8;exact Hh7).
assert(CmA8:linked_companion s8(n2w 88)tab 20 3).
{ apply(companion_keep_above s5 s8 tab 20 3 hp5 H7 CmA5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
assert(CmK8:linked_companion s8(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s5 s8 tab_ak 52 7 hp5 H7 CmK5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
 
destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9 & E10 & R10).
pose proof Ti8 as(hq & a & Hq & Alq & Limq & Ctq & Outq & Endq).
unfold heap_ptr_at in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as <-.
pose proof(table_contents_segments s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88 /\len=w2n tab-88) \/(b=tab_ak /\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(load_value s8 _(mv+n2w 32)%w kv);[exact(increment_eval s8(strlit "m")mv(n2w 32)ltac:(unfold has_word;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,heap_ptr_at s8 hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s8 hp tab 20 24 a /\
forall b len,owns b len ->table_outside_segment b len tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)24 /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold table_outside_segment,segment_apart.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;
pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,query_words kv 20 c ->exists b len,owns b len /\contained_word b len c).
{ intros c Q;destruct Cov as[(C1 & C2)|(C1 & C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(query_in_segment(n2w 88)tab kv 20 aligned_88 At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(query_in_segment tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in *;change(w2n heap_limit)with 2952790016 in Hi7;
destruct Cov as[(_ & C2)|(_ & C2)];lia. }
destruct(table_insert_owns_contents s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)
as((stop & anew & Stop & Contents & Apart) & Kept9 & (hu9 & ht9 & Hu9 & Ht9 & At9 & Lo9 & Hi9) & L9 & D9 & B9 & C9 & Keys9).
unfold heap_ptr_at in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as <-.
destruct CmA8 as(ha & ra & Ha & Ara & Bra & Lra & Tra & Apa).
assert(Eh:ha=H7)by(unfold heap_ptr_at in Ha;rewrite Hh8 in Ha;injection Ha as ->;reflexivity);subst ha.
pose proof Tra as((_ & _ & _ & RepA) & _);rewrite Ara in RepA.
pose proof(contents_identify_arrays s8 H7 H7 tab _ _ _ _ _ _ RepA(fresh_contents_reusable s8 H7 tab 20 24 a Ctq))as Ea.
assert(ApO:apart_from owns ra).
{ intros b len c k[(-> & ->)|(-> & ->)]Seg.
- pose proof(Apa(n2w 88)(w2n tab-w2n(n2w 88:word 64))c k(conj eq_refl eq_refl)Seg)as Sa.
unfold segment_apart in *;rewrite W88 in *;lia.
- unfold instance_segments in Seg;rewrite Ara,Ea in Seg;unfold table_stride in Seg;rewrite Lra in Seg.
pose proof(Endq c k Seg);unfold segment_apart;lia. }
destruct(insert_call_linked s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv H7 ra owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Hh8 Ah7 Hi7 Tra Ara ApO
ltac:(intros b0 n0[(-> & ->)|(-> & ->)];rewrite ?W88;lia)
ltac:(rewrite Bra;intros cell Q;destruct(Cover cell Q)as(b0 & n0 & O & C);exists b0,n0;exact(conj O C))
ltac:(rewrite Bra;exact Fitk))as(stopA & newA & HA & LeA & TA & ApA & KeepA).
assert(CmA9:linked_companion s9(n2w 88)tab 20 3).
{ exists stopA,(replace_arrays ra newA);split;[exact HA|split;[exact Ara|split;[exact Bra|split;[exact Lra|split;[exact TA|]]]]].
intros b0 n0 c k(-> & ->)Seg;rewrite W88.
exact(ApA(n2w 88)(w2n tab-88)c k(or_introl(conj eq_refl eq_refl))Seg). }
assert(CmK9:linked_companion s9(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s8 s9 tab_ak 52 7 H7 stopA CmK8 Hh8 HA LeA D9 B9).
intros c C1 C2;exact(Kept9 tab_ak(w2n H7-w2n tab_ak)c(or_intror(conj eq_refl eq_refl))ltac:(unfold contained_word;lia)). }
pose proof(mapped_preserved _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_ & _ & (q & Q & Ql & _) & _);unfold heap_ptr_at in Q;rewrite Hh8 in Q;injection Q as <-.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc & Hc & Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold contained_word;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n sponge_frontier)with 2701132496 in *;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
 
destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9 & E11 & R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10 & E12 & R12).
destruct(m_store_frame s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9
ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as <-;eauto))as(w152 & E152 & K10 & W152 & A152 & L10 & G10 & D10 & B10 & C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite off_word in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11 & E13 & R13).
destruct(m_store_frame s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)
ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as <-;eauto))as(w160 & E160 & K11 & W160 & A160 & L11 & G11 & D11 & B11 & C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite off_word in A by lia;lia. }
pose proof(caller_path_marked _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
assert(HA11:heap_ptr_at s11 stopA)by(unfold heap_ptr_at in *;rewrite G11,G10;exact HA).
assert(Far:forall c:word 64,w2n tab<=w2n c ->memory s11 c=memory s9 c).
{ intros c C;rewrite K11,K10;[reflexivity| |];intros E;subst c;rewrite off_word in C by lia;lia. }
assert(CmA11:linked_companion s11(n2w 88)tab 20 3).
{ apply(companion_keep_above s9 s11 tab 20 3 stopA stopA CmA9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;exact(Far c C1). }
assert(CmK11:linked_companion s11(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s9 s11 tab_ak 52 7 stopA stopA CmK9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;apply Far;lia. }
assert(Links:warm_link_at s11 mv 152 /\warm_link_at s11 mv 160).
{ split.
- destruct CmA11 as(h & r0 & _ & Ar0 & _ & _ & Tr0 & _);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold gas_cell;rewrite K11;[pose proof E152 as Q;cbn[eval]in Q;rewrite L9,L8,La7 in Q;injection Q as <-;exact W152|].
intros E;apply(f_equal w2n)in E;rewrite !off_word in E by lia;lia.
- destruct CmK11 as(h & r0 & _ & Ar0 & _ & _ & Tr0 & _);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold gas_cell;pose proof E160 as Q;cbn[eval]in Q;rewrite L10,L9,L8,Lk7 in Q;injection Q as <-;exact W160. }
split.
{ intros Tk5;split;[exact Links|];split;[unfold has_word;rewrite L11,L10;exact Lm9|].
split.
2:{ split.
2:{ intros recipient Eval Nz;pose proof(Er s5 eq_refl eq_refl eq_refl)as Read.
rewrite Read in Eval;injection Eval as <-;rewrite<-(IfCall Nz).
unfold gas_cell;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by
(unfold contained_word;rewrite W88,off_word by lia;change(w2n sponge_frontier)with 2701132496 in Fh;lia).
exact Mw8. }
intros field Small;unfold gas_cell in *;assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply off_word;lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w field)%w(or_introl(conj eq_refl eq_refl)))by
(unfold contained_word;rewrite W88;change(w2n sponge_frontier)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);rewrite (Field7 field Small),Mem6;reflexivity. }
pose proof(eq_trans(eq_sym Stop)Ht9)as Eq;injection Eq as <-.
assert(H11:heap_ptr_at s11 stop)by(unfold heap_ptr_at;rewrite G11,G10;exact Stop).
assert(Bak:sourceBase<=w2n tab_ak)by lia.
pose proof(state_in_of s5(n2w 88)tab_ak 52 56 hp5 Tk5 Bak ltac:(lia) Hp5)as Tk.
assert(Tk11:table_state_in s11(n2w 88)tab_ak 52 56 hp5).
{ apply(state_in_frame_above s5 s11 tab_ak 52 56 7 hp5 Tk Bak ltac:(lia)ltac:(left;right;left;reflexivity)eq_refl).
- rewrite D11,D10,D9,D8,D7;exact D6.
- rewrite B11';exact(eq_sym B5).
- intros h H;pose proof(eq_trans(eq_sym H)Hp5)as E;injection E as <-;exists stop;split;[exact H11|split;[exact At9|lia]].
- intros x X Y;rewrite K11,K10 by(intros E;subst x;rewrite off_word in X by lia;lia).
rewrite(Kept9 tab_ak(w2n H7-w2n tab_ak)x(or_intror(conj eq_refl eq_refl)))by(unfold contained_word;lia).
rewrite(K8 x(Ne136 x ltac:(right;left;lia))),(K7 x ltac:(lia) ltac:(lia)),Mem6;reflexivity. }
destruct Tk11 as(hk & knew & Hk & _ & _ & Ck & _ & KEnd).
pose proof(eq_trans(eq_sym Hk)H11)as Eq;injection Eq as <-.
set(aa:=Build_table_instance tab 20 3 anew).
set(ak:=Build_table_instance tab_ak 52 7 knew).
assert(Ar:instance_ready s9 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|exact Contents]]]. }
assert(A11:instance_ready s11 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[exact(proj1(proj2(proj2 Ar)))|]]].
apply(table_contents_frame s9 s11 hk hk tab 20 24 3 anew Contents (N.le_refl _) (or_introl(or_introl eq_refl)) eq_refl).
- rewrite D11,D10;reflexivity.
- rewrite B11,B10;reflexivity.
- intros b len x Seg [X Y];pose proof(proj1(instance_span s9 hk aa b len Ar Seg))as Begin.
change(w2n tab<=w2n b)in Begin;rewrite K11,K10 by(intros E;subst x;rewrite off_word in X by lia;lia);reflexivity. }
assert(K11r:instance_ready s11 hk ak).
{ split;[exact Bak|split;[left;right;left;reflexivity|split;[change(8<=56);lia|exact Ck]]]. }
assert(S152:leaf_table_slot s11 mv 152 tab).
{ split;[rewrite D11,D10;exact A152|];unfold gas_cell;rewrite K11.
- cbn[eval]in E152;rewrite L9,L8,La7 in E152;injection E152 as <-;exact W152.
- intros E;apply(f_equal w2n)in E;rewrite !off_word in E by lia;lia. }
assert(S160:leaf_table_slot s11 mv 160 tab_ak).
{ split;[rewrite D11;exact A160|];cbn[eval]in E160;rewrite L10,L9,L8,Lk7 in E160;injection E160 as <-;exact W160. }
destruct(warm_pair_from_coverage s11 hk mv tab tab_ak H7 aa ak eq_refl eq_refl Gk eq_refl eq_refl eq_refl eq_refl
S152 S160 A11 K11r ltac:(apply(proj2(apart_as_segments _ _));intros b l I;exact(Apart b l(or_intror I)))
ltac:(intros b l Sg;pose proof(KEnd b l Sg);lia))as(Rows & Both & Unique & Floor).
split.
2:{ intros Rzero;pose proof(Er s5 eq_refl eq_refl eq_refl)as Er5;rewrite Rzero in Er5;injection Er5 as EqR.
destruct(IfCreate ltac:(congruence))as(AlKey & KeyLow & KeyEnd).
split.
{ unfold gas_cell;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 104)%w(or_introl(conj eq_refl eq_refl)))by
(unfold contained_word;rewrite W88,off_word by lia;change(w2n sponge_frontier)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;rewrite off_word by lia;lia).
apply Code7;congruence. }
exists kv,hp5,H7,hk,[aa;ak].
split.
- unfold gas_cell;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by
(unfold contained_word;rewrite W88,off_word by lia;change(w2n sponge_frontier)with 2701132496 in Fh;lia).
exact Mw8.
- split;[exact H11|split;[exact AlKey|split;[lia|split;[lia|split;[lia|split;[lia|split]]]]]].
+ split;[exact Fitk|intros x Q;exists hp5,(w2n H7-w2n hp5);split;[auto|]].
exact(query_in_segment hp5 H7 kv 20 Al5 Ah7 ltac:(lia) ltac:(lia) x Q).
+ split;[exact Rows|intros q [<-|[<-|[]]];split;[exact A11| |exact K11r|]].
* intros b len Seg.
assert(Away:segment_apart tab_ak(w2n H7-w2n tab_ak)b len).
{ apply(proj2(apart_as_segments owns aa) Apart tab_ak _ b len (or_intror(conj eq_refl eq_refl)) Seg). }
unfold segment_apart in *;lia.
* intros b len Seg;pose proof(KEnd b len Seg);unfold segment_apart;lia. }
exists hk,[aa;ak];split;[exact H11|split;[exact At9|split;[exact Hi9|split;[exact Hm|split;[exact Mt|split;[lia|]]]]]].
exact(conj Rows(conj Both(conj Unique Floor))). }
split;[exact P11|].
intros x A Z Lookup;rewrite K11,K10 by(intros E;subst x;rewrite off_word in Z by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)x(or_introl(conj eq_refl eq_refl))) by
(unfold contained_word;rewrite W88;change(w2n sponge_frontier)with 2701132496 in A;lia).
rewrite(K8 x (Ne136 x ltac:(left;lia))),(W7 x A Z Lookup),Mem6;reflexivity.
Qed.

 
Theorem warming_from_framed_msg_tablesL {F}(a:state 64 F)mv bo arr pl rows n bs cells site (watch:word 64->Prop):
(forall x,watch x ->w2n sponge_frontier<=w2n x /\w2n x+8<=w2n mv) ->
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells a ->(exists c,cells c) ->
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) ->
(exists st pad,keccak_scratch_layout a st pad sponge_frontier) ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv /\w2n kv+20<=w2n mv) ->
(exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk<=w2n mv) ->
(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists base,FLOOKUP(globals s1)precompile_global=Some(ValWord base) /\w2n lo<=w2n base /\w2n base+360<=w2n tab) /\
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab))) ->
(forall u,reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->creation_call_at a mv bo arr pl rows n bs cells u (clock site) /\forall x,watch x ->creation_lookup_word u (clock site) x) ->
caller_path process_message_binding invoke_message site msg_node a ->(exists first,(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\warmed_message_tables site mv mv first /\
(forall valid,(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->seeded_recipient s1 mv valid) ->warmed_recipient site mv valid) /\warming_header_transfer a site mv /\warming_word_transfer a site mv) /\frozen bo arr pl rows n bs cells a mv site /\forall x,watch x ->memory site x=memory a x.
Proof.
intros Bounds Ma Ha Lh Ia Cells Sp(st & pad & Lay)(kv & Lsa & Ks1 & Ks2)(akv & nk & Laka & Lnka & Nb & A88 & Aend)Keys GA R.
pose proof(frontier_gap a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply frozen_of_core;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached msg_node a(DecCall(strlit "m")One(strlit "msg_new")[]msg_cont)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached msg_node a msg_cont(set_var(strlit "m")v(set_locals(locals a)mid)))
by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:allocator_site(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(allocator_effect a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow & Low & Keys0).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _).
pose proof Ev as Ev';rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid & ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid & _ & Bmid & _).
pose proof(mapped_preserved _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(heap_next mv(n2w 176))).
{ pose proof(heap_next_ge mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n heap_limit)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=heap_next mv(n2w 176))in *.
pose proof(frozen_core_at bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in *.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))
by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(seq_stores_walk msg_store_list aa_node msg_node a sm site mv Path Qm Msm Lmm
ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;
change(w2n heap_limit)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))
as(sn & Psn & Qsn & Ksn & Lsn & Gsn & Dsn & Bsn & Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(frozen_core_at bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:heap_ptr_at sn tab)by(unfold heap_ptr_at;rewrite Gsn;exact Hmid).
pose proof(frozen_core_at bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_ & _ & (q & Q & Ql & Qh) & _).
unfold heap_ptr_at in Q,Hsn;rewrite Hsn in Q;injection Q as <-.
destruct(aa_constructor_at a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn
ltac:(intros hp Hp;unfold heap_ptr_at in Hp;rewrite Hsn in Hp;injection Hp as <-;exact(aligned_heap_next _ _))
ltac:(intros hp Hp;unfold heap_ptr_at in Hp;rewrite Hsn in Hp;injection Hp as <-;change(w2n sponge_frontier)with 2701132496 in G80;unfold sourceBase;lia)
Psn)as(s1 & tab' & stop & P1 & Cr1 & La1 & Created & Tab1 & Pf1 & M1 & B1 & Lc1 & Low1).
unfold heap_ptr_at in Tab1;rewrite Hsn in Tab1;injection Tab1 as <-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP & KA & (r & Er & Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite set_var_key by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)
by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached msg_node a aa_cont s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(level2_walkL a mv bo arr pl rows n bs cells s1 tab stop site msg_node a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia)
(aligned_heap_next _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 CmA3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(level3_table_keysL a mv bo arr pl rows n bs cells s3 tab site msg_node a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 CmA3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak CmA5 CmK5 Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))
by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))
by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
assert(Origin:forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->
creation_call_at a mv bo arr pl rows n bs cells u (clock site) /\forall x,watch x ->creation_lookup_word u (clock site)x).
{ intros u Rcre Mem Send;apply(GA u (reached_trans _ _ _ _ _ _ Q5 Rcre)).
- rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
- intros x X1 X2;rewrite Mem,(Mc5 x X1 ltac:(lia)),(Mc3 x ltac:(unfold contained_word;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x X2). }
enough(Result:(table_state s5(n2w 88)tab_ak 52 56 ->(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\(warmed_message_tables site mv mv tab /\(eval s5(tx_load 152)=Some(ValWord(n2w 0)) ->created_warm_key_range site mv mv)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell site mv field=gas_cell s5 mv field) /\(forall recipient,eval s5(tx_load 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->gas_cell site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells a mv site /\forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->creation_lookup_word u (clock site)x) ->
memory site x=memory s5 x).
{ destruct Result as(Tables & Fr & Kept);destruct(Tables Tk5)as(Links & Bind & (Pair & CreatedKey) & Field & Dest).
assert(Header:warming_header_transfer a site mv).
{ intros field value Size Init;rewrite(Field field Size);unfold gas_cell.
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply off_word;pose proof(w2n_lt tab);lia).
change(w2n sponge_frontier)with 2701132496 in G80.
rewrite(Mc5 (mv+n2w field)%w ltac:(lia) ltac:(lia)),(Mc3 (mv+n2w field)%w ltac:(unfold contained_word;change(w2n lo)with 88;lia));exact(Init sn s1 tab Qsn Cr1 Hsn). }
assert(Older:warming_word_transfer a site mv).
{ intros x Floor Below Lookup;rewrite(Kept x Floor Below).
- change(w2n sponge_frontier)with 2701132496 in Floor.
rewrite(Mc5 x ltac:(lia) ltac:(lia)),(Mc3 x ltac:(unfold contained_word;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x Below).
- intros u AtU Mem Send;apply(Lookup u(reached_trans _ _ _ _ _ _ Q5 AtU)).
+ rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
+ intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold contained_word;change(w2n lo)with 88;lia)),
(Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2). }
split;[|split;[exact Fr|]].
- exists tab;split;[exact Links|split;[exact Bind|split;[exact Pair|split;[|exact(conj Header Older)]]]];intros valid Seed.
destruct(Seed sn s1 tab Qsn Cr1 Hsn)as(key & Target & Read & Safe);exists key;split.
2:{ split;[|exact Safe].
assert(Read5:eval s5(tx_load 152)=Some(ValWord key)).
{ pose proof(Er s1 eq_refl eq_refl (fun x _ _=>eq_refl))as E1.
rewrite Read in E1;injection E1 as <-.
apply Er;[rewrite Lc5,Lc3 by discriminate;reflexivity|rewrite Ad5;exact Ad3|].
intros x Lo Hi;rewrite(Mc5 x Lo ltac:(lia));apply Mc3;unfold contained_word;change(w2n lo)with 88;lia. }
split;[exact(Dest key Read5)|intros ->;exact(CreatedKey Read5)]. }
rewrite(Field 24 ltac:(lia));unfold gas_cell in *.
assert(Off:w2n(mv+n2w 24)%w=w2n mv+24)by(apply off_word;pose proof(w2n_lt tab);lia).
change(w2n sponge_frontier)with 2701132496 in G80.
rewrite(Mc5 (mv+n2w 24)%w ltac:(lia) ltac:(lia)),(Mc3 (mv+n2w 24)%w ltac:(unfold contained_word;change(w2n lo)with 88;lia));exact Target.
- intros x W;destruct(Bounds x W)as(Floor & Below).
exact(Older x Floor Below (fun u AtU Send Keep=>proj2(GA u AtU Send Keep)x W)). }
apply(level4_reached_tablesL a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(aligned_heap_next _ _)Atk Ti5 Gk CmA5 CmK5 Hp5
M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab);[|intros u Rcre Mem Send;exact(proj1(Origin u Rcre Mem Send))| |exact R5].
+ exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
* rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
* rewrite Du,Ad5;exact Ad3.
* intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold contained_word;change(w2n lo)with 88;lia.
+ destruct Lay as(Ks & Kp & Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & _) & (Cp & _) & _).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs & Bp & _).
destruct(reached_keeps_key _ _ Cs msg_node a empty_node s5(proj1 Ma)Bs Q5)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp msg_node a empty_node s5(proj1 Ma)Bp Q5)as(_ & Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
End QagG.

Module Qadf.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QgX.
Definition packet_catalog_field (bs tx:word 64)(old fresh:list table_instance)index b len:=
(b=bs /\len=80) \/(b=tx /\len=72) \/exists r,(r=index \/List.In r(old++fresh)) /\instance_segments r b len.
Theorem transport_packet_catalog_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes (extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> list_zones -> Prop):
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall hp parts records zones old fresh index,heap_ptr_at s hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready s hp index ->
catalog_separates_table parts records zones index ->apart_from(builder_protected_segments bs tx(old++fresh))index ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->catalog_directory s hp dir parts records zones ->
withdrawal_scan_regions parts records zones bs tx buf cell ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
extra hp parts records zones ->
exists top more rs zs,w2n hp<=w2n top /\ directory_growth hp parts records zones more rs zs /\
catalog_directory t top dir more rs zs /\
(forall base len a,packet_catalog_field bs tx old fresh index base len ->contained_word base len a ->memory t a=memory s a) /\
ending top more rs zs) ->
packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads & IX) Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh index H Name Ready Safe Apart B Dir Regions T Group Sep Reads)as(top & more & rs & zs & Grow & Step & End & Keep & Next).
assert(Below:forall b len,catalog_protected_region parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len ((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known);lia. }
assert(Protect:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more rs zs b len).
{ intros b len R;exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ R (Below b len R) Step). }
assert(Move:forall r,instance_ready s hp r ->(r=index \/List.In r(old++fresh)) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a (or_intror(or_intror(ex_intro _ r(conj S Seg)))) Inside). }
pose proof Regions as(Bs & Tx & Cell & Buf & Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep bs 80 a (or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep tx 72 a (or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* eapply runtime_group_data_frame;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a (or_intror(or_intror(ex_intro _ r(conj(or_intror I)Seg))))).
* split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|now right].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(Keep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready (or_introl eq_refl))|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(catalog_address_floor_after_growth hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
End Qadf.

Module Qafu.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl.
Import Qve QUw QbH QcQ.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QHX QkL.
Theorem runtime_warm_insertion {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target) ->
owned_query 20 owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Strong (Fit & Query) ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & Dw & _)).
change(gas_cell s msg 152=Word(table_address target))in Dptr;change(table_bytes target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(Strong hp target Ptr (proj1(proj1 Gr target ltac:(apply in_elt))) (eq_sym Di))as Ready0.
assert(Q:forall x,query_words key(table_bytes target)x ->exists b len,other_segments owns(front++post)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_ordered_insertion s t hp owns front target post key value ret M ltac:(congruence) Key Val ND Bounds Q ltac:(congruence) Ptr A Max Ready0 Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,fresh,(pre++replace_arrays target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(updated_row_bindings t msg _ pre target post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
*
replace ((old++fresh)++(pre++replace_arrays target arrays::post))with(front++replace_arrays target arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qafu.

Module QafG.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QbH QOr QdI QYM Qn6.
Import QcQ Qdu QXY QF9 Qep Q8A Qadf QgX.
Theorem warm_directory_insertion {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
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
reusable_instance_group t top owns later /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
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
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group WordFrame))]]]].
split;[exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ (proj1 Heat) (proj2(proj2(Bounds _ _ Msg))) Growth)|].
exists(replace_arrays item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End QafG.

Module QafH.
Import list.
Import pan_commonProps.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QbH QOr QdI QYM Qn6.
Import QcQ Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qbi QaG.
Definition warm_insertion_regions (owns:word 64->N->Prop)msg old fresh index b n:=
owns b n \/(b=msg /\n=176) \/instance_segments index b n \/exists r,List.In r(old++fresh) /\instance_segments r b n.

Theorem warm_insertion_regions_ready {F}(s:state 64 F)hp bs tx msg fence first old fresh index owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
owns fence(w2n first-w2n fence) ->index_message_separation s msg ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready s hp index ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
(forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r) ->
let extended:=warm_insertion_regions owns msg old fresh index in
(forall b n,extended b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
exists warm,List.Forall2(represents_block_row s msg)message_access_rows warm /\
List.NoDup(map table_address warm) /\reusable_instance_group s hp extended warm.
Proof.
intros(h & os & fs & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Hp Fence IX Name Ready B T Checked extended.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;
[apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;
[apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs;rewrite map_app in ND.
pose proof(Bounds _ _ Fence)as(F0 & F1 & F2).
split.
- intros b len [O|[(-> & ->)|[Ix|(q & Q & Seg)]]].
+ exact(Bounds b len O).
+ lia.
+ destruct Ready as(Base & Width & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Ix).
+ destruct(Checked q Q)as(Base & Width & Wide & Live);exact(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
- exists warm;split;[exact Warm|split;[exact(NoDup_app_remove_l _ _ ND)|]].
assert(Inside:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
split;[|intros r q I J Ne;exact(proj2 Gr r q(Inside r I)(Inside q J)Ne)].
intros r I;destruct(proj1 Gr r(Inside r I))as(Rdy & Away).
split;[exact Rdy|intros b len p bytes [O|[(-> & ->)|[Ix|(q & Q & Seg)]]] Part].
+ exact(Away b len p bytes O Part).
+ pose proof(Away fence(w2n first-w2n fence)p bytes Fence Part);unfold segment_apart in *;lia.
+ exact(proj2(IX hp index Hp Name Ready b len Ix) warm r p bytes Warm I Rdy Part).
+ assert(Ne:table_address r<>table_address q).
{ intro E;apply(NoDup_app_disj (map table_address(old++fresh))(map table_address warm) ND (table_address q));
[apply in_map;exact Q|rewrite <-E;apply in_map;exact I]. }
apply(proj2 Gr r q(Inside r I)(in_or_app _ _ _(or_introl Q))Ne b len p bytes Seg Part).
Qed.
End QafH.

Module QafI.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QayX Qar QeM QcQ QjS QiK QaX Qam QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Q0H QadY QaH QuF.
Import QNq.
Import QqG QbH.
Import Qad0 Qb0 Qjq Qlw.

 
Theorem mixed_ordered_insertion_linked {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
resident_table_query(table_address dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(array_capacity(table_arrays_at dst))(table_stride dst)key(table_bytes dst) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
truncate_row t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Rq H Al Max Row G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct(insert_linked_row_resident s t hp owns dst(pre++post)key value rv Row Group Ne Bounds Rq H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End QafI.

Module Qaf1.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QbH QOr QdI QYM Qn6.
Import QcQ Qdu QXY QF9 Qep Q8A Qadf QgX.
Import words alignment.
Import QacQ QeM Qar QaX Qam QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Import QQk QNq QaH.
Import Q0H QbH Qtj.
Import QaeI QabT Qb0.
Import Parameters.
Import Qar QaH Qjd QaX Qad6 Qgx QbW Qbi QbH Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.
Import Qad0 Qb0 Qjq Qlw.

 
Theorem warm_directory_insertion_linked {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
catalog_directory s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns warm ->List.NoDup(map table_address warm) ->
catalog_warm_rows s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
gas_cell s msg 152=Word dst ->
(forall row,List.In row warm ->table_address row=dst ->truncate_row s hp row /\
resident_table_query(table_address row)hp(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))(table_stride row)key(table_bytes row)) ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=external_regions parts hp top in
w2n hp<=w2n top /\directory_growth hp parts records zones more records zones /\catalog_directory t top dir more records zones /\
catalog_warm_rows t top more records zones msg /\List.Forall2(represents_block_row t msg)message_access_rows later /\
reusable_instance_group t top owns later /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(exists item arrays rest,warm=item::rest /\later=replace_arrays item arrays::rest /\table_address item=dst /\
(replace_arrays item arrays=item \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong M T K V Run.
pose proof(catalog_bound_warm_rows s hp parts records zones msg Heat warm Bind (fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell s msg 152=Word(table_address item))in S;
change(table_bytes item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->table_address item<>table_address r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
destruct(Strong item(or_introl eq_refl)(eq_sym Addr))as(TrI & Rq).
destruct(linked_insert_preserves_directory_resident s t hp owns item rest key value dir parts records zones ret M ltac:(congruence) K V Rq
Ne Bounds Dir A Max TrI Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Origin & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(represents_block_row t msg)message_access_rows(replace_arrays item arrays::rest)).
{ apply(updated_row_bindings t msg _ [] item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
exists top,(replace_arrays item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame(conj ReadCells(ex_intro _ item(ex_intro _ arrays(ex_intro _ rest(conj eq_refl(conj eq_refl(conj(eq_sym Addr)Origin))))))))))]]]].
split;[exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ (proj1 Heat) (proj2(proj2(Bounds _ _ Msg))) Growth)|].
exists(replace_arrays item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End Qaf1.

Module Qacx.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl.
Import Qve QUw QbH QcQ.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.

 
Theorem runtime_warm_insertion_linked {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->truncate_row s h target /\
resident_table_query(table_address target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(array_capacity(table_arrays_at target))(table_stride target)key(table_bytes target)) ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(exists hp top target arrays,heap_ptr_at s hp /\reusable_instance_ready s hp target /\heap_ptr_at t top /\table_address target=dst /\
truncate_row t top(replace_arrays target arrays) /\(replace_arrays target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Strong ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & Dw & _)).
change(gas_cell s msg 152=Word(table_address target))in Dptr;change(table_bytes target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as RdT.
destruct(Strong hp target Ptr RdT(eq_sym Di))as(Row0 & Rq).
destruct(mixed_ordered_insertion_linked s t hp owns front target post key value ret M ltac:(congruence) Key Val ND Bounds Rq Ptr A Max Row0 Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|split;[exact W|exists hp,top,target,arrays;exact(conj Ptr(conj RdT(conj P(conj(eq_sym Di)(conj Ready Origin)))))]].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,fresh,(pre++replace_arrays target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(updated_row_bindings t msg _ pre target post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
*
replace ((old++fresh)++(pre++replace_arrays target arrays::post))with(front++replace_arrays target arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qacx.

Module QTw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import Qaw Qbj QbH QbP Qci Qdj QlU QtY QY QT Qah QU QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap QZ Qcj Qda Qcl QcK Qce QaP Qgx QcR QbU QaD QaL QQ Qat QR1 Qa2 Qdx Qab QaB QcQ Qrs Qml QaZ QbQ QJ Qbw Qe4 Qa5 Qaa QN QcD Qej Qch Qad Qao QhZ Qn0 Qagg QAp QhX Q6g Qae.
Import Qhv QabT Qb0 Qau QaH Qar Qac Qef QaX Qg5 Qcf Qlw Qam QcO Qjd Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1 Qbi.

Import QxW Qup QHX Qby.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem warm_address_frames {F}(s t:state 64 F) child r hp a ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 168=Word(table_address r) ->
has_word s(strlit "addr")a ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell) /\
(forall key,List.In key[strlit "bs";strlit "ts";builder_index_name false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold has_word in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=table_address r).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:truncate_row e2 hp r)by exact(truncate_row_data s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:heap_ptr_at e2 hp)by exact H.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
split.
- intros cell Hc;rewrite Mt;exact(reusable_set_high e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body cell Hc).
- intros key In;rewrite Gt;exact(block_set_names e2 z v Me2 Body key In).
Qed.

 
Theorem warm_address_prep_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child key written second pa pb ret:
let pair:=[auth_row written pa;auth_row second pb] in
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->(exists v,gas_cell s child 168=Word v) ->
has_word s(strlit "addr")key ->aligned 3 key ->
(forall hp r,heap_ptr_at s hp ->gas_cell s msg 152=Word(table_address r) ->reusable_instance_ready s hp r ->
w2n key+24<=w2n hp /\apart_from(fun c k=>c=key /\k=24)r /\instance_group s hp(below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)r)) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists hp stop moved,heap_ptr_at s hp /\heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
gas_cell s msg 152=Word(table_address moved) /\truncate_row t stop moved /\instance_group t stop(below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)moved) /\
prep_links t bs pl rows n bo arr tx log builder msg fence first child.
Proof.
intros pair M Fr Ev(G & (C1 & C2) & L1 & L2)(v & V168)Key Ak KeyFacts Run.
destruct G as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tr & W & Gr & ND & Bnd).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Nab:table_address a<>table_address b).
{ rewrite map_app in ND;apply NoDup_app_remove_l in ND;cbn in ND;inversion ND as[|? ? Na _];intros E;apply Na;left;exact(eq_sym E). }
destruct(proj1 Gr a Ia)as(Ra & ApO).
pose proof(conj Ra(warm_link_instance s msg 152 hp a L1 Sa Ra))as TrA.
destruct(proj1 Gr b Ib)as(Rb & _).
pose proof(conj Rb(warm_link_instance s msg 160 hp b L2 Sb Rb))as TrB.
assert(Slot:gas_cell s child 168=Word(table_address a)).
{ unfold child_message_links,load_table in C1;unfold gas_cell in *;rewrite V168,Sa in C1;cbn in C1;subst v;exact V168. }
assert(Wb24:table_bytes a<=24)by(rewrite Wa;vm_compute;discriminate).
destruct(KeyFacts hp a H Sa Ra)as(Kh & ApK & Gp & PAp).
destruct(warm_address_pair_linked s t child a hp key written second pa pb ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Gp PAp Run)
as(stop & moved & Hs & Als & Sp & Ad & By & St & Tm & Gm & Pm & Xm & Keep & D & B).
destruct(warm_address_frames s t child a hp key ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Run)as(Hi & Gn).
assert(High:forall off,off=168 \/off=176 ->memory t(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros off Off;apply Hi;pose proof(proj1 Fr)as Lw;change(w2n heap_limit<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
rewrite frame_slot_offset by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);lia. }
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(KeepB:forall b0 len x,88<=w2n b0 ->24<=len ->w2n b0+len<=w2n hp ->(forall c k,instance_segments a c k ->segment_apart b0 len c k) ->
contained_word b0 len x ->memory t x=memory s x).
{ intros b0 len x L0 L24 Lh Sep C;apply(Keep b0 len x L0 L24 Lh);[|exact C].
intros b' n0 c k(-> & ->)Sg;exact(Sep c k Sg). }
destruct(rt_member_replace s t bs pl rows n bo arr tx log builder msg fence first hp old fresh[a;b][]a moved stop Lay Gr(fun q m Q=>match Q with end)Ia
Hs Als Sp(Gn _(or_introl eq_refl))(Gn _(or_intror(or_introl eq_refl)))D B KeepB Ad By St(proj1 Tm)Xm)as(RMt & _).
destruct(Bnd fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(F88 & F24 & Fh).
assert(MsgKeep:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply(KeepB fence(w2n first-w2n fence));[exact F88|exact F24|exact Fh| |].
- intros c k Sg;exact(ApO fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Sg).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
assert(TrBt:truncate_row t stop b).
{ apply(truncate_row_mono t hp stop b);[|exact(proj1 Sp)].
apply(truncate_row_segments s t hp b TrB D B).
intros c k x Sg Cx.
destruct(reusable_table_contents_segments s hp _ _ _ _(proj2(proj2(proj2 Rb)))(proj1 Rb)(proj1(proj2(proj2 Rb)))c k Sg)as(C88 & C24 & Ch).
apply(KeepB c k x C88 C24 Ch);[|exact Cx].
intros c' k' Sa';exact(proj2 Gr a b Ia Ib Nab c k c' k' Sg Sa'). }
exists hp,stop,moved;split;[exact H|split;[exact Hs|split;[exact Als|split;[exact Sp|split;[rewrite Ad;exact Sa|split;[exact Tm|split;[exact Gm|split;[exact Pm|]]]]]]]].
split;[exact RMt|split].
- unfold child_message_links,load_table in *;rewrite(High 168),(High 176),(MsgKeep 152),(MsgKeep 160)by auto;exact(conj C1 C2).
- split.
+ exists stop,moved;split;[unfold gas_cell;rewrite(MsgKeep 152)by auto;rewrite Ad;exact Sa|exact Tm].
+ exists stop,b;split;[unfold gas_cell;rewrite(MsgKeep 160)by auto;exact Sb|exact TrBt].
Qed.
End QTw.

Module Q5A.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL QdH.
Import Qve QHX.
Import QbH QOr QdI QYM Qn6.
Import QcQ Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import words alignment.
Import QacQ QeM Qar QaX Qam QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Import QQk QNq QaH.
Import Q0H QbH Qtj.
Import QaeI QabT Qb0.
Import Parameters.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).

 
Theorem registered_warm_insertion_cover {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->truncate_row s h target /\
resident_table_query(table_address target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(array_capacity(table_arrays_at target))(table_stride target)key(table_bytes target)) ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\index_message_separation t msg) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(exists hp top target arrays,heap_ptr_at s hp /\reusable_instance_ready s hp target /\heap_ptr_at t top /\table_address target=dst /\
truncate_row t top(replace_arrays target arrays) /\(replace_arrays target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong M T K V Run.
destruct(runtime_warm_insertion_linked s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong T K V Run)as(Final & Frame & Moved).
split;[|exact(conj Frame Moved)].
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
destruct(warm_directory_insertion_linked s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I))) M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells & ExD).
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
End Q5A.

Module QaUB.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import QaEm Qhw Qb6.
Import SourceSemantics Parameters.
Import QabU QaMs QKy QcJ QbF Qcb Qap Qak Qai QaY.
Theorem initialized_registered_prior_account input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
apply(registered_prior_account block_lookup_tail s s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret
(path_mapped _ _ _ _ M Full)(reached_root _ _)Init Arg Slot Row);[|exact Run].
intros u v r W Inv E.
assert(K:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out u _ D Root(reached_trans _ _ _ _ _ _ At W)),
<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ W)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(account_witness_registered_tables input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib r
D (reached_trans _ _ _ _ _ _ Full W) K L F I U P Inv E ltac:(lia)).
Qed.
End QaUB.

Module QbGS.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import Qdh QkL Qep Qah QHK.
Local Abbreviation allocation:=(index_record_alloc false).
Import Q8A Qjd.
Import Qb1R QaAN QaEj.
Theorem account_allocation_separation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->index_message_separation t msg.
Proof.
intros owns M Base Root Low Before Hi Align KB Init Stable Run.
destruct(registered_allocation_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Stable Run)as(Final & MsgWords & WarmWords).
destruct Init as((h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More) &
hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(none:=fun (_:word 64)(_:N)=>False).
assert(Away:apart_from(with_builder_buffer none buf)index)by(intros b k q n0 [[]|B];apply Scratch;exact B).
assert(Range:forall b k,with_builder_buffer none buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp)
by(intros b k [[]|(-> & ->)];unfold sourceBase in Low;lia).
destruct(index_allocation_updates_row_origin initial s t hp index buf rv none M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & _).
assert(R:forall r,List.In r ws ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_after_relocation s t msg hp top index (replace_arrays index arrays) ws Stable H ltac:(lia) Name Ready _ New eq_refl Origin Warm _ R _).
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_builder_index) _ _ Run);exact Name.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(R r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte (fun b k a=>WarmWords hp ws H Warm R r b k a I)).
Qed.
End QbGS.

Module Qbvs.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import QaEm Qhw Qb6.
Import SourceSemantics Parameters.
Import QabU QaMs QKy QcJ QbF Qcb Qap Qak Qai QaY.
Import Qep Q1p QbB7 QaEm QaVt QMS Qhw.
Theorem initialized_prior_account_separation input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
index_message_separation t msg.
Proof.
intros owns D start Root At Nib lo L F I U P Init Stable Low Hi Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(index_separation_same_frame s t msg Eq Stable).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
pose proof(registered_read_mark_separation en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te (index_separation_same_frame s en msg Entry Stable) In Exec)as Se.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
exact(index_separation_same_frame last t msg Exit(account_witness_index_separation input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P
(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf) Low Hi (index_separation_same_frame fin before msg Next Se) RunW ltac:(lia))).
Qed.
End Qbvs.

Module QbGT.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import QaEm Qhw Qb6.
Import SourceSemantics Parameters.
Import QabU QaMs QKy QcJ QbF Qcb Qap Qak Qai QaY.
Import Qep Q1p QbB7 QaEm QaVt QMS Qhw.
Import QbyB QbB8 QPr.
Theorem initialized_prior_account_fields input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
scan_table_descriptor_words s t tx /\forall b len a,owns b len ->contained_word b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[split|].
+ exact(f_equal(fun z=>gas_cell z tx 16)Eq).
+ intros q Sq off O;exact(f_equal(fun z=>gas_cell z q off)Eq).
+ intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(registered_read_mark_fields en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te In Exec)as((Aw & Fields) & MarkW).
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(account_witness_scan_fields input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P
(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf) RunW ltac:(lia))as((Bw & Later) & WitW).
assert(Bf:gas_cell before tx 16=gas_cell fin tx 16)by(exact(f_equal(fun z=>gas_cell z tx 16)Next)).
split;[split|].
+ change(gas_cell(state_frame t)tx 16=gas_cell(state_frame s)tx 16);rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+ intros q Sq off O;change(gas_cell(state_frame t)q off=gas_cell(state_frame s)q off);rewrite Exit,<-Entry.
assert(Se:gas_cell en tx 16=Word q)by(change(gas_cell(state_frame en)tx 16=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>gas_cell z q off)Next)(Fields q Se off O))).
+ intros b len a Own Cell Lo;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End QbGT.

Module Qb2g.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import QaxR QaJ QaR.
Import QbK QbW.
Theorem account_allocation_keeps_block_index {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:

mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(index_record_alloc false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(index_record_alloc false,s)=(Some(panSem.Return rv),t) ->
forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->exists hp,heap_ptr_at s hp /\instance_ready s hp r /\gas_cell s bs 72=Word(table_address r).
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
intros h r P R Slot.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Bl Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InQ(or_introl Q))as Rq;pose proof(proj2 Bind)as S;change(gas_cell s bs 72=Word(table_address q))in S.
assert(Cell:gas_cell t bs 72=gas_cell s bs 72).
{ unfold gas_cell;apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);unfold sourceBase in Low;lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);left;lia]. }
assert(Id:table_address r=table_address q)by congruence.
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
assert(Pin:pinned(table_address q)88)by(left;right;right;exists q;auto).
destruct(Range _ _ (or_introl Pin))as(_ & _ & End).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Kp:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address q)off=gas_cell s(table_address q)off).
{ intros off O;unfold gas_cell;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in O;lia).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q InQ) _ _ _ _ Own Seg);[right|left];lia. }
assert(D:read_table_instance t(table_address q)=read_table_instance s(table_address q))by(unfold read_table_instance,read_table_word;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:r=q)by(rewrite <-(read_reusable_instance t h r(fresh_instance_is_reusable t h r R)),Id,D;exact(read_reusable_instance s hp q(fresh_instance_is_reusable s hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qb2g.

Module QbQa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QalN QdI QMS QPr QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qla QbF Qaz QLr QyI QdK Qdg QtI Qh2 Qaj Qa7 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q1y Qas Qaw QaH Qbi QajV Qcr Qe9 QaqP Qkq Qam Qar QaR Qa2 Qbj QbK Qad QY QaX QZ QaJ QU Qbl QiX Qbe Qbw QaG.
Import lemmas.
Import QazV QZ5 Qnz Qqt QTb QEm.
Import QL4 Qaxt QfB Qbd QbT QbH QbI Qas QZ Qdq.
Import alignment.
Import Qkq Qjd Qg2 Qej Qo0 QZ5.
Import SourceSemantics Parameters.
Import QaD Qae QcS Qah Qtj.
Import QasZ Qakn Qauk QatN QlH QnG Ql2 Qdu.

Import QYk QanE QaZe Qa6V Qrm Qep QdC QaEj QaG QaLd QtV Qas QZ QbW Qcw Qaw7 Qsb Qby QaDh Qhy Quj.
Local Abbreviation allocation:=(index_record_alloc false).
Theorem account_index_allocation_storage {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership X s dir out) ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership Y t dir out) /\
exists top ix,heap_ptr_at t top /\instance_ready t top ix /\(forall b len,instance_segments ix b len ->Y b len) /\FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)).
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Run.
pose proof(registered_account_index_allocation initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB (registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init) Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=storage_index_private_reads s hp dir registry R ks ns ord half parts records zones).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,with_builder_buffer keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0 [Phys|(-> & ->)];[exact(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b n0 Phys)|unfold sourceBase in Low;lia]. }
assert(Apart:apart_from(with_builder_buffer keep buf)ix).
{ intros b n0 c k [Phys|BufReg] Piece;[|exact(Scratch _ _ _ _ BufReg Piece)].
exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir (Cov hp ix H Name Ready c k Piece)(SI c k Piece) b n0 Phys). }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv keep M Base Root H Al ltac:(lia) Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run)).
split.
- refine(register_storage_after_physical_growth X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Ms AT (ex_intro _ top(conj Hit(conj A Grow))) _ Dom Byte Names Final (fun top T=>read_mark_regions_extend s t hp top X H T)).
intros b len a Phys Cell0;apply(Words b len a Phys Cell0).
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb Buf b len Phys)as Away.
unfold contained_word,segment_apart in *;lia.
- exists top,(replace_arrays ix arrays);refine(conj Hit(conj New(conj _ _)));[|rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index) _ _ Run);exact Name].
exact(read_mark_relocated_segments s t hp top X ix (replace_arrays ix arrays) H Hit New eq_refl Origin(Cov hp ix H Name Ready)).
Qed.
End QbQa.

Module Qb2h.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import Qdh QkL Qep Qah QHK.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QcwD.
Import QxQ Qall.
Theorem account_allocation_lookup_coverage {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
forall X,covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run X Cov.
destruct(registered_allocation_runtime_with_words initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)as(Words & _).
pose proof(proj1 Tables)as R;pose proof R as(hp & os & fs & ws & H & Rest).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_coverage_return s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros os0 fs0 ws0;exact(Words hp os0 fs0 ws0 H).
Qed.
End Qb2h.

Module Qcaf.
Import Qtx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QalN QdI QMS QPr QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qla QbF Qaz QLr QyI QdK Qdg QtI Qh2 Qaj Qa7 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q1y Qas Qaw QaH Qbi QajV Qcr Qe9 QaqP Qkq Qam Qar QaR Qa2 Qbj QbK Qad QY QaX QZ QaJ QU Qbl QiX Qbe Qbw QaG.
Import lemmas.
Import QazV QZ5 Qnz Qqt QTb QEm.
Import QL4 Qaxt QfB Qbd QbT QbH QbI Qas QZ Qdq.
Import alignment.
Import Qkq Qjd Qg2 Qej Qo0 QZ5.
Import SourceSemantics Parameters.
Import QaD Qae QcS Qah Qtj.
Import QasZ Qakn Qauk QatN QlH QnG Ql2 Qdu.

Import QYk QanE QaZe Qa6V Qrm Qep QdC QaEj QaG QaLd QtV Qas QZ QbW Qcw Qaw7 Qsb Qby QaDh Qhy Quj.
Local Abbreviation allocation:=(index_record_alloc false).
Import QbQa QFY Qvh Qa8B QbrQ QbE Qasm QhU.
Import Qyl.
Theorem account_allocation_indexed_scan {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
index_message_separation s msg ->named_storage_index_span s dir buf ->named_builder_indices_apart s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_index_span t dir buf /\named_builder_indices_apart t /\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(account_index_allocation_storage initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(registered_account_index_allocation initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB (registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init) Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=fun b len=>storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len \/ instance_segments item b len \/ (b=tx /\len=72)).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,with_builder_buffer keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0 [[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0 & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:apart_from(with_builder_buffer keep buf)ix).
{ intros b n0 c k [[Phys|[Seg|TxSeg]]|BufReg] Piece;[|exact(builder_indices_apart_sym _ _ (Pairs hp ix item H Name Named Ready Ready60) b n0 c k Seg Piece)|exact(IXapart _ _ _ _ (or_intror(or_introl TxSeg)) Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir (Cov hp ix H Name Ready c k Piece)(SI c k Piece) b n0 Phys). }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv keep M Base Root H Al ltac:(lia) Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run)).
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0 & Wi & Wide & Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item)_ Live (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg)) C);specialize(Slab b len Seg);unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row s t hp top item H Named Ready60 NamedT Ret)|split;[exact(named_storage_index_span_from_instance t dir buf top item NamedT Ret (Span hp item H Named Ready60))|split]]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir Ms Dom Byte Hit (proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a (or_introl Phys) C).
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold contained_word,segment_apart in *;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(reusable_address_unique t h top st item(fresh_instance_is_reusable t h st Rs)(fresh_instance_is_reusable t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=replace_arrays ix arrays).
{ apply(reusable_address_unique t h top ac _ (fresh_instance_is_reusable t h ac Ra)(fresh_instance_is_reusable t top _ New)).
assert(NamedA:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)))by(rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index) _ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(builder_indices_apart_relocate s t hp top ix item _ Ready60 New eq_refl Origin (Pairs hp ix item H Name Named Ready Ready60)).
- unfold load_table;rewrite(Words tx 72 _ (or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qcaf.
