From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0001 ProofBatch0022 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0030 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0028 ProofBatch0023 ProofBatch0017 ProofBatch0025.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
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

Module QbgW.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtO.
Local Opaque evaluate guest_table.
Import QaB QbQ Qa0 QaA.
Import Q4q Q4r QkT QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ3 QRs Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3c.
Import Q50 QSG Qa6 QaI QaC Q2E.
Import QgZ QgO Qqp QSm QfG Qax QLF QOp Qau QGH.
Import Q13 QYi QpF Qbn.
Import Qk0.
Import Q6q Q5t Q7c.
Import QYj QacJ.
Import QVS Q2v QvY Qbu Qbh.
Import QkO Qb3.
Import Qjb.
Import QwZ QacK Qa8 Qc9.
Import QjD Qes Qkm.
Import Qam1 Q6J.
Import QlC QcP.
Import Qux QGn QcX.
Import QLZ Qyz.
Definition put_scalar (e:exp 64):prog 64:=Call(Some(Some(Local,strlit "w"),None))(strlit "tx_put_u256")[loc "p";e].
Lemma scalar_field_effect {F} (s u t:state 64 F) (base p top:word 64) e:
code s=guest_table ->has_word s(strlit "p")p -> FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->w2n base<=w2n p ->w2n p+56<=dimword 64 ->
evaluate(put_scalar e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
exists n,1<=n<=33 /\has_word t(strlit "p")(p+n2w n)%w /\globals t=globals s /\
forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros C P Hp Range Low Fit Call Advance.
rewrite evaluate_eqn in Call;cbn [put_scalar evaluate_body OPT_MMAP loc eval] in Call;rewrite P in Call.
destruct(eval s e) as [scalar|] eqn:Arg in Call;[|discriminate Call].
assert(Fn:FLOOKUP guest_table(strlit "tx_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(scalar_emitter,One))) by (vm_compute;reflexivity).
cbn [OPTION_BIND] in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_ && _)%bool in Call;[|discriminate Call].
destruct(clock s=?0) in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(scalar_emitter,?st)]=>set(entry:=st) in * end.
destruct(evaluate(scalar_emitter,entry)) as [[r|] z] eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _) in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _) in Call;[injection Call as <-|discriminate Call].
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(scalar_emitter_output entry z p top _ C D Hp (proj2 Range) Fit Run) as (n & Bound & -> & G & Mem).
destruct(assignment_state _ _ _ _ Advance) as (v & Add & ->).
cbn [eval loc OPT_MMAP set_var set_locals locals] in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as <-.
exists n;split;[exact Bound|split;[|split;[exact G|intros cell Below;apply Mem;left;lia]]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition scalar_field off:=panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w off)).
Definition after_nonce:=match after_chain_word with Seq _ (Seq _ q)=>q|_=>Skip end.
Lemma nonce_shape:after_chain_word=Seq(put_scalar(scalar_field 16))(Seq cursor_advance after_nonce).
Proof. reflexivity. Qed.
End QbgW.

Module Qbe1.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtO.
Local Opaque evaluate guest_table.
Import QaB QbQ Qa0 QaA.
Import Q4q Q4r QkT QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ3 QRs Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3c.
Import Q50 QSG Qa6 QaI QaC Q2E.
Import QgZ QgO Qqp QSm QfG Qax QLF QOp Qau QGH.
Import Q13 QYi QpF Qbn.
Import Qk0.
Import Q6q Q5t Q7c.
Import QYj QacJ.
Import QVS Q2v QvY Qbu Qbh.
Import QkO Qb3.
Import Qjb.
Import QwZ QacK Qa8 Qc9.
Import QjD Qes Qkm.
Import Qam1 Q6J.
Import QlC QcP.
Import Qux QGn QcX.
Import QLZ Qyz.
Import QbgW.
Definition field_frame {F} (s t:state 64 F) (base:word 64) begin_ low high:=
exists stop,begin_+low<=stop<=begin_+high /\has_word t(strlit "p")(base+n2w stop)%w /\
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Definition field_inputs {F} (s:state 64 F) (base top:word 64) offset:=
code s=guest_table /\has_word s(strlit "p")(base+n2w offset)%w /\
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) /\w2n base<=w2n top<=w2n heap_limit.
Definition bounded_fields {F} p low high:=forall (s t:state 64 F) base top offset,
field_inputs s base top offset ->w2n base+offset+high+56<=dimword 64 ->
evaluate(p,s)=(None,t) ->field_frame s t base offset low high.

Lemma scalar_frame_pair {F} e (s u t:state 64 F) base top offset:
field_inputs s base top offset ->w2n base+offset+33+56<=dimword 64 ->
evaluate(put_scalar e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->field_frame s t base offset 1 33.
Proof.
intros (C & P & Hp & Range) Fit Call Step.
assert(Pos:w2n(base+n2w offset)%w=w2n base+offset) by (apply frame_slot_offset;lia).
destruct(scalar_field_effect s u t base _ top e C P Hp Range ltac:(lia) ltac:(lia) Call Step) as (n & Nn & T & G & Clean).
exists(offset+n);split;[lia|rewrite <-word_add_n2w,WORD_ADD_ASSOC;auto].
Qed.



Lemma scalar_finish {F} e:@bounded_fields F (Seq(put_scalar e)cursor_advance) 1 33.
Proof. intros s t base top off Inputs Fit E;destruct(seq_done _ _ _ _ E) as (u & A & B);exact(scalar_frame_pair _ _ _ _ _ _ _ Inputs Fit A B). Qed.
Lemma scalar_then {F} e q lo hi:@bounded_fields F q lo hi ->
@bounded_fields F (Seq(put_scalar e)(Seq cursor_advance q)) (1+lo) (33+hi).
Proof.
intros Tail s t base top off Inputs Fit E;destruct(seq_done _ _ _ _ E) as (u & A & Rest).
destruct(seq_done _ _ _ _ Rest) as (v & B & Q).
destruct(scalar_frame_pair e s u v base top off Inputs ltac:(lia) A B) as (j & J & P & G & Clean).
destruct Inputs as (C & _ & Hp & Range).
assert(Cv:code v=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
destruct(Tail v t base top j ltac:(split;[exact Cv|split;[exact P|rewrite G;auto]]) ltac:(lia) Q) as (k & K & T & G' & Clean').
exists k;split;[lia|split;[exact T|split;[congruence|intros a Low;exact(eq_trans(Clean' a Low)(Clean a Low))]]].
Qed.
Lemma field_choice {F} g a b al ah bl bh:@bounded_fields F a al ah ->@bounded_fields F b bl bh ->
@bounded_fields F (If g a b) (N.min al bl)(N.max ah bh).
Proof.
intros A B s t base top off Inputs Fit E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[v]| |]|];try discriminate E;destruct(negb _) in E.
- destruct(A _ _ _ _ _ Inputs ltac:(lia) E) as (k & Range & Rest);exists k;split;[lia|exact Rest].
- destruct(B _ _ _ _ _ Inputs ltac:(lia) E) as (k & Range & Rest);exists k;split;[lia|exact Rest].
Qed.
Definition fee_fields:=match after_nonce with Seq fees _=>fees|_=>Skip end.
Theorem fee_field_bounds {F}:@bounded_fields F fee_fields 1 66.
Proof.
unfold fee_fields,after_nonce,after_chain_word,encoding_writes,encoding_program,function_body;
cbn [guestFn_tx_encode_generic body].
exact(field_choice _ _ _ 1 33 (1+1)(33+33) (scalar_finish _) (scalar_then _ _ _ _ (scalar_finish _))).
Qed.

Definition after_gas_limit:=match after_nonce with Seq _ (Seq _ (Seq _ rest))=>rest|_=>Skip end.
Definition gas_limit_field:=Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";tx_field 144].
End Qbe1.

Module QL0.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtO.
Local Opaque evaluate guest_table.
Import QaB QbQ Qa0 QaA.
Import Q4q Q4r QkT QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ3 QRs Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3c.
Import Q50 QSG Qa6 QaI QaC Q2E.
Import QgZ QgO Qqp QSm QfG Qax QLF QOp Qau QGH.
Import Q13 QYi QpF Qbn.
Import Qk0.
Import Q6q Q5t Q7c.
Import QYj QacJ.
Import QVS Q2v QvY Qbu Qbh.
Import QkO Qb3.
Import Qjb.
Import QwZ QacK Qa8 Qc9.
Import QjD Qes Qkm.
Import Qam1 Q6J.
Import QlC QcP.
Import Qux QGn QcX.
Import QLZ Qyz.
Import QbgW.
Import Qbe1.
Definition recipient_emitter:=function_body guestFn_tx_put_to.
Lemma recipient_output {F} (s t:state 64 F) dst ret:
code s=guest_table ->has_word s(strlit "dst")dst ->w2n dst+56<=dimword 64 ->
evaluate(recipient_emitter,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=21 /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros C D Fit E;destruct(short_encoding_arm _ _ _ _ _ _ _ D E) as [(k & B & R)|Tail].
{ exists k;split;[lia|exact R]. }
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "to")) as [to_|] in Tail;[|discriminate Tail];cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(encode_bytes,?st)]=>set(entry:=st) in * end.
destruct(evaluate(encode_bytes,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:has_word entry(strlit "n")(n2w 20)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(short_bytes_output entry z dst (n2w 20) ret C Base Len ltac:(change(20<=55);lia) Fit Run).
Qed.

Definition width_call f (es:list(exp 64)):=Call(Some(Some(Local,strlit "w"),None))f es.
Lemma width_call_result {F} f es (s u:state 64 F):
evaluate(width_call f es,s)=(None,u) ->
exists vs pc ls sh val z,OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var(strlit "w")val(set_locals(locals s)z).
Proof.
intro Call;rewrite evaluate_eqn in Call;cbn [width_call evaluate_body] in Call.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate Call];destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate Call].
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(pc,_)) as [[r|] z] eqn:Run;try destruct r;try discriminate Call.
destruct(negb _) in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _) in Call;[injection Call as <-|discriminate Call].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.

Lemma advance_by_width {F} (s z t:state 64 F) p k:
has_word s(strlit "p")p ->
evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->
has_word t(strlit "p")(p+n2w k)%w /\globals t=globals z /\memory t=memory z.
Proof.
intros P A;destruct(assignment_state _ _ _ _ A) as (val & Add & ->).
cbn [eval loc OPT_MMAP set_var set_locals locals] in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as <-.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity|auto].
Qed.
Definition put_recipient:=width_call(strlit "tx_put_to")[loc "p";tx_field 152].
Lemma recipient_frame_pair {F} (s u t:state 64 F) base top off:
field_inputs s base top off ->w2n base+off+21+56<=dimword 64 ->
evaluate(put_recipient,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
field_frame s t base off 1 21.
Proof.
intros (C & P & _ & _) Fit E A.
destruct(width_call_result _ _ _ _ E) as (vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord(base+n2w off)%w)) in P;rewrite P in Args;destruct(eval s(tx_field 152)) as [recipient|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "tx_put_to")=Some([(strlit "dst",One);(strlit "to",One)],(recipient_emitter,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")(base+n2w off)%w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pos:w2n(base+n2w off)%w=w2n base+off) by (apply frame_slot_offset;lia).
destruct(recipient_output entry z _ val C D ltac:(lia) Run) as (k & Bound & -> & G & Clean).
destruct(advance_by_width _ _ _ _ k P A) as (T & G' & M).
exists(off+k);split;[lia|split;[rewrite <-word_add_n2w,WORD_ADD_ASSOC;exact T|split;[exact(eq_trans G' G)|intros a Low;rewrite M;apply Clean;left;lia]]].
Qed.



Definition after_recipient:=match after_gas_limit with Seq _ (Seq _ q)=>q|_=>Skip end.
Definition before_calldata:=match after_recipient with Seq _ (Seq _ q)=>q|_=>Skip end.
End QL0.

Module Qj6.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QacK Qat.
Lemma header_length_range {F} (s t:state 64 F) len ret:
code s=guest_table ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->
exists w,1<=w<=9 /\ret=ValWord(n2w w).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_header_len body evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[v]| |]|];try discriminate E;destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- _;exists 1;split;[lia|reflexivity].
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & last & Args & L & Measure & End & _).
cbn [OPT_MMAP eval] in Args;rewrite Nn in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_be_length_result entry z len val V Measure) as (n & -> & B).
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st) in * end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn [eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64 (n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[lia|exact(proj1(encoding_return _ _ _ _ _ R End))].
Qed.
Theorem list_length_range {F} (s t:state 64 F) len ret:code s=guest_table ->has_word s(strlit "payload_len")len ->
evaluate(function_body guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->
exists w,1<=w<=9 /\ret=ValWord(n2w w).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval] in E;rewrite Nn in E;cbn [OPTION_BIND] in E.
assert(Fn:FLOOKUP guest_table(strlit "rlp_header_len")=Some([(strlit "n",One)],(function_body guestFn_rlp_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_header_len,entry)) as [[r|] u] eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
apply(header_length_range entry u len ret C);[unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End Qj6.

Module QlD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Definition small_reference (v:panSem.v 64):=exists n,v=ValWord(n2w n) /\ n<=33.
Lemma early_size {F} g n p:n<=33 ->@return_spec F small_reference p ->
@return_spec F small_reference (Seq(If g (panLang.Return (Const(n2w n))) Skip)p).
Proof.
intros Bound Rest s t val E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E.
cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _);[rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- _;exists n;auto|].
rewrite(evaluate_eqn Skip) in E;exact(Rest s t val E).
Qed.
End QlD.

Module QkV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Definition payload_key:=strlit "payload".


Definition child_size_loop:=match function_body guestFn__node_rlp_finish with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq(If _ (Dec _ _ _ (Seq p _)) _) _)))))=>p|_=>panLang.Skip end.
Definition child_size_step:=match child_size_loop with While _ p=>p|_=>panLang.Skip end.
Lemma payload_add {F} (s t:state 64 F) key n m:has_word s payload_key(n2w n) ->has_word s key(n2w m) ->
evaluate(Assign Local payload_key(Op Add[Var Local payload_key;Var Local key]),s)=(None,t) ->
has_word t payload_key(n2w(n+m)).
Proof.
intros Nn Mm E;destruct(assignment_state _ _ _ _ E) as (v & A & ->).
cbn [eval extra.OPT_MMAP] in A;rewrite Nn,Mm in A.
change(Some(@ValWord 64(n2w n+(n2w m+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0),word_add_n2w in A;injection A as <-.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QkV.

Module Ql5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Definition begin_stores:=match function_body guestFn__node_rlp_begin with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ p))))=>p|_=>panLang.Skip end.
Definition branch_begin_effect {F} (s t:state 64 F) fr:=
memory t(fr+n2w 40)%w=panSem.Word(n2w 0) /\forall a,
a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Lemma frame_zero_stores {F} (s t:state 64 F) fr ret:
has_word s(strlit "fr")fr ->has_word s(strlit "cbuf")(n2w 0) ->
has_word s(strlit "clen")(n2w 0) ->has_word s payload_key(n2w 0) ->
evaluate(begin_stores,s)=(Some(panSem.Return ret),t) ->branch_begin_effect s t fr.
Proof.
intros Fr Buf Len Pay E.
destruct(return_after_store _ _ _ _ _ _ E) as (u & A & E1).
destruct(return_after_store _ _ _ _ _ _ E1) as (v & B & E2).
destruct(return_after_store _ _ _ _ _ _ E2) as (z & C & Ret).
pose proof(return_zero_state _ _ _ Ret) as ->.
assert(Lu:locals u=locals s) by(lazymatch type of A with evaluate(?p,_)=_=>apply fmap_eq_flookup;intro k;exact(framed_sound k p eq_refl s u None A I) end).
assert(Lv:locals v=locals s) by(lazymatch type of B with evaluate(?p,_)=_=>rewrite <-Lu;apply fmap_eq_flookup;intro k;exact(framed_sound k p eq_refl u v None B I) end).
assert(Fu:has_word u(strlit "fr")fr) by(unfold has_word;rewrite Lu;exact Fr).
assert(Fv:has_word v(strlit "fr")fr) by(unfold has_word;rewrite Lv;exact Fr).
assert(L:has_word u(strlit "clen")(n2w 0)) by(unfold has_word;rewrite Lu;exact Len).
assert(P:has_word v payload_key(n2w 0)) by(unfold has_word;rewrite Lv;exact Pay).
destruct(stored_word s u _ (Var Local(strlit "cbuf")) _ (n2w 0) (increment_eval s _ fr (n2w 24) Fr) Buf A) as (_ & _ & OtherA).
destruct(stored_word u v _ (Var Local(strlit "clen")) _ (n2w 0) (increment_eval u _ fr (n2w 32) Fu) L B) as (_ & _ & OtherB).
destruct(stored_word v z _ (Var Local(strlit "payload")) _ (n2w 0) (increment_eval v _ fr (n2w 40) Fv) P C) as (_ & Cell & OtherC).
split;[exact Cell|intros a D1 D2 D3;change(memory z a=memory s a);rewrite OtherC,OtherB,OtherA by assumption;reflexivity].
Qed.

Definition begin_tag:=panLang.Load One(increment(strlit "node")(n2w 0)):exp 64.
Theorem initialize_branch_frame {F} (s t:state 64 F) fr ret:has_word s(strlit "fr")fr ->
eval s begin_tag=Some(ValWord(n2w 3)) ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
branch_begin_effect s t fr.
Proof.
intros Fr Tag E;destruct(returned_decl _ _ _ _ _ _ _ E) as (tag & u & Read & A & ->).
change(eval s begin_tag=Some tag) in Read;rewrite Tag in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A) as (x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C) as (zz & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(K:has_word entry(strlit "k")(n2w 3)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run.
cbn [evaluate_body eval] in Run;rewrite K in Run;change(evaluate(begin_stores,entry)=(Some(panSem.Return ret),last)) in Run ||
(change(evaluate(panLang.Skip,entry)) with (None,entry) in Run;change(evaluate(begin_stores,entry)=(Some(panSem.Return ret),last)) in Run).
change(branch_begin_effect entry last fr);eapply frame_zero_stores;[| | | |exact Run];
unfold entry,payload_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr || reflexivity.
Qed.
End Ql5.

Module Qmv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV QjD Qag.
Definition value_size_expr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 168)).
Definition value_ptr_expr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 160)).
Definition value_add:=DecCall(strlit "vl2")One(strlit "rlp_value_encoded_len")[value_ptr_expr;value_size_expr]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "vl2")])).
Definition branch_sizes:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq child_size_loop value_add).




Definition scan_readers:=map strlit ["node_ref_len";"mpt_fail"].
Lemma scan_keeps_data {F}:@preserves_data F child_size_loop.
Proof. apply(length_reader_sound (reader_env scan_readers) (checked_readers_sound scan_readers ltac:(vm_compute;reflexivity)));
vm_compute;reflexivity. Qed.
End Qmv.

Module Qabo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.








Definition fill_bytes:exp 64:=Op asm.Add [Var Local(strlit "hl");Var Local(strlit "payload")].
Definition buffer_tail:=match function_body guestFn__node_rlp_finish with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p)))))))=>p|_=>Skip end.
Definition fill_buffer:=DecCall(strlit "buf")One(strlit "alloc")[fill_bytes]buffer_tail.
End Qabo.

Module Qld.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV QjD Qag.
Import Qmv Qabo.
Definition extension_size_expr:=panLang.Load One(increment(strlit "node")(n2w 48)):exp 64.
Definition extension_sizes:=DecCall(strlit "rl")One(strlit "node_ref_len")[extension_size_expr]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "rl")])).
Definition when_tag tag (p:prog 64):=If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w tag)))p panLang.Skip.
End Qld.

Module QlZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QaB Qjt Qak QaTu.

Import QbZ8.
Import QGE Qg7 Qau QlT Qcs QaA QaT QaM QR9.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Lemma counted_compact_output {F} (s t:state 64 F) start:
has_word s(strlit "o")start ->evaluate(While compact_guard compact_step,s)=(None,t) ->
exists last,has_word t(strlit "o")last /\w2n last+clock t<=w2n start+clock s.
Proof.
remember(clock s) as fuel eqn:Fuel;revert s t start Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t start Fuel O E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s compact_guard) as [[[w]| | ]|];try discriminate E.
destruct(negb _) eqn:A;[|injection E as <-;exists start;split;[exact O|lia]].
destruct(clock s=?0) eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(compact_step,dec_clock s)) as [[r|] mid] eqn:Step.
{ pose proof(byte_assign_exit compact_step eq_refl _ _ _ Step);destruct r;contradiction || discriminate E. }
pose proof(counter_effect_sound (strlit "o") compact_step 1 eq_refl (dec_clock s) start O) as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step) as Bound;cbn [clock dec_clock set_clock] in Bound.
destruct(IH (clock mid) ltac:(lia) mid t _ eq_refl Next E) as (last & At & End).
assert(D:w2n(start+n2w 1)%w<=w2n start+1) by(change((w2n start+1) mod dimword 64<=w2n start+1);apply N.Div0.mod_le).
exists last;split;[exact At|lia].
Qed.
Theorem compact_encoded_length {F} (s t:state 64 F) ret:mapped s ->
evaluate(compact_body,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E) as (flag & u & _ & R1 & _).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (i & v & _ & R2 & _).
lazymatch type of R2 with evaluate(Seq ?p _,_)=_=>assert(NoEarly:forall(a b:state 64 F) val,evaluate(p,a)<>(Some(panSem.Return val),b)) end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn [evaluate_body] in Early.
destruct(eval a _) as [[[w]| | ]|];try discriminate Early;destruct(negb _) in Early;
lazymatch type of Early with evaluate(?p,_)=_=>exact(byte_assign_exit p eq_refl _ _ _ Early) end. }
destruct(seq_return_after _ _ _ _ _ NoEarly R2) as (before & Setup & Rest).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (o & z & [= <-] & R3 & _).
destruct(seq_return_after _ _ _ _ _ (fun a b val Early=>ordinary_while compact_guard compact_step (byte_assign_exit compact_step eq_refl) a b _ Early) R3) as (endst & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(While compact_guard compact_step,entry)=(None,endst)) in Loop.
assert(Init:has_word entry(strlit "o")(n2w 1)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(counted_compact_output entry endst _ Init Loop) as (w & W & Size).
assert(B:@terminating_budget F (While compact_guard compact_step)(1+heapEnd)).
{ apply(key_byte_loop "nibs" _ _ 2);[exact compact_reads|..];vm_compute;repeat split;discriminate || reflexivity. }
pose proof(B entry None endst (mapped_preserved _ _ _ _ Setup M) Loop ltac:(discriminate)) as Clock.
exists w;split;[rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;rewrite W in Ret;destruct(_<=?_) in Ret;[now injection Ret|discriminate]|change(w2n(n2w 1:word 64)) with 1 in Size;lia].
Qed.
End QlZ.

Module Qk5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Lemma finish_field_word {F} (s:state 64 F) key ptr off w got:
has_word s key ptr ->memory s(ptr+n2w off)%w=panSem.Word w ->
eval s (panLang.Load One(increment key(n2w off)))=Some(ValWord got) ->got=w.
Proof.
intros Ptr Cell Read;cbn [eval] in Read;rewrite(increment_eval _ _ _ _ Ptr) in Read;
cbn [ValWord mem_load mem_load_f] in Read.
destruct(classical_dec _);[rewrite Cell in Read;now injection Read|discriminate].
Qed.
End Qk5.

Module Qmi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Lemma measured_lookup_0:FLOOKUP guest_table(strlit "nibble_list_to_compact")=Some([(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)],(compact_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma measured_lookup_1:FLOOKUP guest_table(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(function_body guestFn_rlp_bytes_encoded_len,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Lemma compact_sets_length {F} (s t:state 64 F) args:mapped s ->
evaluate(panLang.Call(Some(Some(Local,strlit "clen"),None))(strlit "nibble_list_to_compact")args,s)=(None,t) ->
exists w,has_word t(strlit "clen")w /\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(assignment_call _ _ _ _ _ E) as (vs & b & ls & rt & val & z & _ & L & Run & ->).
unfold lookup_code in L;rewrite(proj1 M),measured_lookup_0 in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(compact_encoded_length entry _ _ M Run) as (w & -> & B).
exists w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact B].
Qed.
Definition compact_length_pair:=match function_body guestFn__node_rlp_begin with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq(If _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ program)))) _) _))))=>program|_=>panLang.Skip end.
End Qmi.

Module Qmj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qmi.
Definition extend_prepare:=match function_body guestFn__node_rlp_begin with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (If _ p _) _))))=>p|_=>panLang.Skip end.
End Qmj.

Module QmW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QaB Qjt Qak QaTu.

Import QbZ8.
Import QGE Qg7 Qau QlT Qcs QaA QaT QaM QR9.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Import QdQ Qa8 QZ Qa0 QaI QbQ.
Lemma compact_write_step {F} (s t:state 64 F) dst o len:
has_word s(strlit "dst")dst ->has_word s(strlit "o")o ->w2n o<len ->w2n dst+len<=dimword 64 ->
evaluate(compact_step,s)=(None,t) ->unchanged_around_bytes s t (w2n dst) len.
Proof.
intros D O Below Room Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Addr:eval s(Op Add[Var Local(strlit "dst");Var Local(strlit "o")])=Some(ValWord(dst+o)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite D,O;change(Some(ValWord(dst+(o+n2w 0))%w)=Some(ValWord(dst+o)%w));rewrite (proj1 WORD_ADD_0);reflexivity. }
assert(At:w2n(dst+o)%w=w2n dst+w2n o) by(rewrite <-(n2w_w2n o) at 1;apply frame_slot_offset;lia).
destruct(byte_write_range _ _ s u (dst+o)%w (w2n dst) len Addr ltac:(lia) Store) as (_ & _ & Keep).
destruct(seq_done _ _ _ _ Tail) as (v & A & B).
destruct(assignment_state _ _ _ _ A) as (x & _ & ->);destruct(assignment_state _ _ _ _ B) as (y & _ & ->);exact Keep.
Qed.
Lemma compact_step_counter {F} key delta (s t:state 64 F) w:counter_effect key compact_step=Some delta ->
has_word s key w ->evaluate(compact_step,s)=(None,t) ->has_word t key(w+n2w delta)%w.
Proof. intros Check W Run;pose proof(counter_effect_sound key compact_step _ Check s w W) as Next;rewrite Run in Next;exact Next. Qed.
Lemma compact_write_loop {F} (s t:state 64 F) dst n i o:
has_word s(strlit "dst")dst ->has_word s(strlit "n")n ->has_word s(strlit "i")i ->
has_word s(strlit "o")o ->2*w2n o<=w2n i+2 ->w2n n+2<dimword 64 ->
w2n dst+(w2n n/2+2)<=dimword 64 ->
evaluate(While compact_guard compact_step,s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
remember(clock s) as fuel;revert s t i o Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i o Fuel D Nn I0 O Count Fit Space Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s compact_guard) as [[[w]| | ]|] eqn:G;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0))) eqn:Active;[|injection Run as <-;intros a _;reflexivity].
destruct(lower_true s _ _ _ G ltac:(intro Z;subst w;discriminate Active)) as (idx & lim & Ix & Nx & Less).
unfold has_word in Ix;rewrite I0 in Ix;injection Ix as <-;change(FLOOKUP(locals s)(strlit "n")=Some(ValWord lim)) in Nx;rewrite Nn in Nx;injection Nx as <-.
destruct(clock s=?0) eqn:Empty;[discriminate Run|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in Run.
destruct(evaluate(compact_step,dec_clock s)) as [[r|] mid] eqn:Step;
[pose proof(byte_assign_exit compact_step eq_refl _ _ _ Step);destruct r;contradiction || discriminate Run|].
assert(Off:w2n o<w2n n/2+2) by lia.
pose proof(compact_write_step (dec_clock s) mid dst o _ D O Off Space Step) as First.
pose proof(compact_step_counter (strlit "i") 2 (dec_clock s) mid i eq_refl I0 Step) as NextI.
pose proof(compact_step_counter (strlit "o") 1 (dec_clock s) mid o eq_refl O Step) as NextO.
pose proof(compact_step_counter (strlit "n") 0 (dec_clock s) mid n eq_refl Nn Step) as NextN.
pose proof(compact_step_counter (strlit "dst") 0 (dec_clock s) mid dst eq_refl D Step) as NextD.
rewrite (proj1 WORD_ADD_0) in NextD,NextN.
pose proof(evaluate_clock _ _ _ _ Step) as Clock;cbn [clock dec_clock set_clock] in Clock.
assert(Ratio:2*w2n(o+n2w 1)%w<=w2n(i+n2w 2)%w+2) by(rewrite !frame_slot_offset by lia;lia).
pose proof(IH (clock mid) ltac:(lia) mid t _ _ eq_refl NextD NextN NextI NextO Ratio Fit Space Run) as Later.
intros a Away;rewrite Later by exact Away;exact(First a Away).
Qed.

Import Qjh QhX.
Definition compact_first_byte:=match compact_body with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Lemma first_compact_byte {F} (s t:state 64 F) dst len:
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w 0) ->0<len ->
evaluate(compact_first_byte,s)=(None,t) ->unchanged_around_bytes s t (w2n dst) len /\
(exists i,has_word t(strlit "i")i) /\ forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros D I0 Pos E;destruct(if_normal_side _ _ _ _ _ E) as [Even|Odd].
- destruct(byte_write_range (Var Local(strlit "dst")) _ s t dst (w2n dst) len D ltac:(lia) Even) as (Loc & _ & Keep);
split;[exact Keep|split;[exists(n2w 0);unfold has_word;rewrite Loc;exact I0|intros;rewrite Loc;reflexivity]].
- destruct(seq_done _ _ _ _ Odd) as (u & Byte & Assign).
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) len D ltac:(lia) Byte) as (Loc & _ & Keep).
destruct(assignment_state _ _ _ _ Assign) as (v & [= <-] & ->);split;[exact Keep|split;[exists(n2w 1);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence]].
Qed.
Theorem compact_encoding_range {F} (s t:state 64 F) dst n ret:
has_word s(strlit "dst")dst ->has_word s(strlit "n")n ->w2n n+2<dimword 64 ->
w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(compact_body,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
intros D Nn Fit Space E;destruct(returned_decl _ _ _ _ _ _ _ E) as (flag & u & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (i & v & [= <-] & R2 & ->).
lazymatch type of R2 with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;assert(NoEarly:forall(a b:state 64 F) val,evaluate(p,a)<>(Some(panSem.Return val),b)) end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn [evaluate_body] in Early.
destruct(eval a _) as [[[w]| | ]|];try discriminate Early;destruct(negb _) in Early;
lazymatch type of Early with evaluate(?p,_)=_=>exact(byte_assign_exit p eq_refl _ _ _ Early) end. }
destruct(seq_return_after _ _ _ _ _ NoEarly R2) as (before & Setup & Rest).
change(evaluate(compact_first_byte,entry)=(None,before)) in Setup.
assert(De:has_word entry(strlit "dst")dst /\has_word entry(strlit "n")n /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(first_compact_byte _ _ _ (w2n n/2+2) (proj1 De)(proj2(proj2 De)) ltac:(lia) Setup) as (First & (index & Ix) & Other).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (o & z & [= <-] & R3 & ->).
destruct(seq_return_after _ _ _ _ _ (fun a b val Early=>ordinary_while compact_guard compact_step (byte_assign_exit compact_step eq_refl) a b _ Early) R3) as (last & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(row:=st) in * end.
assert(LoopKeys:has_word row(strlit "dst")dst /\has_word row(strlit "n")n /\has_word row(strlit "i")index /\has_word row(strlit "o")(n2w 1)).
{ unfold row,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite(Other(strlit "dst") ltac:(discriminate)),(Other(strlit "n") ltac:(discriminate));unfold has_word in *;intuition. }
destruct LoopKeys as (Dr & Nr & Ir & Or).
pose proof(compact_write_loop row last dst n index (n2w 1) Dr Nr Ir Or ltac:(change(2<=w2n index+2);lia) Fit Space Loop) as Tail.
pose proof(return_local_state _ _ _ _ Ret) as ->.
intros a Away;change(memory last a=memory s a);rewrite Tail by exact Away;exact(First a Away).
Qed.
End QmW.

Module Qml.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qmi.
Definition leaf_value_length:exp 64:=panLang.Load One(increment(strlit "node")(n2w 56)).
Definition leaf_value_ptr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 48)).
Definition leaf_value_sum:=DecCall(strlit "vl")One(strlit "rlp_value_encoded_len")[leaf_value_ptr;leaf_value_length]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "vl")])).





Import Qmj.
Definition compact_encode_call:=match compact_length_pair with Seq p _=>p|_=>panLang.Skip end.


Lemma bytes_measure_readonly {F}:@preserves_call F(strlit "rlp_bytes_encoded_len").
Proof. apply(arithmetic_functions_sound 4);vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End Qml.

Module Qmr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Definition compact_size_word(n:word 64):word 64:=(word_lsr n 1+n2w 2)%w.
Lemma compact_size_nat n:w2n(compact_size_word n)=w2n n/2+2.
Proof.
assert(H:w2n(word_lsr n 1)=w2n n/2) by(rewrite w2n_lsr;reflexivity).
unfold compact_size_word;rewrite frame_slot_offset;[now rewrite H|rewrite H;pose proof(w2n_lt n);change(dimword 64) with 18446744073709551616 in *;lia].
Qed.
Definition reserve_compact:=match extend_prepare with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Lemma reserved_compact {F} (s t:state 64 F) hp n:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nlen")n ->evaluate(reserve_compact,s)=(None,t) ->
has_word t(strlit "cbuf")hp /\memory t=memory s /\w2n hp+(w2n n/2+2)<=w2n heap_limit /\w2n n+2<dimword 64.
Proof.
intros C Hp Fit Nn E;destruct(assignment_call _ _ _ _ _ E) as (vs & b & ls & rt & val & z & Args & L & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
change(lookup_code(code s)(strlit "alloc")[ValWord(compact_size_word n)]=Some(b,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(heap_alloc_return entry z (compact_size_word n) val C eq_refl Run) as (p & Old & Room & End & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Fit);rewrite compact_size_nat in Room.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Mem|split;[lia|]]].
change(w2n heap_limit) with 2952790016 in End;change(dimword 64) with 18446744073709551616;lia.
Qed.

Local Opaque guest_table.
Theorem compact_call_range {F} (s t:state 64 F) dst n:
code s=guest_table ->has_word s(strlit "cbuf")dst ->has_word s(strlit "nlen")n ->
w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->
evaluate(compact_encode_call,s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
intros C Buf Len Fit Space E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & rt & value & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "node")(n2w 32));Var Local(strlit "nlen");Var Local(strlit "isl");Var Local(strlit "cbuf")]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One _)) as [ptr|];[|discriminate Args].
change(eval s(Var Local(strlit "nlen"))=Some(ValWord n)) in Len;change(eval s(Var Local(strlit "cbuf"))=Some(ValWord dst)) in Buf.
rewrite Len,Buf in Args;destruct(eval s(Var Local(strlit "isl"))) as [leaf|];[|discriminate Args];injection Args as <-.
change(lookup_code(code s)(strlit "nibble_list_to_compact")[ptr;ValWord n;leaf;ValWord dst]=Some(pc,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,measured_lookup_0 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
exact(compact_encoding_range entry z dst n value eq_refl eq_refl Fit Space Run).
Qed.
End Qmr.

Module QlO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU QR9 QgB.
Open Scope N_scope.


Import QaM.
Definition slot_shape {F} (s:state 64 F) key:=option_map (@shape_of 64) (FLOOKUP(locals s)key).
Definition keeps_slot_shape {F} key (p:prog 64) := forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> resumes r -> slot_shape t key=slot_shape s key.
Lemma while_keeps_slot_shape {F} key g b : @keeps_slot_shape F key b -> @keeps_slot_shape F key (While g b).
Proof.
intros body s;remember (clock s) as k;revert s Heqk;induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[|injection E as <- <-;reflexivity].
destruct (clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as spent;cbn [clock set_clock dec_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (body _ _ _ B Logic.I)|
rewrite (IH (clock u) ltac:(lia) u eq_refl t r E ok);exact (body _ _ _ B Logic.I)].
Qed.
Fixpoint shape_checked (p:prog 64) : bool :=
match p with
| Assign Local name _=>true
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>shape_checked b
| Seq a b | If _ a b=>shape_checked a && shape_checked b
| Call (Some(None,None)) _ _=>true
| Call (Some(Some(Local,name),None)) _ _=>true
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| _=>false end.
Lemma restored_shape {F} key name (s u t:state 64 F) :
slot_shape u key=slot_shape t key ->
(key<>name -> slot_shape t key=slot_shape s key) ->
option_map (@shape_of 64)(FLOOKUP (res_var (locals u) (name,FLOOKUP (locals s) name)) key)=slot_shape s key.
Proof. intros E same;unfold slot_shape in *;rewrite FLOOKUP_pan_res_var_thm;destruct (decide _) as [->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma checked_slot_update {F} key name (st:state 64 F) value:
is_valid_value st Local name value=true ->slot_shape(set_var name value st)key=slot_shape st key.
Proof.
unfold is_valid_value,slot_shape;cbn [lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [->|];[|reflexivity].
destruct(FLOOKUP(locals st)key);[|discriminate];intro H;apply bool_decide_spec in H;cbn;congruence.
Qed.
Lemma shape_checked_sound {F} key p : shape_checked p=true -> @keeps_slot_shape F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply while_keeps_slot_shape,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_shape key m st u);[exact (IHp C _ _ _ B ok)|].
intros D;unfold slot_shape;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (eval st e);[|injection E as <- <-;contradiction];destruct (is_valid_value _ _ _ _) eqn:V;[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[apply checked_slot_update,V|reflexivity].
- destruct (eval st e) as [[[w]|xs|nm xs]|],(eval st e0);try solve [injection E as <- <-;contradiction].
destruct (mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[res|] u] eqn:U.
+ injection E as <- <-;exact (IHp1 A _ _ _ U ok).
+ rewrite (IHp2 B _ _ _ E ok);exact (IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[exact (IHp1 A _ _ _ E ok)|exact (IHp2 B _ _ _ E ok)].
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction];
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct (evaluate(b,_)) as [[res|] u];[destruct res|];try solve [injection E as <- <-;contradiction];
destruct (negb _);[injection E as <- <-;contradiction|].
+ destruct (is_valid_value _ _ _ _) eqn:V;[|injection E as <- <-;contradiction];injection E as <- <-.
exact(checked_slot_update key name st v V).
+ injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction].
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z];[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
eapply (restored_shape key m st u);[exact (IHp C _ _ _ U ok)|].
intros D;unfold slot_shape;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;contradiction];destruct (_ && _)%bool;injection E as <- <-;contradiction.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;contradiction.
Qed.
End QlO.

Module Qmn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Definition measure_compact_tail:=match compact_length_pair with Seq _ p=>p|_=>panLang.Skip end.
Lemma measure_tail_readonly {F}:@preserves_data F measure_compact_tail.
Proof.
apply(arithmetic_body_sound (arithmetic_function 5)(arithmetic_functions_sound 5));vm_compute;reflexivity.
Qed.
Definition outside_compact_heap (base cell:word 64):=w2n cell+8<=w2n base \/ w2n heap_limit<=w2n cell.
Theorem prepared_key_footprint {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(extend_prepare,s)=(None,t) ->
forall a,outside_compact_heap hp a ->memory t a=memory s a.
Proof.
intros Code Hp Fit Run;destruct(normal_decl _ _ _ _ _ _ Run) as (n & u & Read & R1 & ->).
destruct(scalar_load_word _ _ _ Read) as (nw & ->).
destruct(seq_done _ _ _ _ R1) as (allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(reserve_compact,entry)=(None,allocated)) in Alloc.
assert(Nlen:has_word entry(strlit "nlen")nw) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(reserved_compact entry allocated hp nw Code Hp Fit Nlen Alloc) as (Buf & Same & Space & Nfit).
destruct(normal_decl _ _ _ _ _ _ R2) as (leaf & last & _ & R3 & ->).
destruct(seq_done _ _ _ _ R3) as (mid & Mark & Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st) in *;set(mark:=p) in * end.
assert(CodeA:code allocated=guest_table) by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc) Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst (read_only_sound _ Qcc.no_reads_sound mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark) CodeA).
assert(Bm:has_word mid(strlit "cbuf")hp).
{ unfold has_word;rewrite(framed_sound(strlit "cbuf") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:has_word mid(strlit "nlen")nw).
{ unfold has_word;rewrite(framed_sound(strlit "nlen") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(framed_sound(strlit "nlen") reserve_compact eq_refl _ _ _ Alloc I);exact Nlen. }
destruct(seq_done _ _ _ _ Pair) as (encoded & Compact & Measure).
pose proof(compact_call_range mid encoded hp nw CodeM Bm Nm Nfit ltac:(pose proof(w2n_lt heap_limit);lia) Compact) as Range.
assert(C:code encoded=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compact)CodeM).
pose proof(f_equal fst(measure_tail_readonly encoded last None C Measure)) as After.
intros a Away;change(memory last a=memory s a);change(memory last=memory encoded) in After;rewrite After,Range.
- rewrite Mem;change(memory allocated a=memory s a);rewrite Same;reflexivity.
- unfold outside_compact_heap in Away;lia.
Qed.
End Qmn.

Module QhJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci Qld QjD Qag Qjh.
Import Qa6 QZ.
Definition child_begin_tail:=match fill_push_tail with Seq _ (Seq _ (Seq _ tail))=>tail|_=>panLang.Skip end.
Definition child_header (parent node:word 64):field_writes:=[(0,parent);(8,node);(16,n2w 0)].
Lemma header_store {F} (s t:state 64 F) key q off e v:
has_word s key q ->eval s e=Some(ValWord v) ->
evaluate(panLang.Store(increment key(n2w off))e,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\
forall a,memory t a=if decide(a=(q+n2w off)%w) then panSem.Word v else memory s a.
Proof.
intros Base Value Run;pose proof(stored_word s t _ e _ v (increment_eval s key q (n2w off) Base) Value Run) as (_ & Cell & Away).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(increment_eval _ _ _ _ Base),Value in Run.
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _);[|discriminate].
injection Run as <-;split;[reflexivity|split;[reflexivity|]];intro a;destruct(decide _) as [->|N];auto.
Qed.
Theorem child_header_installed {F} (s t:state 64 F) q parent node:
has_word s(strlit "cf")q ->has_word s(strlit "top")parent ->has_word s(strlit "child")node ->
evaluate(fill_push_tail,s)=(None,t) ->
exists u,evaluate(child_begin_tail,u)=(None,t) /\ locals u=locals s /\ globals u=globals s /\ code u=code s /\
forall a,memory u a=written_value q(child_header parent node)a(memory s a).
Proof.
intros Cf Top Node Run.
destruct(seq_done _ _ _ _ Run) as (x & A & R1);destruct(seq_done _ _ _ _ R1) as (y & B & R2);
destruct(seq_done _ _ _ _ R2) as (u & D & Tail).
destruct(header_store s x _ q 0 (Var Local(strlit "top")) parent Cf Top A) as (Lx & Gx & Mx).
assert(Cx:has_word x(strlit "cf")q) by(unfold has_word;rewrite Lx;exact Cf).
assert(Nx:has_word x(strlit "child")node) by(unfold has_word;rewrite Lx;exact Node).
destruct(header_store x y _ q 8 (Var Local(strlit "child")) node Cx Nx B) as (Ly & Gy & My).
assert(Cy:has_word y(strlit "cf")q) by(unfold has_word;rewrite Ly,Lx;exact Cf).
destruct(header_store y u _ q 16 (panLang.Const(n2w 0)) (n2w 0) Cy eq_refl D) as (Lu & Gu & Mu).
exists u;split;[exact Tail|split;[congruence|split;[congruence|split]]].
- exact(eq_trans(evaluate_code_invariant _ _ _ _ D)(eq_trans(evaluate_code_invariant _ _ _ _ B)(evaluate_code_invariant _ _ _ _ A))).
-
intro a;rewrite Mu,My,Mx;reflexivity.
Qed.

Import Qmf.


Lemma header_outside q parent node a old:w2n q+48<=dimword 64 ->(w2n a<w2n q \/w2n q+48<=w2n a) ->
written_value q(child_header parent node)a old=old.
Proof.
intros Room Away;cbn [child_header written_value];repeat match goal with |-context[decide ?p]=>destruct(decide p) as [Eq|?];[subst a;rewrite frame_slot_offset in Away by lia;lia|] end;reflexivity.
Qed.
Lemma begin_lookup_fields:FLOOKUP guest_table(strlit "_node_rlp_begin")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_begin,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End QhJ.

Module QmI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Lemma surviving_scalar {F} (s t:state 64 F) p key w:
shape_checked p=true ->has_word s key w ->evaluate(p,s)=(None,t) ->exists v,has_word t key v.
Proof.
intros Q W Run;pose proof(shape_checked_sound key p Q s t None Run I) as Shape;unfold slot_shape in Shape;rewrite W in Shape.
destruct(FLOOKUP(locals t) key) as [[[v]| |]|] eqn:V;try discriminate Shape;exists v;exact V.
Qed.
Lemma begin_scalar_writes {F} (s t:state 64 F) fr buf len pay ret:
has_word s(strlit "fr")fr ->has_word s(strlit "cbuf")buf ->has_word s(strlit "clen")len ->has_word s payload_key pay ->
evaluate(begin_stores,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E;destruct(return_after_store _ _ _ _ _ _ E) as (u & A & E1).
destruct(return_after_store _ _ _ _ _ _ E1) as (v & B & E2).
destruct(return_after_store _ _ _ _ _ _ E2) as (z & D & Ret).
pose proof(return_zero_state _ _ _ Ret) as ->.
destruct(header_store s u _ fr 24 (Var Local(strlit "cbuf")) buf Fr Buf A) as (Lu & Gu & Mu).
assert(FrU:has_word u(strlit "fr")fr) by(unfold has_word;rewrite Lu;exact Fr).
assert(L:has_word u(strlit "clen")len) by(unfold has_word;rewrite Lu;exact Len).
destruct(header_store u v _ fr 32 (Var Local(strlit "clen")) len FrU L B) as (Lv & Gv & Mv).
assert(FrV:has_word v(strlit "fr")fr) by(unfold has_word;rewrite Lv;exact FrU).
assert(P:has_word v payload_key pay) by(unfold has_word;rewrite Lv,Lu;exact Pay).
destruct(header_store v z _ fr 40 (Var Local payload_key) pay FrV P D) as (_ & Gz & Mz).
split;[change(globals z=globals s);congruence|intros a N1 N2 N3;change(memory z a=memory s a);rewrite Mz,Mv,Mu;repeat destruct(decide _);congruence].
Qed.
Theorem begin_preserves_separated {F} (s t:state 64 F) hp fr ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "fr")fr ->evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
forall a,outside_compact_heap hp a ->a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr E;destruct(returned_decl _ _ _ _ _ _ _ E) as (tag & u & Read & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A) as (x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C) as (cl & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;set(choose:=p) in *;
destruct(seq_return_after choose _ _ _ _ (fun a b v R=>ordinary_or_raise_sound choose eq_refl a b (Some(panSem.Return v)) R) Run) as (mid & Prepare & Stores) end.
assert(Initial:has_word entry(strlit "cbuf")(n2w 0) /\has_word entry(strlit "clen")(n2w 0) /\has_word entry payload_key(n2w 0)).
{ unfold entry,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Initial as (Buf & Len & Pay).
destruct(surviving_scalar entry mid choose _ _ eq_refl Buf Prepare) as (b & Wb);
destruct(surviving_scalar entry mid choose _ _ eq_refl Len Prepare) as (l & Wl);
destruct(surviving_scalar entry mid choose _ _ eq_refl Pay Prepare) as (p & Wp).
assert(Fm:has_word mid(strlit "fr")fr).
{ unfold has_word;rewrite(framed_sound(strlit "fr") choose eq_refl _ _ _ Prepare I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
destruct(begin_scalar_writes mid last fr b l p _ Fm Wb Wl Wp Stores) as [_ Writes].
intros a Away N1 N2 N3;change(memory last a=memory s a);rewrite Writes by assumption.
destruct(if_or_skip _ _ entry mid Prepare) as [(w & _ & _ & Exec)| ->];[exact(prepared_key_footprint entry mid hp M Hp Fit Exec a Away)|reflexivity].
Qed.
End QmI.

Module Ql8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Theorem initialized_child_links {F} (s t:state 64 F) q parent node hp:
code s=guest_table ->has_word s(strlit "cf")q ->has_word s(strlit "top")parent ->has_word s(strlit "child")node ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit -> w2n heap_limit<=w2n q ->w2n q+48<=dimword 64 ->
evaluate(fill_push_tail,s)=(None,t) ->
has_word t(strlit "top")q /\
memory t q=panSem.Word parent /\memory t(q+n2w 8)%w=panSem.Word node /\
forall a,outside_compact_heap hp a ->w2n a<w2n q \/w2n q+48<=w2n a ->memory t a=memory s a.
Proof.
intros C Cf Top Node Hp Bounded High Fit E;destruct(child_header_installed s t q parent node Cf Top Node E) as (u & Tail & Lu & Gu & Cu & Mu).
destruct(seq_done _ _ _ _ Tail) as (v & Call & Assign).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & p & ls & sh & ret & z & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "cf");Var Local(strlit "child")]=Some vs) in Args;
cbn [extra.OPT_MMAP eval] in Args;rewrite Lu,Cf,Node in Args;injection Args as <-.
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord q;ValWord node]=Some(p,(ls,sh))) in Look.
unfold lookup_code in Look;rewrite Cu,C,begin_lookup_fields in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Fr:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu;exact Hp).
pose proof(begin_preserves_separated entry z hp q ret (eq_trans Cu C) H Bounded (proj1 Fr) Run) as Rest.
destruct(assignment_state _ _ _ _ Assign) as (value & Val & ->).
change(FLOOKUP(locals u)(strlit "cf")=Some value) in Val;rewrite Lu,Cf in Val;injection Val as <-.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Cells:forall off,off=0 \/off=8 ->memory z(q+n2w off)%w=written_value q(child_header parent node)(q+n2w off)%w(memory s(q+n2w off)%w)).
{ intros off Alt;rewrite Rest;try (unfold outside_compact_heap;right;rewrite frame_slot_offset by lia;lia);try (intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia);apply Mu. }
assert(Valid:List.Forall(fun iw:N*word 64=>fst iw<dimword 64)(child_header parent node)) by repeat constructor.
split;[specialize(Cells 0 (or_introl eq_refl));rewrite read_written_offset in Cells by (exact Valid || (vm_compute;reflexivity));rewrite(proj1 WORD_ADD_0) in Cells;exact Cells|split].
- specialize(Cells 8 (or_intror eq_refl));rewrite read_written_offset in Cells by (exact Valid || (vm_compute;reflexivity));exact Cells.
- intros a Outside Away;change(memory z a=memory s a);rewrite Rest;try exact Outside;try (intro Eq;subst a;rewrite frame_slot_offset in Away by lia;lia);change(memory u a=memory s a);rewrite Mu;apply header_outside;assumption.
Qed.

Import Qeh.
End Ql8.

Module Qj0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Parameters.
Import Qeh.
Fixpoint packed_rlp_links (m:word 64->word_lab 64) low (frames:list(word 64)):Prop:=match frames with
|[]=>low<=scratchEnd
|q::rest=>low<=w2n q /\q<>n2w 0 /\m q=panSem.Word(parent_of rest) /\packed_rlp_links m(w2n q+48)rest end.
Lemma packed_rlp_space m low frames:packed_rlp_links m low frames ->low+48*N.of_nat(List.length frames)<=scratchEnd.
Proof.
revert low;induction frames as [|q rest IH];intros low Links;[change(low+0<=scratchEnd);rewrite N.add_0_r;exact Links|].
destruct Links as (Base & _ & _ & Tail);specialize(IH _ Tail);cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition walk_slots sp:=(sp-scratchStart)/48.
Definition walk_rank (sp:word 64) (frames:list(word 64)):=1+2*walk_slots(w2n sp)+N.of_nat(List.length frames).
Definition scratch_walk_limit:=1+2*walk_slots scratchEnd.


Definition packed_walk {F} (s:state 64 F) sp frames:=
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s top_key(parent_of frames) /\packed_rlp_links(memory s)(w2n sp)frames.
Lemma packed_walk_rank {F} (s:state 64 F) sp frames:packed_walk s sp frames ->0<walk_rank sp frames<=scratch_walk_limit.
Proof.
intros(_ & Low & _ & Chain);pose proof(packed_rlp_space _ _ _ Chain);unfold walk_rank,scratch_walk_limit,walk_slots;lia.
Qed.
Definition push_or_pop (sp next:word 64)(before after:list(word 64)):Prop:=
(exists q,after=q::before /\w2n next+48<=w2n sp) \/
(exists q,before=q::after /\w2n next<=w2n sp).
Lemma walk_move_decreases sp next before after:scratchStart<=w2n next ->
push_or_pop sp next before after -> walk_rank next after<walk_rank sp before.
Proof.
intros Low [(q & -> & Drop)|(q & -> & Drop)];unfold walk_rank,walk_slots;cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition scratch_walk_sites {F} root (start:state 64 F):=
(forall s,reached root start (While stack_guard rlp_walk) s ->mapped s ->exists sp frames,packed_walk s sp frames) /\
(forall s t sp frames,reached root start (While stack_guard rlp_walk) s ->mapped s ->
packed_walk s sp frames ->trie_loop_on stack_guard s ->clock s<>0 ->evaluate(rlp_walk,dec_clock s)=(None,t) ->
trie_loop_on stack_guard t ->exists next after,packed_walk t next after /\push_or_pop sp next frames after).
Theorem scratch_walk_work {F} root (start:state 64 F):scratch_walk_sites root start ->
reached_budget root start (While stack_guard rlp_walk)
(4+(4+segment_price rlp_walk fill_step_ticks)*scratch_walk_limit).
Proof.
intros (Entry & Step) s r t k Site M Run Good Work;destruct(Entry s Site M) as (sp & frames & Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While stack_guard rlp_walk)st /\mapped st /\
((~trie_loop_on stack_guard st /\j=0) \/exists ptr chain,packed_walk st ptr chain /\j=walk_rank ptr chain)).
eapply N.le_trans with (m:=4+(4+segment_price rlp_walk fill_step_ticks)*walk_rank sp frames);
[|pose proof(packed_walk_rank _ _ _ Layout);nia].
eapply(ranked_fine_work statement_steps stack_guard rlp_walk inv (segment_price rlp_walk fill_step_ticks));
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u (Here & Map & View) Guard NZ Clock Body NT.
assert(On:trie_loop_on stack_guard st) by(exists w;auto).
destruct View as [(Off & _)|(ptr & chain & Stack & ->)];[contradiction|].
split;[intros h H;exact(fill_fine_row (dec_clock st) res u h Map Body NT H)|].
pose proof(packed_walk_rank _ _ _ Stack) as B;destruct res as [exit|];[destruct exit|];try lia.
- exfalso;exact(row_free_sound rlp_walk eq_refl F _ _ Body).
- assert(Next:reached root start(While stack_guard rlp_walk)u) by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(mapped_preserved _ _ _ _ Body Map) as Mu;destruct(classical_dec(trie_loop_on stack_guard u)) as [Active|Off].
+ destruct(Step st u ptr chain Here Map Stack On ltac:(lia) Body Active) as (next & after & Packed & Move).
exists(walk_rank next after);split;[apply walk_move_decreases;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+ exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
End Qj0.

Module Qmo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Example push_tail_global:call_global_check (strlit "scratch_ptr")(preserves_key (strlit "scratch_ptr") 16) fill_push_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma packed_link_frame m m' frames low lower:lower<=low ->
packed_rlp_links m low frames ->(forall a,low<=w2n a ->m' a=m a) ->
packed_rlp_links m' lower frames.
Proof.
revert low lower;induction frames as [|p rest IH];intros low lower Le Chain Same.
- cbn [packed_rlp_links] in *;lia.
- destruct Chain as (Base & NZ & Link & More);cbn [packed_rlp_links];split;[lia|split;[exact NZ|split;[rewrite Same by lia;exact Link|]]].
apply(IH (w2n p+48));[lia|exact More|intros;apply Same;lia].
Qed.
Theorem packed_child_push {F} (s t:state 64 F) sp fp hp node frames:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
has_word s top_key (parent_of frames) ->packed_rlp_links(memory s)(w2n sp) frames ->
has_word s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n fp ->
evaluate(fill_push_arm,s)=(None,t) ->
exists q,w2n fp<=w2n q /\ w2n q+48<=w2n sp /\ has_word t top_key q /\
packed_walk t q (q::frames) /\
memory t(q+n2w 8)%w=panSem.Word node /\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros C Sp Fp Range Top Stack Child Hp Fit Ordered Run;rewrite fill_push_code in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply(scratch_sized_return (n2w 48) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 48)sp) in *;specialize(Room(proj2 Range));change(w2n q+48<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(strlit "cf")q /\has_word entry top_key (parent_of frames) /\has_word entry(strlit "child")node).
{ unfold entry,top_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(M:memory entry=memory s) by exact Mem.
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }
destruct(initialized_child_links entry u q (parent_of frames) node hp (eq_trans Cz C) (proj1 Q) (proj1(proj2 Q))(proj2(proj2 Q)) H Fit ltac:(lia) ltac:(pose proof(w2n_lt sp);lia) Fill)
as (New & Link & Node & Away).
assert(Outside:forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Away;[rewrite M;reflexivity|unfold outside_compact_heap;lia|lia]. }
exists q;split;[exact Above|split;[exact Room|split;[apply leave_word;[discriminate|exact New]|]]].
split;[|exact(conj Node Outside)].
assert(G:FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals entry)(strlit "scratch_ptr")) by(exact(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 16) fill_push_tail push_tail_global entry u _ (eq_trans Cz C) Fill)).
unfold packed_walk;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[change scratchStart with 2952790016;change(w2n heap_limit) with 2952790016 in Ordered;lia|].
split;[apply leave_word;[discriminate|exact New]|].
change(packed_rlp_links(memory u)(w2n q)(q::frames));split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0) in Above;lia|split;[exact Link|]]].
apply(packed_link_frame (memory s) (memory u) frames (w2n sp) (w2n q+48) Room Stack);intros;apply Outside;auto.
Qed.
End Qmo.

Module QblG.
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
Import QpL.
Inductive key_fact:=Unknown | Bytes | Nibbles | InsertEntry.
Definition for_callee (f:funname):=if bool_decide(f=strlit "mpt_set") then Bytes
else if bool_decide(f=strlit "_mpt_insert_node") then InsertEntry else Unknown.
Definition nibble_args:list(exp 64):=map (fun k=>Var Local(strlit k)) ["m";"key";"klen"].
Definition same_arg (e wanted:exp 64):=match e,wanted with
|Var Local a,Var Local b=>bool_decide(a=b)
|RField i(Var Local a),RField j(Var Local b)=>N.eqb i j && bool_decide(a=b)
|Const a,Const b=>bool_decide(a=b)
|_,_=>false end.
Fixpoint same_args es xs:=match es,xs with
|[],[]=>true|e::tail,x::rest=>same_arg e x && same_args tail rest|_,_=>false end.
Lemma same_arg_sound e x:same_arg e x=true ->e=x.
Proof.
destruct e,x;cbn [same_arg];try discriminate;
repeat match goal with |- context[match ?z with _=>_ end]=>destruct z;try discriminate end;
intros H;first [apply bool_decide_spec in H;congruence|
apply andb_true_iff in H as [A B];apply N.eqb_eq in A;apply bool_decide_spec in B;congruence].
Qed.
Lemma same_args_sound es xs:same_args es xs=true ->es=xs.
Proof. revert xs;induction es;intros [|x xs];cbn;try discriminate;auto.
intro H;apply andb_true_iff in H as [A B];rewrite(same_arg_sound _ _ A),(IHes _ B);reflexivity. Qed.
Definition after_binding tag k f (args:list(exp 64)):=match tag with
|Bytes=>if bool_decide(k=strlit "nk") && bool_decide(f=strlit "mpt_nibble_key") &&
same_args args nibble_args then Nibbles else Unknown
|_=>Unknown end.
Definition after_decl tag k:=match tag with Nibbles=>if bool_decide(k=strlit "nk") then Unknown else Nibbles|_=>Unknown end.
Definition insertion_signature (p:prog 64):=match p with Dec a _ _ (Dec b _ _ (Dec c _ _ (Seq(While _ _) _)))=>
bool_decide(a=strlit "result") && bool_decide(b=strlit "slot") && bool_decide(c=strlit "go")|_=>false end.
Definition allow_insert tag f args:=if bool_decide(f=strlit "_mpt_insert_node") then
match tag with Nibbles=>same_args args set_insert_args|_=>false end else true.
Fixpoint check_keys tag (p:prog 64):bool:=
(if insertion_signature p then match tag with InsertEntry=>true|_=>false end else true) &&
match p with
|Seq a b=>check_keys tag a && check_keys Unknown b
|If _ a b=>check_keys tag a && check_keys tag b
|While _ b=>check_keys Unknown b
|Dec k _ _ b=>check_keys(after_decl tag k)b
|DecCall k _ f args b=> match for_callee f with Unknown=>check_keys(after_binding tag k f args)b|_=>false end
|Call (Some(_,Some(_,(_,h)))) f args=>allow_insert tag f args && check_keys Unknown h
|Call _ f args=>allow_insert tag f args
|_=>true end.
Definition key_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=check_keys(for_callee(fst d))(fst(snd(snd d))).
Example guest_keys_checked:forallb key_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_marked:insertion_signature(function_body guestFn__mpt_insert_node)=true.
Proof. reflexivity. Qed.
End QblG.

Module QbUb.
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
Definition setter_args_ok known (f:funname) (args:list(exp 64)):bool:=
if bool_decide(f=strlit "mpt_set") then match args with
|[_;_;Const n;_;_]=> w2n n<=?32
|[_;_;Var Local k;_;_]=>known && bool_decide(k=strlit "klen")
|_=>false end else true.
Definition binds_short k f:=bool_decide(k=strlit "klen") && bool_decide(f=strlit "rlp_encode_word").
Fixpoint short_setters (known:bool) (p:prog 64):bool:=
match p with
|Seq a b=>short_setters known a && short_setters false b
|If _ a b=>short_setters known a && short_setters known b
|While _ b|Dec _ _ _ b=>short_setters false b
|DecCall k _ f args b=>setter_args_ok known f args && short_setters (binds_short k f) b
|Call (Some(_,Some(_,(_,h)))) f args=>setter_args_ok known f args && short_setters false h
|Call _ f args=>setter_args_ok known f args
|_=>true end.
Definition short_setter_entry (d:funname*(list(varname*shape)*(prog 64*shape))) :=short_setters false (fst(snd(snd d))).
Example all_setter_sites_checked:forallb short_setter_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_setter_body f ps b sh:FLOOKUP guest_table f=Some(ps,(b,sh)) ->short_setters false b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,sh)) ->short_setters false b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_setter_sites_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
End QbUb.

Module QbUc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaM Qat Qaq.
Open Scope N_scope.
Local Opaque evaluate.
Definition nibble_length_result (length:word 64) (ret:panSem.v 64):=exists ptr w,
ret=panSem.RStruct[ptr;ValWord w] /\ (w=n2w 64 \/ w=(n2w 2*length)%w).
Definition nibble_returns {F} (p:prog 64):=forall (s t:state 64 F) len ret,
has_word s(strlit "klen")len ->evaluate(p,s)=(Some(panSem.Return ret),t) ->nibble_length_result len ret.
Lemma nibble_seq {F} a b:framed(strlit "klen")a=true ->@nibble_returns F a ->@nibble_returns F b ->@nibble_returns F (Seq a b).
Proof.
intros Frame A B s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s)) as [[r|]u] eqn:R;[injection E as -> ->;eapply A;eassumption|].
eapply B;[unfold has_word;rewrite(framed_sound _ _ Frame s u None R I);exact Len|exact E].
Qed.
Lemma nibble_if {F} g a b:@nibble_returns F a ->@nibble_returns F b ->@nibble_returns F (If g a b).
Proof.
intros A B s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate;destruct(negb _) in E;[eapply A|eapply B];eassumption.
Qed.
Lemma nibble_alloc {F} name sh f es p:strlit "klen"<>name ->@nibble_returns F p ->@nibble_returns F (DecCall name sh f es p).
Proof.
intros D P s t len ret Len E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & rv & u & last & _ & _ & _ & Tail & _).
eapply P;[|exact Tail];unfold has_word;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Len.
Qed.
Lemma nibble_no_return {F} p:frame_statement p=true ->@nibble_returns F p.
Proof. intros C s t len ret _ E;exact(False_rect _ (frame_statement_exit p C s t ret E)). Qed.
Theorem mpt_nibble_key_length {F}:@nibble_returns F (function_body guestFn_mpt_nibble_key).
Proof.
cbn [function_body guestFn_mpt_nibble_key body].
repeat first [apply nibble_seq;[reflexivity| |]|apply nibble_if|apply nibble_alloc;[discriminate|]|solve[apply nibble_no_return;reflexivity]].
all:intros s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;
try discriminate E;try rewrite Len in E;destruct(FLOOKUP _ _) as [ptr|] eqn:P in E;try discriminate;
cbn [option.OPTION_BIND ValWord andb list.EVERY forallb List.map pan_op option_map] in E.
all:destruct(_<=?_) in E;try discriminate E;injection E as <- _.
all: eexists;eexists;split;[reflexivity|].
- left;reflexivity.
- right;reflexivity.
Qed.
Corollary short_key_nibbles {F} (s t:state 64 F) len ret:
has_word s(strlit "klen")len ->w2n len<=32 ->
evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->
exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ w2n w<=64.
Proof.
intros L Size E;destruct(mpt_nibble_key_length s t len ret L E) as (ptr & w & R & [->| ->]);
eexists;eexists;split;[exact R| |exact R|];[reflexivity|].
replace (n2w 2*len)%w with (n2w(2*w2n len):word 64) by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small;[lia|change(2*w2n len<18446744073709551616);lia].
Qed.
End QbUc.

Module QcJE.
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
Import QbUb.
Definition known_short {F} (s:state 64 F) known:=known=true ->exists w,has_word s(strlit "klen")w /\w2n w<=32.
Definition setter_site_fact {F} p (s:state 64 F):=exists known,short_setters known p=true /\known_short s known.
Lemma unknown_short {F} (s:state 64 F):known_short s false.
Proof. discriminate. Qed.
Definition encoder_fact {F} :=forall (s t:state 64 F) args b ls sh v,
code s=guest_table ->entry_call s(strlit "rlp_encode_word")args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<=32.
Local Opaque guest_table evaluate.
Lemma checked_called_setters {F} (s:state 64 F) f es b ls sh:
code s=guest_table ->entry_call s f es b ls sh ->short_setters false b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate].
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok end;[|discriminate].
injection Look as <- _ _;exact(checked_setter_body _ _ _ _ D).
Qed.
Lemma setter_site_child {F} p (s:state 64 F) q u:@encoder_fact F ->
code s=guest_table ->child_run p s q u ->setter_site_fact p s ->setter_site_fact q u.
Proof.
intros Enc C Step (known & Syntax & Bound);destruct Step;cbn [short_setters] in Syntax.
- exists false;auto using unknown_short.
- exists known;apply andb_true_iff in Syntax;tauto.
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply unknown_short].
- exists known;destruct(negb _);apply andb_true_iff in Syntax;tauto.
- exists false;split;[eapply checked_called_setters;eassumption|apply unknown_short].
- exists false;split;[eapply checked_called_setters;eassumption|apply unknown_short].
- exists false;auto using unknown_short.
- exists false;split;[exact Syntax|apply unknown_short].
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply unknown_short].
- exists(binds_short key f);apply andb_true_iff in Syntax;split;[tauto|].
unfold known_short,binds_short;intro Mark;apply andb_true_iff in Mark as [K Fn];apply bool_decide_spec in K,Fn;subst key f.
destruct(Enc s u args body ls rt val C H H0) as (w & -> & Small).
exists w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Small].
Qed.
Theorem setter_site_reached {F} root (start:state 64 F) p s:
@encoder_fact F ->code start=guest_table ->short_setters false root=true ->
reached root start p s ->setter_site_fact p s.
Proof.
intros Enc C Entry R;induction R;[exists false;auto using unknown_short|].
exact(setter_site_child _ _ _ _ Enc (path_code _ _ C _ _ R) H IHR).
Qed.
End QcJE.

Module Qc7v.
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
Import QbUb.
Import QcJE QaAf.
Local Opaque guest_table.
Lemma setter_arg_length {F} known (s:state 64 F) args vs:
known_short s known ->setter_args_ok known(strlit "mpt_set")args=true ->
OPT_MMAP(eval s)args=Some vs ->
exists a b w d e,vs=[a;b;ValWord w;d;e] /\w2n w<=32.
Proof.
intros Known OK Args;destruct args as [|a [|b [|l [|d [|e tail]]]]];try discriminate OK;try solve[destruct l;try destruct v;discriminate OK].
destruct tail;[|destruct l;try destruct v;discriminate OK].
assert(Len:exists w,eval s l=Some(ValWord w) /\ w2n w<=32).
{ destruct l;cbn [setter_args_ok] in OK;try discriminate OK.
- eexists;split;[reflexivity|apply N.leb_le;exact OK ].
- destruct v;[|discriminate OK];change(known && bool_decide(m=strlit "klen")=true) in OK.
apply andb_true_iff in OK as [K Eq];apply bool_decide_spec in Eq;subst m;exact(Known K). }
destruct Len as (w & V & Small);cbn [OPT_MMAP] in Args;rewrite V in Args.
destruct(eval s a), (eval s b), (eval s d), (eval s e);try discriminate Args.
injection Args as <-;repeat eexists;exact Small.
Qed.
Theorem setter_parameters {F} known (s:state 64 F) args pc ls sh:
known_short s known ->setter_args_ok known(strlit "mpt_set")args=true ->code s=guest_table ->
entry_call s(strlit "mpt_set")args pc ls sh ->
exists w,has_word(set_locals ls(dec_clock s))(strlit "klen")w /\w2n w<=32.
Proof.
intros K Ok C (vs & Args & Look & _);destruct(setter_arg_length known s args vs K Ok Args) as (a & b & w & d & e & -> & Small).
unfold lookup_code in Look;rewrite C,declmpt_set in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh;exists w;split;[|exact Small].
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qc7v.

Module Qc7w.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qes QwZ QacK Qc9 Qat QaA QaM QU QT QN Qau QaB.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition short_encoding (ret:panSem.v 64):=exists size,ret=ValWord(n2w size) /\ 1<=size<=9.
Lemma short_guard_result {F} g a b tail (s t:state 64 F) ret:
evaluate(Seq(If g (Seq(StoreByte a b)(panLang.Return(Const(n2w 1)))) Skip)tail,s)=(Some(panSem.Return ret),t) ->
short_encoding ret \/ evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn Skip) in E;auto].
destruct(evaluate(Seq _ _,s)) as [[r|]u] eqn:R.
- injection E as -> ->;destruct(after_byte_store _ _ _ _ _ _ R) as (z & _ & End).
left;exists 1;split;[exact(proj1(encoding_return z _ (Const(n2w 1)) _ _ eq_refl End))|lia].
- rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(StoreByte a b,s)) as [[r|]z];[discriminate|rewrite evaluate_eqn in R;discriminate].
Qed.
Theorem encoded_index_size {F} (s t:state 64 F) ret:code s=guest_table ->
evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->short_encoding ret.
Proof.
intros C E;destruct(short_guard_result _ _ _ _ _ _ _ E) as [Done|Tail];[exact Done|].
destruct(short_guard_result _ _ _ _ _ _ _ Tail) as [Done|Long];[exact Done|].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Long) as (vs & pc & ls & sh & rv & mid & last & Args & Look & Run & Rest & _).
cbn [OPT_MMAP eval] in Args;destruct(FLOOKUP(locals s)(strlit "w")) as [v|];[injection Args as <-|discriminate].
assert(D:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok eqn:Accept in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh.
apply Bool.andb_true_iff in Accept as [_ Types];apply bool_decide_spec in Types;inversion Types as [|? ? ? ? Shape Other];subst.
destruct v as [[w]| |];try discriminate Shape.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")w) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_be_length_result entry mid w rv V Run) as (n & -> & Bound).
destruct(after_byte_store _ _ _ _ _ _ Rest) as (u & Byte & More).
destruct(returning_sequence (put_be_field (strlit "w")) word_result u last ret eq_refl More) as (z & Call & End).
assert(Nz:has_word z(strlit "ll")(n2w n)).
{ unfold has_word;rewrite(framed_sound (strlit "ll") (put_be_field(strlit "w")) eq_refl u z None Call I),(store_byte_locals _ _ _ _ Byte).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Rv:eval z (Op asm.Add [Const(n2w 1);Var Local(strlit "ll")])=Some(ValWord(n2w(1+n)))).
{ cbn [eval OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[exact(proj1(encoding_return _ _ _ _ _ Rv End))|lia].
Qed.
End Qc7w.

Module Qb7y.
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
Import QbUb.
Import lemmas.
Import QG QbUb QcJE Qc7v Qc7w QwZ.
Local Opaque guest_table evaluate.
Theorem index_encoder_fact {F}:@encoder_fact F.
Proof.
intros s t args b ls sh v C (vs & _ & Look & _) E.
assert(D:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B _ _;subst b;destruct(encoded_index_size (set_locals ls(dec_clock s)) t v C E) as (n & -> & Small).
exists(n2w n);split;[reflexivity|];rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
Theorem installed_setter_arguments {F} (start s:state 64 F) kind args b ls sh:
code start=guest_table ->reached QG.entry_call start (Call kind(strlit "mpt_set")args)s ->
QJ.entry_call s(strlit "mpt_set")args b ls sh ->
exists n,has_word(set_locals ls(dec_clock s))(strlit "klen")n /\w2n n<=32.
Proof.
intros C Site Args;destruct(setter_site_reached QG.entry_call start _ s index_encoder_fact C eq_refl Site) as (known & Q & K).
eapply (setter_parameters known s args b ls sh K);[|exact(path_code _ _ C _ _ Site)|exact Args].
destruct kind as [[dst [[tag [key h]]|]]|];cbn [short_setters] in Q;try exact Q;apply andb_true_iff in Q;tauto.
Qed.
End Qb7y.

Module Qbuq.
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
Import QbUb.
Import QblG QpL QbUc.
Definition key_holds {F} tag (s:state 64 F):Prop:=match tag with
|Unknown=>True|Bytes=>exists w,has_word s(strlit "klen")w /\w2n w<=32
|Nibbles=>exists ptr n,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) /\w2n n<=64
|InsertEntry=>exists n,has_word s(strlit "klen")n /\has_word s(strlit "level")(n2w 0) /\w2n n<=64 end.
Local Opaque guest_table evaluate.
Lemma checked_nibble_binding {F} (s u:state 64 F) tag key f args b ls sh v:
code s=guest_table ->key_holds tag s ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
key_holds (after_binding tag key f args)(set_var key v(set_locals(locals s)u)).
Proof.
intros C K (vs & Args & Look & _) E;destruct tag;cbn [after_binding];try exact I.
destruct(_ && _)%bool eqn:Check;[|exact I].
apply andb_true_iff in Check as [Mark As];apply andb_true_iff in Mark as [Key Fn].
apply bool_decide_spec in Key,Fn;apply same_args_sound in As;subst key f args.
destruct K as (len & L & Small);cbn [nibble_args List.map OPT_MMAP eval] in Args;rewrite L in Args.
destruct(FLOOKUP(locals s)(strlit "m")) as [m|],(FLOOKUP(locals s)(strlit "key")) as [k|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],
(function_body guestFn_mpt_nibble_key,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B Ls Sh;subst b ls sh.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:has_word entry(strlit "klen")len) by(unfold entry,has_word;cbn [locals set_locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_key_nibbles entry u len v B Small E) as (ptr & n & -> & Bound).
exists ptr,n;split;[cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma declared_key_holds {F} (s:state 64 F) tag key val:key_holds tag s ->
key_holds(after_decl tag key)(set_var key val s).
Proof.
destruct tag;cbn [after_decl];try exact(fun _=>I).
intros (ptr & n & P & B);destruct(bool_decide _) eqn:K;[exact I|].
exists ptr,n;split;[|exact B];cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|Ne];[subst key;assert(T:bool_decide(strlit "nk"=strlit "nk")=true) by(apply bool_decide_spec;reflexivity);congruence|exact P].
Qed.
End Qbuq.
