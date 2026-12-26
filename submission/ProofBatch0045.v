From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0006 ProofBatch0014 ProofBatch0012 ProofBatch0013 ProofBatch0039 ProofBatch0040 ProofBatch0024 ProofBatch0015 ProofBatch0022 ProofBatch0037 ProofBatch0011 ProofBatch0044 ProofBatch0029 ProofBatch0018 ProofBatch0023 ProofBatch0038 ProofBatch0003 ProofBatch0001 ProofBatch0026 ProofBatch0033 ProofBatch0007 ProofBatch0028 ProofBatch0025 ProofBatch0009 ProofBatch0036 ProofBatch0030 ProofBatch0016 ProofBatch0034 ProofBatch0019 ProofBatch0035 ProofBatch0043 ProofBatch0041 ProofBatch0008 ProofBatch0031 ProofBatch0042 ProofBatch0010 ProofBatch0032 ProofBatch0017 ProofBatch0020 ProofBatch0021 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.

Module Qz900.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qzf Qzd Qzb Qz96 Qzb0 Qzc0 Qz8a Qz1d1 Qzd6 Qz9d Qz1d5 Qz9c Qz197 Qz8e Qz1ba Qzc4 Qz605 Qz618.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz65b Qz690 Qz603 Qz6bb Qz6ba.
Import Qz99 Qzc7 Qz312.
Import Qz692 Qz60b Qz8b Qz18 Qz608.
Import Qz602 Qz6bc Qz696 Qz1d0 Qz1e3.
Import Qz6bd Qz2c1 Qz505 Qz163 Qza1 Qz1e.
Import Qz8f9 Qz8fd Qz1a0 Qz9b Qz6b2 Qz614 Qz3ab Qz606 Qz15.
Import lemmas.
Import Qz8fe.
Import Qz8ff Qz250.
Lemma payload_setup_store a e p:payload_stage_result [] p ->payload_stage_result [](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap _ E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run);destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached Qz15.entry_call start p u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
exact(Inner F start u t hp hash scratch pl base len out Ms (mapped_preserved _ _ _ _ Put M) R ltac:(unfold heap_ptr_at;rewrite Gl;exact H)
Hi Low Room ltac:(rewrite Gl;exact Sc) Fit (T _ _ P)(T _ _ Base)(T _ _ L) Cap ltac:(intros k Bad;contradiction) Run).
Qed.
Definition payload_body:=function_body guestFn_decode_payload.
Definition payload_entry_guard:=match payload_body with Seq g _=>g|_=>panLang.Skip end.
Definition payload_alloc_stage:=match payload_body with Seq _ q=>q|_=>panLang.Skip end.
Definition payload_record_setup:=match payload_alloc_stage with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma installed_record_setup:payload_stage_result [] payload_record_setup.
Proof. apply payload_setup_store,payload_setup_store,bound_offset_decls. Qed.
Theorem installed_payload_hash_layout {F}(start s t:state 64 F) hp hash scratch base len out:
mapped start ->mapped s ->reached Qz15.entry_call start payload_body s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(payload_body,s)=(Some(panSem.Return out),t) ->decoder_hash_result t hp hash out.
Proof.
intros Ms M Site H Hi Low Sc Fit P L Cap E.
destruct(returning_sequence payload_entry_guard payload_alloc_stage _ _ _ eq_refl E) as(u & Guard & Alloc).
destruct(passed_ssz_guard_state s u _ (n2w 50)(proj1 M) Guard) as(_ & ->).
assert(R:reached Qz15.entry_call start payload_alloc_stage s) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz1d0.entry_call s (strlit "alloc")[panLang.Const(n2w 136)] pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(returned_bind_has_clock _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 136) val (proj1 M) eq_refl Call) as(ptr & Hp & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s ptr) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=heap_next hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached Qz15.entry_call start payload_record_setup b) by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top)) by exact Gl.
apply(installed_record_setup F start b last top hash scratch hp base len out Ms (mapped_preserved _ _ _ _ Call M) Rb);
[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End Qz900.

Module Qz901.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qzf Qzd Qzb Qz96 Qzb0 Qzc0 Qz8a Qz1d1 Qzd6 Qz9d Qz1d5 Qz9c Qz197 Qz8e Qz1ba Qzc4 Qz605 Qz618.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz65b Qz690 Qz603 Qz6bb Qz6ba.
Import Qz99 Qzc7 Qz312.
Import Qz692 Qz60b Qz8b Qz18 Qz608.
Import Qz602 Qz6bc Qz696 Qz1d0 Qz1e3.
Import Qz6bd Qz2c1 Qz505 Qz163 Qza1 Qz1e.
Import Qz8f9 Qz8fd Qz1a0 Qz9b Qz6b2 Qz614 Qz3ab Qz606 Qz15.
Import lemmas.
Import Qz8fe.
Import Qz8ff Qz250.
Import Qz900 Qz6a7.
Lemma transport_payload_hash_inputs mem mem' pl hp hp' scratch scratch':
payload_hash_inputs mem pl hp scratch ->w2n hp<=w2n hp' ->w2n scratch'<=w2n scratch ->
(forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n hp ->mem' a=mem a) ->
payload_hash_inputs mem' pl hp' scratch'.
Proof.
intros (Low & Room & X & W & B & arr & n & A & Nw & Small & Sep & Span & Sizes) H S Frame.
assert(Field:forall off,off+8<=136 ->mem'(pl+n2w off)%w=mem(pl+n2w off)%w).
{ intros off F;apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Count:forall off,off+8<=136 ->payload_count_at mem pl off ->payload_count_at mem' pl off).
{ intros off Bound (x & Xb & Xv);exists x;rewrite Field by exact Bound;auto. }
split;[lia|];split;[lia|];split;[apply(Count 24);[lia|exact X]|];split;[apply(Count 56);[lia|exact W]|];split;[apply(Count 72);[lia|exact B]|].
exists arr,n;rewrite !Field by lia;split;[exact A|];split;[exact Nw|];split;[exact Small|];split;[intros P;specialize(Sep P);lia|];split;[lia|].
intros j J;destruct(Sizes j J) as(bytes & Cap & Cell);exists bytes;split;[exact Cap|rewrite Frame;[exact Cell| |]];
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
Definition before_payload(pl:word 64):word 64:=n2w(w2n pl-32).
Lemma before_payload_end pl:32<=w2n pl ->w2n(before_payload pl)+32=w2n pl.
Proof. intros Low;unfold before_payload;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt pl);lia);lia. Qed.
End Qz901.

Module Qz902.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qzf Qzd Qzb Qz96 Qzb0 Qzc0 Qz8a Qz1d1 Qzd6 Qz9d Qz1d5 Qz9c Qz197 Qz8e Qz1ba Qzc4 Qz605 Qz618.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz65b Qz690 Qz603 Qz6bb Qz6ba.
Import Qz99 Qzc7 Qz312.
Import Qz692 Qz60b Qz8b Qz18 Qz608.
Import Qz602 Qz6bc Qz696 Qz1d0 Qz1e3.
Import Qz6bd Qz2c1 Qz505 Qz163 Qza1 Qz1e.
Import Qz8f9 Qz8fd Qz1a0 Qz9b Qz6b2 Qz614 Qz3ab Qz606 Qz15.
Import lemmas.
Import Qz8fe.
Import Qz8ff Qz250.
Import Qz900 Qz901 Qz60d Qz61d Qz625 Qz2ef Qz258 Qz257 ProtectedGlobal.
Lemma input_payload_lookup (raw n:word 64) pc ls rt:lookup_code guest_table(strlit "decode_payload")[ValWord raw;ValWord n]=Some(pc,(ls,rt)) ->
pc=payload_body /\ls=(FEMPTY |+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord n)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(payload_body,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem input_decodes_hashable_payload {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz15.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists u last hp,reached Qz15.entry_call start input_fields u /\evaluate(input_fields,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\globals t=globals last /\heap_ptr_at u hp /\w2n hp<=w2n heap_limit /\has_word u(strlit "si")si /\
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl /\payload_hash_inputs(memory u)pl hp(before_payload pl) /\
(forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(installed_payload_hash_layout start entry z pl (before_payload pl) scratch raw n val M Ms Visit H Hi ltac:(lia) Sc
ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap Call) as(hp & Hz & Bound & -> & Layout).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b) in * end.
assert(Sib:has_word inst(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
pose proof(increment_eval inst(strlit "si")si(n2w 0) Sib) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word inst u _ (loc "pl") si pl Dest (bind_same _ _ _) Put) as(_ & W & Rest).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) payload_body eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold heap_ptr_at;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold has_word;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(transport_payload_hash_inputs (memory z) _ pl hp hp (before_payload pl) (before_payload pl) Layout ltac:(lia) ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n) in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz902.

Module Qz903.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Import Qz99 Qz1a0 Qz9b Qz6a7 Qz6b2 Qz901 Qz902 Qz60d Qz625 Qz623 Qz61c Qz432 Qzed Qz619 Qz382 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem returned_outer_payload_layout {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz15.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=panSem.Word pl /\payload_hash_inputs(memory t)pl fin (before_payload pl).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E.
destruct(input_decodes_hashable_payload start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap A E)
as(u & last & hp & At & Run & Mem & Gl & Hu & Bound & Siu & Su & Word & Layout & _).
pose proof(path_mapped _ _ _ _ M At) as Mu.
assert(Floor:allocated_through(w2n hp)(globals last)).
{ exact(credit_check_sound _ (unrelated_heap_floor (w2n hp)) _ (decoder_heap_sound (w2n hp)) input_fields ltac:(vm_compute;reflexivity)
u last _ Mu ltac:(exists hp;split;[exact Hu|lia]) Run Logic.I). }
destruct Floor as(fin & Hfin & Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(input_fields_frame F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1(proj2 Layout)) as PlRoom.
exists fin;split;[unfold heap_ptr_at;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(input_fields_return_value start u last si ret At Siu Run)|].
rewrite Mem;split;[rewrite Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(transport_payload_hash_inputs (memory u) _ pl hp fin (before_payload pl)(before_payload pl) Layout ltac:(lia) ltac:(lia)).
intros a Above Fit;rewrite before_payload_end in Above by lia;apply Keep;[lia|exact Fit|right;lia].
Qed.
End Qz903.

Module Qz904.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz660 Qz634 Qze2.
Import Qz672 Qz464 Qz5d5 Qz350 Qz673.
Import Qz675.
Import Qz676 Qz23.
Import Qz67c Qz666 Qz661.
Import Qz1df Qz662 Qz664 Qz670.
Import Qz680 Qz679 Qz67b Qz674 Qz67f.
Import Qz681 Qz682.
Import Qz683.
Import Qz684.
Import Qz685 Qz8b Qz32d.
Import Qz686 Qz66a Qz10 Qz76.
Import Qz688 Qz689 Qz68b Qz68a.
Import Qz68c.
Import Qz68f Qz603.
Import Qz18 Qz608 Qz609 Qz60a.

Import Qz691 Qz343 Qzc7.
Import Qz692 Qz60b.
Import Qz3ab Qz9c Qz616.
Import Qz690 Qz693.
Import Qz694.
Import Qz695.
Import Qz696 Qz697 Qz61b.
Import Qz698 Qz617.
Import Qz699.
Import Qz69a Qz68a Qz69c.
Import Qz69d.
Import Qz69e Qz69f.
Import Qz6a0.
Import Qz6a1 Qz68b.
Import Qz6a2.
Import Qz681.
Import Qz6a3 Qz6a4.
Import Qz6a5.
Import Qz687 Qz686 Qzf6 Qz6f Qzeb.
Import Qz6a6 Qz685.
Import Qz6a7.
Import Qz6a8 Qz6a9.
Import Qz6aa.
Import Qz6ab.
Import Qz6ac.
Import Qz6ad.
Import Qz6ae.
Import Qz6af.
Import Qz6b0 Qz6b1.
Import Qz6b2 Qz6b3.
Lemma payload_input_heap_weaken mem pl lo hi scratch:w2n lo<=w2n hi ->payload_hash_inputs mem pl lo scratch ->payload_hash_inputs mem pl hi scratch.
Proof.
intros Le (Sc & Gap & A & B & C & txs & n & P & Nw & Cap & Low & Room & Sizes);split;[exact Sc|];split;[lia|];split;[exact A|];split;[exact B|];split;[exact C|].
exists txs,n;repeat split;try assumption;lia.
Qed.
Lemma installed_payload_field_call {F}(s t:state 64 F) hp si pl ch scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->
memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->
payload_hash_inputs(memory s)pl hp scratch ->evaluate(payload_field_hash,s)=(None,t) ->prior_hash_cell s t hp scratch ch.
Proof.
intros M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "ch")=Some(ValWord ch)) in Ch;rewrite Ch in Args;destruct(eval s(input_field 0)) as[v|] eqn:Read;[|discriminate Args].
rewrite(returned_field_value s si 0 v pl Si Ptr Read) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(installed_payload_hash_frame en z hp pl ch scratch rv M H Hi _ _ Sc Safe Inputs Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition payload_request_inputs(mem:word 64->word_lab 64)(si ch scratch:word 64):=
w2n scratch+32<=w2n si /\w2n si+40<=w2n ch /\exists pl rq n,mem(si+n2w 0)%w=panSem.Word pl /\
mem(si+n2w 16)%w=panSem.Word(n2w n) /\n<=2^32 /\mem(si+n2w 32)%w=panSem.Word rq /\
w2n scratch+32<=w2n rq /\w2n rq+80<=w2n ch /\bounded_request_table mem rq /\payload_hash_inputs mem pl ch scratch.
Theorem installed_payload_request_frame {F}(s t:state 64 F) ch si out scratch ret:
mapped s ->heap_ptr_at s ch ->w2n ch<=w2n heap_limit ->has_word s(strlit "si")si ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
payload_request_inputs(memory s)si ch scratch ->evaluate(full_request_hash,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t ch scratch out.
Proof.
intros M H Hi Si O Sc Room (Ss & Gs & pl & rq & n & Ptr & Cnt & Cap & Rq & Sr & Gr & Table & Inputs) E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq payload_field_hash after_payload_hash).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(reached_payload_mark full_request_hash s s t (strlit "mark") alloc ch ret M H (reached_root _ _) E)
as(b & z & Site & Mb & Lb & Db & Alloc & End).
assert(Hb:heap_ptr_at b ch) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(reached_payload_allocation full_request_hash s b z (strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]) seqbody 128 ch ret Mb Hb Hi ltac:(vm_compute;reflexivity)
ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity) Site Alloc)
as(c & fin & At & Mc & Lc & Mem & Next & Gap & High & Body & End2).
set(next:=heap_next ch(n2w 128)) in *;assert(Fit:w2n ch+128<=dimword 64) by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s) by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:has_word c(strlit "out")out) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:has_word c(strlit "ch")ch) by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence payload_field_hash _ _ _ _ eq_refl Body) as(u & Hash & Tail).
assert(Here:reached full_request_hash s after_payload_hash u) by(eapply reached_child;[exact At|apply seq_right_run;exact Hash]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys full_request_hash s _ _ (proj1 M) eq_refl At)) as K.
pose proof(installed_payload_field_call c u next si pl ch scratch Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)
ltac:(lia) ltac:(rewrite Mc0;apply(payload_input_heap_weaken _ _ ch);[lia|exact Inputs]) Hash) as W.
assert(Save:forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a)
by(intros a Old Sep;rewrite(W a ltac:(lia) Sep ltac:(left;exact Old)),Mc0;reflexivity).
assert(Field:forall off,off+8<=40 ->memory u(si+n2w off)%w=memory s(si+n2w off)%w).
{ intros off B;assert(A:w2n(si+n2w off)%w=w2n si+off) by(apply frame_slot_offset;lia);apply Save;[lia|right;lia]. }
pose proof(proj1(discard_done _ _ _ _ Hash)) as L.
assert(Tu:bounded_request_table(memory u)rq) by(apply(digest_keeps_request_table c u next scratch ch rq);[rewrite Mc0;exact Table|exact Sr|lia|left;exact Gr|exact W]).
pose proof(payload_request_suffix_frame s u fin ch si rq out scratch n ret M H Hi Sc Here ltac:(unfold has_word;rewrite L;exact Sic)
ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact Oc) Ss Sr Gs Gr Fit Room ltac:(rewrite(Field 16 ltac:(lia));exact Cnt)
Cap ltac:(rewrite(Field 32 ltac:(lia));exact Rq) Tu Tail) as Rest.
intros a Old Sep D;rewrite End,End2,(Rest a Old Sep D);exact(Save a Old Sep).
Qed.
End Qz904.

Module Qz905.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz623 Qz61c Qz1a0 Qzed Qz619 Qz382 Qz432 Qz2ef.
Import Qz8f4 Qz61d Qz61b Qz8f5 Qz60d Qz1d4 Qz9d Qz9c Qz258.
Import Qz8f6 Qz8f7 Qz8f8 Qz698 Qz6a1 Qz901 Qz903 Qz902 Qz904 Qz6b2.
Import lemmas.
Theorem bound_request_input {F}(start s t:state 64 F) si pl scratch hash np lo vh rq len ret:
mapped start ->reached Qz15.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->
has_word s(strlit "np")np ->has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->
has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
w2n lo<=w2n vh ->w2n vh<=w2n rq ->w2n rq<=w2n len ->w2n len<=2^32 ->
evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M Site Si H Sc Gap Low Room Hi Np Lo Vh Rq Len A B C Cap E.
assert(Args:extra.OPT_MMAP(eval s)payload_args=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite Np,Lo,Vh;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Bound:w2n(vh-lo)%w<=2^32) by(rewrite word_sub_w2n by(apply WORD_LS;lia);lia).
destruct(returned_outer_payload_layout start s t si pl scratch (np+lo)%w (vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)
as(fin & Hfin & High & Out & Obj & Layout).
destruct(input_decodes_hashable_payload start s t si pl scratch (np+lo)%w (vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)
as(u & last & hp & At & Run & Mt & Gt & Hu & Hcap & Siu & Su & Ptr & Initial & Vars).
assert(K:forall k w,k<>strlit "pl" ->has_word s k w ->has_word u k w) by(intros k w Diff;unfold has_word;rewrite Vars by exact Diff;auto).
destruct(installed_version_count start u last si vh rq ret M At Siu (K (strlit "o_vh") _ ltac:(discriminate) Vh)
(K (strlit "o_rq") _ ltac:(discriminate) Rq) B ltac:(lia) ltac:(pose proof(w2n_lt pl);lia) Run)
as(n & c & z & Size & Max & Stage & Tail & Gz & Mz & Stored & Gc & Vc).
assert(Values:forall k w,k<>strlit "nvh" ->k<>strlit "pl" ->has_word s k w ->has_word c k w)
by(intros k w N P Word;unfold has_word;rewrite Vc by exact N;apply K;assumption).
assert(ArgRq:extra.OPT_MMAP(eval c)outer_request_args=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]).
{ cbn [outer_request_args extra.OPT_MMAP loc eval];rewrite(Values (strlit "np") _ ltac:(discriminate) ltac:(discriminate) Np),
(Values (strlit "o_rq") _ ltac:(discriminate) ltac:(discriminate) Rq),(Values (strlit "nlen") _ ltac:(discriminate) ltac:(discriminate) Len);
change(Some[ValWord(np+(rq+n2w 0))%w;ValWord(len-rq)%w]=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(proj1(proj2 Initial)) as PlRoom.
destruct(outer_request_fields start c z si hp scratch (np+rq)%w (len-rq)%w n ret bounded_request_table
ltac:(intros m m' ptr T Keep;apply(bounded_table_transport _ _ _ T);intros off Row;apply Keep;destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia)
ltac:(intros en end0 rv Map Hp Sc0 P L Call;exact(decoder_request_counts en end0 scratch hp (np+rq)%w (len-rq)%w rv Map Hp Sc0 ltac:(lia) Hcap P L ltac:(rewrite word_sub_w2n by(apply WORD_LS;lia);lia) Call))
M Stage (Values (strlit "si") _ ltac:(discriminate) ltac:(discriminate) Si) ltac:(unfold heap_ptr_at;rewrite Gc;exact Hu)
ltac:(rewrite Gc;exact Su) Gap ltac:(lia) Hcap Stored ArgRq Tail) as((top & Top & TopFit) & Nvh & Rp & Table).
unfold heap_ptr_at in Hfin;rewrite Gt,<-Gz,Top in Hfin;injection Hfin as <-.
exists top;split;[unfold heap_ptr_at;rewrite Gt,<-Gz;exact Top|];split;[exact High|];split;[exact Out|].
split;[exact Low|];split;[lia|];exists pl,hp,n;rewrite(proj1 WORD_ADD_0);split;[exact Obj|];rewrite Mt,<-Mz;split;[exact Nvh|];split;[lia|];split;[exact Rp|];split;[lia|];split;[lia|];split;[exact Table|].
rewrite Mz,<-Mt;refine(transport_payload_hash_inputs _ _ pl top top (before_payload pl) hash Layout ltac:(lia) _ ltac:(intros;reflexivity));pose proof(before_payload_end pl ltac:(lia));lia.
Qed.
End Qz905.

Module Qz906.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz8f3 Qz658 Qz638 Qz6bf Qz905 Qz904.
Theorem stateless_input_hash_layout {F}(start s t:state 64 F) scratch hash si p len (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start stateless_decoder_body s ->heap_ptr_at s si ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M Site H Sc Gap Low Hi P L Fit Cap E.
destruct(outer_decoder_context start s t scratch p len si limit ret M Site Sc H P L Fit E)
as(u & R1 & E1 & G1 & P1 & L1 & Fit1).
destruct(outer_allocation_context start u t scratch (p+n2w 2)%w (len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G1;exact H) P1 L1 Gap Hi Fit1 E1)
as(a & t2 & wit & R2 & E2 & D2 & G2 & Pa & O & W & Fit2).
destruct(allocated_request_header start a t2 scratch (p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact H) Pa O W Gap Hi E2)
as(b & t3 & R3 & E3 & D3 & G3 & Room & Top & Sib & Np & NL).
destruct(payload_offset_context start b t3 si ((p+n2w 2)+n2w 16)%w (wit-n2w 16)%w ret R3 Sib Np NL E3)
as(o & t4 & lo & vh & rq & R4 & E4 & D4 & G4 & Sio & Npo & NLo & Lo & Vh & Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(checked_request_binding start o t4 scratch lo vh rq (wit-n2w 16)%w ret M R4 So
ltac:(pose proof(w2n_lt si);lia) Lo Vh Rq NLo E4) as(c & R5 & E5 & L5 & G5 & A & B & C).
assert(K:forall k w,has_word o k w ->has_word c k w) by(intros k w;unfold has_word;rewrite L5;auto).
set(pl:=heap_next si(n2w 96)) in *.
destruct(bound_request_input start c t4 si pl scratch hash ((p+n2w 2)+n2w 16)%w lo vh rq (wit-n2w 16)%w ret M R5
(K _ _ Sio) ltac:(unfold heap_ptr_at;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity) ltac:(rewrite G5;exact So) Gap Low Room Top
(K _ _ Npo)(K _ _ Lo)(K _ _ Vh)(K _ _ Rq)(K _ _ NLo) A B C ltac:(lia) E5) as(fin & Hp & CapF & Out & Hash).
pose proof(eq_trans D2(eq_trans D3 D4)) as Final;exists fin;split;[unfold heap_ptr_at;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|].
split;[exact CapF|];split;[exact Out|rewrite(f_equal fst Final:memory t=memory t4);exact Hash].
Qed.
End Qz906.

Module Qz907.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz8f3 Qz658 Qz638 Qz6bf Qz905 Qz904.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz906 Qz62c Qz615 Qz139 Qz19 Qz62b Qz61d Qz1e0.
Lemma returning_tail_data {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory_globals t=memory_globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Theorem host_blob_hash_layout input (start s t:state 64 HostMemory) base scratch hash ret:
mapped start ->reached Qz15.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M R Hp Sc Low Hash Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_data _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz1d0.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz15.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(stateless_input_hash_layout start en end_ scratch hash si base (n2w(LENGTH input)) si ret M EndR Hnew
(eq_trans Snew Sc) ltac:(lia) ltac:(lia) Limit eq_refl eq_refl ltac:(unfold guest_input_length in Space;lia) ltac:(change(w2n heap_limit) with 2952790016 in Limit;lia) Run)
as(fin & HpFin & Bound & Out & Layout) end.
exists fin;split;[change(heap_ptr_at last fin);unfold heap_ptr_at;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
split;[exact Bound|];split;[exact Out|change(payload_request_inputs(memory last)si fin hash);rewrite(f_equal fst Mem:memory last=memory end_);exact Layout].
Qed.
End Qz907.

Module Qz908.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz8f1.
Import Qz907 Qza1.
Import Qz3af Qz3d4.
Definition leaf_split_end:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p))))=>p|_=>panLang.Skip end.
End Qz908.

Module Qz909.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz258 Qz88d Qz45e Qz5ef.
Import alignment.
Import Qz2ef Qz890.
Import Qz908 Qz7ce.
Definition leaf_split_bind:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End Qz909.

Module Qz90a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz88c.
Lemma branch_payload_separates limit kinds live n:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=branch_block ->
disjoint_cells(cells(trie_graph_assertion kinds live))(fun a=>a=(n+n2w 160)%w \/a=(n+n2w 168)%w).
Proof.
intros Lim(Fit & Sep) In K a (b & Is & Edge) W.
pose proof(Fit n In) as Ncap;rewrite K in Ncap;cbn [trie_block_bytes] in Ncap.
destruct(decide(b=n)) as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|(i & Lt & ->)];destruct W as[Eq|Eq];apply(f_equal w2n) in Eq;unfold Qz434.slot_address in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- pose proof(structural_word_in_block (kinds b)b a ltac:(specialize(Fit b Is);lia) Edge) as Range.
destruct(Sep b n Is In Ne) as[Before|After];try rewrite K in After;cbn [trie_block_bytes] in *;
destruct W as[->| ->];rewrite frame_slot_offset in Range by lia;lia.
Qed.
Lemma terminal_value_frame {F}(s u t:state 64 F) limit kinds live node key vk lk ptr len:
limit<=dimword 64 ->trie_blocks limit live kinds ->live node ->kinds node=branch_block ->
holds(trie_graph_assertion kinds live)(memory s) ->has_word s key node ->has_word s vk ptr ->has_word s lk len ->
evaluate(panLang.Store(increment key(n2w 160))(Var Local vk),s)=(None,u) ->
evaluate(panLang.Store(increment key(n2w 168))(Var Local lk),u)=(None,t) ->
holds(trie_graph_assertion kinds live)(memory t) /\globals t=globals s /\locals t=locals s /\
forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a.
Proof.
intros Limit Blocks In K Graph N V L A B.
destruct(header_store s u key node 160 (Var Local vk) ptr N V A) as(Lu & Gu & M1).
assert(Nu:has_word u key node) by(unfold has_word;rewrite Lu;exact N).
assert(Len:has_word u lk len) by(unfold has_word;rewrite Lu;exact L).
destruct(header_store u t key node 168 (Var Local lk) len Nu Len B) as(Lt & Gt & M2).
assert(Frame:forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a).
{ intros a X Y;rewrite M2,M1;repeat destruct(decide _);congruence. }
split;[|exact(conj(eq_trans Gt Gu)(conj(eq_trans Lt Lu)Frame))].
eapply(heap_frame (trie_graph_assertion kinds live) _ (memory s)(memory t));[|exact(branch_payload_separates limit kinds live node Limit Blocks In K)|exact Graph].
intros a Ne;apply Frame;tauto.
Qed.
End Qz90a.

Module Qz90b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz702 Qz8e Qz434 Qz8e9 Qz44f.
Lemma setup_selected_slot {F} branch delta (s t:state 64 F) node slot:
has_word s(strlit "node")node ->eval s(child_address branch)=Some(ValWord slot) ->
evaluate(child_setup(child_address branch)delta,s)=(None,t) ->
has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")(theWord(memory s slot)).
Proof.
intros Node Addr E;destruct(sequence_normal _ _ _ _ E) as (u & Save & Body).
destruct(sequence_normal _ _ _ _ Body) as (v & Fetch & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (z & Slot & Advance).
destruct(sequence_normal _ _ _ _ Advance) as (y & Level & Go).
destruct(assigned_value _ _ _ _ Go) as (gv & _ & ->);destruct(assigned_value _ _ _ _ Level) as (lv & _ & ->).
destruct(assigned_value _ _ _ _ Slot) as (sv & Address & ->).
destruct(assigned_value _ _ _ _ Fetch) as (cv & Read & ->).
destruct(read_child_pointer _ _ _ Read) as (p & w & At & M & ->).
rewrite child_address_frame,At in Address;injection Address as <-.
rewrite(assign_from_word _ _ _ _ _ Node Save) in *.
assert(P:p=slot).
{ assert(H:eval(set_var(strlit "r")(ValWord node)s)(child_address branch)=eval s(child_address branch)).
{ destruct branch;cbn [child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
rewrite H,Addr in At;injection At as <-;reflexivity. }
subst p;change(memory s slot=panSem.Word w) in M;rewrite M.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma descent_slot_eval {F}(s:state 64 F) node i:
has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w i) ->
eval s(child_address true)=Some(ValWord(slot_address node i)).
Proof.
intros N J;cbn [child_address eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
End Qz90b.

Module Qz90c.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz90b Qz703 Qz2fb Qz891 Qz854 Qz8e9 Qz44f.
Definition branch_index_arm:=match insert_branch with If _ _ p=>p|_=>panLang.Skip end.
Lemma loaded_address_byte {F}(s:state 64 F) (e:exp 64) addr:eval s e=Some(ValWord addr) ->
eval s(LoadByte e)=eval s(LoadByte(panLang.Const addr)).
Proof. intro H;cbn [eval];rewrite H;reflexivity. Qed.
Theorem indexed_branch_selection {F}(s t:state 64 F) kinds live node key len level floor:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "level")level ->
nibble_slice s key len floor ->w2n level<w2n len ->evaluate(branch_index_arm,s)=(None,t) ->
exists i,i<16 /\let slot:=Qz434.slot_address node i in let child:=theWord(memory s slot) in
has_word t(strlit "r")node /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\
live_child live child /\memory t=memory s.
Proof.
intros Graph In Kind N K L (_ & Bytes) Lt E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & Read & _ & Setup & ->).
pose proof(Bytes (w2n level)Lt) as Byte;rewrite n2w_w2n in Byte.
destruct(small_nibble_index s (key+level)%w Byte) as(i & Small & Value).
assert(V:eval s(LoadByte(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")]))=Some(ValWord(n2w i))).
{ rewrite(loaded_address_byte s _ (key+level)%w);[exact Value|].
cbn [eval extra.OPT_MMAP];rewrite K,L.
change(Some(ValWord(key+(level+n2w 0))%w)=Some(ValWord(key+level)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite V in Read;injection Read as <-.
set(en:=set_var(strlit "idx")(ValWord(n2w i))s) in *.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Idx:has_word en(strlit "idx")(n2w i)) by reflexivity.
change(evaluate(branch_descends,en)=(None,z)) in Setup;rewrite(proj2 checked_child_setups) in Setup.
destruct(setup_selected_slot true _ en z node _ Nd (descent_slot_eval en node i Nd Idx) Setup) as(S & Child).
destruct(child_setup_link true _ en z node Nd Setup) as(Mem & R & _).
destruct(Graph node In) as(_ & Edges);rewrite Kind in Edges.
exists i;split;[exact Small|];cbn zeta;split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact S]|split;[apply leave_word;[discriminate|exact Child]|exact(conj(Edges i Small)Mem)]]].
Qed.
End Qz90c.

Module Qz90d.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz90a Qz2fb.
Definition insert_terminal:=match insert_branch with If _ p _=>p|_=>panLang.Skip end.
End Qz90d.

Module Qz90e.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz90a Qz2fb.
Import Qz90c Qz2fc Qz891 Qza1 Qza2.
Import Qz90b Qz704 Qz702.
Import Qz90d Qz385 Qzb1.


Lemma branch_setup_running {F}(s t:state 64 F):evaluate(branch_index_arm,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intro E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & _ & _ & Run & ->).
apply leave_word;[discriminate|].
do 4 (let u:=fresh "mid" in destruct(seq_done _ _ _ _ Run) as(u & _ & Tail);clear Run;rename Tail into Run).
destruct(assignment_state _ _ _ _ Run) as(w & [= <-] & ->);reflexivity.
Qed.
End Qz90e.

Module Qz90f.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz90e Qz8b8 Qz891.
Definition insertion_key_operands {F}(s:state 64 F):=exists key len level floor ptr size,
has_word s(strlit "key")key /\has_word s(strlit "level")level /\has_word s(strlit "klen")len /\
has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")size /\nibble_slice s key len floor /\w2n level<=w2n len.
End Qz90f.

Module Qz910.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz90a Qz2fb.
Import Qz90b Qz704 Qz702.
Import Qz101.
Import Qz90c Qz90d Qz2fc Qz891 Qza1 Qza2.
Import Qz707 Qz8ea.
Lemma live_cache_disjoint limit kinds live node a:
limit<=dimword 64 ->trie_blocks limit live kinds ->live node ->
structural_cell kinds live a ->~cache_cell node a.
Proof.
intros Limit Blocks N (n & In & Edge) Cache.
pose proof(proj1 Blocks n In) as Fit;pose proof(proj1 Blocks node N) as NodeFit.
assert(Size:32<=trie_block_bytes(kinds node)) by(destruct(kinds node);cbn;lia).
assert(A:w2n node+8<=w2n a /\w2n a<=w2n node+24).
{ destruct Cache as[->|[->| ->]];rewrite frame_slot_offset by lia;lia. }
destruct(decide(n=node)) as[->|Ne].
- destruct Edge as[->|E];[lia|]. destruct(kinds node);cbn [trie_block_bytes] in *;try contradiction.
+ subst a;rewrite frame_slot_offset in A by lia;lia.
+ destruct E as(i & Lt & ->);unfold Qz434.slot_address in A;rewrite frame_slot_offset in A by lia;lia.
- pose proof(structural_word_in_block (kinds n) n a ltac:(lia) Edge) as Extent;destruct(proj2 Blocks n node In N Ne);lia.
Qed.
End Qz910.

Module Qz911.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100.
Import Qz8eb.
Import Qz909 Qz8c1 Qz706.
Import Qz90e Qz8b8.
Import Qz90f Qz707 Qz910.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz90a Qz2fb.
Import Qz90c Qz2fc Qz891 Qza1 Qza2.
Import Qz90b Qz704 Qz702.
Import Qz90d Qz385 Qzb1.
Import asm.
Import Qz2f6 Qz2f4 Qz2f3 Qz1d1 Qz8a Qz1d0 Qz159 Qz2f5 Qzc Qzb Qz100 Qzf5 Qzf.
Import Qzd Qz99 Qzc7 Qz8e Qz1d5 Qz1d2 Qz1d4 Qz128 Qzb0 Qz17.
Import list.
Import Qz2f9 Qzc4 Qz2f7.
Import Qz2f8 Qz22 Qzb2 Qz96.
Import Qz2fb Qz9d Qzcb Qz70.
Import Qz197 Qz2fd Qz2fc.
Import Qz2fe.
Import Qz301 Qz385 Qz2fa.
Definition extension_mismatch:=match insert_extension with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (If _ _ q)))=>q|_=>panLang.Skip end.
Definition outside_extension_locals k:=k<>strlit "seg" /\k<>strlit "sl" /\k<>strlit "pl".
Lemma prefix_result_one (vs:list(v 64)) pc ls rt: lookup_code guest_table (strlit "common_prefix_length") vs=Some(pc,(ls,rt)) ->rt=One.
Proof. unfold lookup_code;rewrite prefix_decl;destruct(_ && _)%bool;[intros[= <- <- <-];reflexivity|discriminate]. Qed.
Theorem reached_extension_arms {F}(start s t:state 64 F) node key level len:
mapped start ->reached Qz15.entry_call start insert_extension s ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
w2n level<=w2n len ->evaluate(insert_extension,s)=(None,t) ->
exists en fin seg sl pl,
let arm:=if bool_decide(pl=sl) then extension_matched else extension_mismatch in
reached Qz15.entry_call start arm en /\evaluate(arm,en)=(None,fin) /\
(forall key len floor,nibble_slice s key len floor ->nibble_slice en key len floor) /\memory en=memory s /\globals en=globals s /\memory t=memory fin /\globals t=globals fin /\
(forall k w,outside_extension_locals k ->has_word s k w ->has_word en k w) /\
(forall k w,outside_extension_locals k ->has_word fin k w ->has_word t k w) /\
has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "pl")pl /\
memory s(node+n2w 32)%w=Word seg /\memory s(node+n2w 40)%w=Word sl /\
w2n pl<=w2n sl /\w2n pl<=w2n len-w2n level.
Proof.
intros M At Node Key Level Len Room E;pose proof(path_code _ _ (proj1 M) _ _ At) as Code.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(x & u & Read & At1 & B & ->).
destruct(memory s(node+n2w 32)%w) as[seg] eqn:Seg;pose proof(node_field_value s node 32 seg x Node Seg Read) as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At1 B) as(y & v & Read2 & At2 & Call & ->).
destruct(memory s(node+n2w 40)%w) as[sl] eqn:Size;pose proof(node_field_value a node 40 sl y Na Size Read2) as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
pose proof(normal_bind_clock _ _ _ _ _ b v Call) as Clock.
destruct(normal_bind _ _ _ _ _ _ _ Call) as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
assert(Site:Qz1d0.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
assert(S:has_word b(strlit "seg")seg /\has_word b(strlit "sl")sl /\has_word b(strlit "key")key /\has_word b(strlit "level")level /\has_word b(strlit "klen")len).
{ unfold b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct S as(S & L & K & Lv & Kl).
destruct(insertion_matched_prefix b z pc ls rt val seg sl key level len Code S L K Lv Kl Site Run) as(pl & -> & P & Q).
rewrite word_sub_w2n in Q by(apply WORD_LS;exact Room).
assert(Cb:code b=guest_table) by exact Code.
change(lookup_code (code b)(strlit "common_prefix_length")vs=Some(pc,(ls,rt))) in Look.
assert(Rt:rt=One) by(apply(prefix_result_one vs pc ls rt);rewrite <-Cb;exact Look).
subst rt;set(en:=set_var(strlit "pl")(ValWord pl)(set_locals(locals b)z)) in *.
assert(Fields:has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "pl")pl).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(Se & Sl & Pl).
pose proof(compare_locals en _ _ pl sl Pl Sl) as Guard.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(AtIf:reached Qz15.entry_call start p en)
by(eapply reached_child;[exact At2|eapply continuation_run;[exact Site|exact Run|reflexivity|reflexivity]]) end.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ en _ Guard)) as Ch.
pose proof Look as Guest;change(code b) with(code s) in Guest;rewrite Code in Guest.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls One Guest (set_locals ls(dec_clock b)) z _ Code Run) as Obs.
exists en,fin,seg,sl,pl;cbn zeta.
assert(Selected:let arm:=if bool_decide(pl=sl) then extension_matched else extension_mismatch in
reached Qz15.entry_call start arm en /\evaluate(arm,en)=(None,fin)).
{ destruct(bool_decide(pl=sl));[rewrite(take_true _ _ _ _ Guard) in Tail|rewrite(take_false _ _ _ _ Guard) in Tail];split;assumption. }
destruct Selected as(T & U);split;[exact T|split;[exact U|]].
split.
{ intros ptr size floor H;change(nibble_slice z ptr size floor);eapply(cleared_key_slice (set_locals ls(dec_clock b)) z pc _ ptr size floor Run);[intro addr;left;rewrite(f_equal fst Obs:memory z=memory s);reflexivity|exact H]. }
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[reflexivity|split;[reflexivity|]]]].
split.
- intros k w (D1 & D2 & D3) Old;unfold en,b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[intros k w (D1 & D2 & D3) H;repeat(apply leave_word;[congruence|]);exact H|].
repeat split;assumption.
Qed.
End Qz911.

Module Qz912.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Definition extension_wrap:=match extension_mismatch with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
End Qz912.

Module Qz913.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100.
Import Qz8eb.
Import Qz909 Qz8c1 Qz706.
Import Qz90e Qz8b8.
Import Qz707 Qz910.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz90a Qz2fb.
Import Qz90c Qz2fc Qz891 Qza1 Qza2.
Import Qz90b Qz704 Qz702.
Import Qz90d Qz385 Qzb1.
Import Qz90f Qz911 Qz301.






Lemma matched_sets_go {F}(s t:state 64 F):evaluate(extension_matched,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intro E;do 4 (let u:=fresh "mid" in destruct(seq_done _ _ _ _ E) as(u & _ & Tail);clear E;rename Tail into E).
destruct(assignment_state _ _ _ _ E) as(w & [= <-] & ->);reflexivity.
Qed.
End Qz913.

Module Qz914.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Definition split_extension_body:=function_body guestFn__split_extension.
End Qz914.

Module Qz915.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Definition split_suffix_body:=match split_extension_body with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End Qz915.

Module Qz916.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Definition suffix_byte (p:mlstring):exp 64:=LoadByte(Op asm.Add[Var Local p;Var Local(strlit "pl")]).
Definition split_edge (idx:exp 64) k:prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]])(Var Local k).




Definition split_new_side:=match split_suffix_body with Dec _ _ _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition split_old_wrap:=match split_suffix_body with Dec _ _ _ (Seq _ (Seq(If _ p _) _))=>p|_=>panLang.Skip end.
Definition split_leaf_bind:=match split_new_side with Dec _ _ _ (Seq(If _ _ (Dec _ _ _ (Seq _ p))) _)=>p|_=>panLang.Skip end.
End Qz916.

Module Qz917.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Definition split_write_mark (k:mlstring)(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Local br;panLang.Const _;Panop Mul [_;panLang.Const _]])(Var Local rhs)=>bool_decide(br=strlit "br")&&bool_decide(rhs=k)|_=>false end.


Definition incoming_store_path:=[declaration_tail;seq_second;binding_tail].
End Qz917.

Module Qz918.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916.
Lemma binding_exit_view {F} k sh f args q root (start s t:state 64 F):
reached root start (DecCall k sh f args q) s ->evaluate(DecCall k sh f args q,s)=(None,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(None,last) /\t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]z] eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Tail;injection E as -> <-.
assert(Entry:Qz1d0.entry_call s f args b ls rt) by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
End Qz918.

Module Qz919.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz918 Qz916 Qzcc Qz2c1 Qz3d7 Qz3d4.
Lemma selected_normal_arm {F}(start s t:state 64 F) g p q:
reached Qz15.entry_call start(If g p q)s ->evaluate(If g p q,s)=(None,t) ->
(reached Qz15.entry_call start p s /\evaluate(p,s)=(None,t)) \/(reached Qz15.entry_call start q s /\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| |]|] eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p q s w G)) as Side.
destruct(negb _) in Side,E;[left|right];auto.
Qed.
End Qz919.

Module Qz91a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Definition read_mark:=path_mark incoming_store_path (split_write_mark(strlit "lf")).
End Qz91a.

Module Qz91b.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.


Lemma fresh_frames_backing_slice {F}(s t:state 64 F) p ret base size key len:
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t base size ret ->
nibble_slice s key len(w2n base) ->nibble_slice t key len(w2n base).
Proof.
intros Run (_ & _ & _ & _ & Outside) Slice.
apply(frame_key_slice s t p (Some(panSem.Return ret)) key len(w2n base) (fun a=>w2n base<=w2n a) Run Slice).
- intros a Miss;apply Outside;left;lia.
- intros a Read Above;pose proof(nibble_cells_below key len(w2n base)a(proj1 Slice)(w2n_lt base)Read);lia.
Qed.
End Qz91b.

Module Qz91c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz888 Qz91b Qz891.
Lemma leaf_tail_path {F} (s t:state 64 F) base nib nlen ptr len ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(node_tail guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 32)%w=panSem.Word nib /\memory t(base+n2w 40)%w=panSem.Word nlen.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") leaf_fields s t base ret Base V Run) as W.
unfold has_word in *.
split;
match goal with |-memory t ?a=_=>specialize(W a);cbn [leaf_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
End Qz91c.

Module Qz91d.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Definition path_block k:=k=leaf_block \/k=extension_block.









Import Qz8f0.
End Qz91d.

Module Qz91e.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz91d Qz8ea.
Definition live_node_cell (live:word 64->Prop) kinds(a:word 64):=exists n,live n /\w2n n<=w2n a<w2n n+trie_block_bytes(kinds n).
Definition separated_graph_paths {F}(s:state 64 F) floor live kinds:=forall n,live n ->path_block(kinds n) ->
exists key len,memory s(n+n2w 32)%w=Word key /\memory s(n+n2w 40)%w=Word len /\
(len=n2w 0 \/nibble_slice s key len floor) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds).


Lemma separate_paths_frame {F}(s t:state 64 F) floor live kinds p res writes:
evaluate(p,s)=(res,t) ->writes_within writes(memory s)(memory t) ->
(forall a,writes a ->live_node_cell live kinds a) ->
(forall n,live n ->path_block(kinds n) -> ~writes(n+n2w 32)%w /\ ~writes(n+n2w 40)%w) ->
separated_graph_paths s floor live kinds ->separated_graph_paths t floor live kinds.
Proof.
intros Run W Cells Header Sep n In Kind;destruct(Sep n In Kind) as(key & len & Ptr & Size & Old & Disj).
destruct(Header n In Kind) as(A & B);exists key,len;rewrite(W _ A),(W _ B).
split;[exact Ptr|split;[exact Size|split;[|exact Disj]]].
destruct Old as[Zero|Slice];[left;exact Zero|right].
apply(frame_key_slice s t p res key len floor writes Run Slice W);intros a Byte Touch;exact(Disj a Byte(Cells a Touch)).
Qed.
Lemma node_offset_frame live kinds limit src (off:N):
limit<=dimword 64 ->trie_blocks limit live kinds ->live src ->off+8<=trie_block_bytes(kinds src) ->
(path_block(kinds src) ->off<>32 /\off<>40) ->
live_node_cell live kinds (src+n2w off)%w /\ forall n,live n ->path_block(kinds n) ->
(n+n2w 32)%w<>(src+n2w off)%w /\ (n+n2w 40)%w<>(src+n2w off)%w.
Proof.
intros Lim(Fit & Sep) In Size Other;pose proof(Fit src In) as Bound.
assert(S:w2n(src+n2w off)%w=w2n src+off) by(apply frame_slot_offset;lia).
split;[exists src;rewrite S;split;[exact In|lia]|].
intros n N Kind;pose proof(Fit n N) as H.
assert(Room:48<=trie_block_bytes(kinds n)) by(destruct Kind as[E|E];rewrite E;cbn;lia).
destruct(decide(src=n)) as[->|Ne].
- destruct(Other Kind) as(D1 & D2);split;intro Eq;apply(f_equal w2n) in Eq;rewrite S,frame_slot_offset in Eq by lia;lia.
- destruct(Sep src n In N Ne);split;intro Eq;apply(f_equal w2n) in Eq;rewrite S,frame_slot_offset in Eq by lia;lia.
Qed.
End Qz91e.

Module Qz91f.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz91d Qz8ea.
Import Qz91e.
Lemma prefix_disjoint_fresh live kinds base kind key (len:word 64):
(len=n2w 0 \/ w2n key+w2n len<=w2n base) ->
disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) ->
disjoint_cells(nibble_cells key(w2n len))(live_node_cell (fun n=>live n \/n=base)(extended_kind kinds base kind)).
Proof.
intros Size Old a Read (n & Member & Range);unfold extended_kind in Range.
destruct(decide(n=base)) as[->|Ne].
- destruct Size as[->|Fit];[destruct Read as(i & Impossible & _);change(i<0) in Impossible;lia|].
pose proof(nibble_cells_below _ _ _ _ Fit (w2n_lt base) Read);lia.
- apply(Old a Read);exists n;split;[destruct Member;tauto|exact Range].
Qed.
Definition path_storage {F}(s:state 64 F) node limit live kinds:=exists key len,
memory s(node+n2w 32)%w=Word key /\memory s(node+n2w 40)%w=Word len /\(len=n2w 0 \/nibble_slice s key len limit) /\
disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds).
Theorem fresh_separated_graph_paths {F}(s t:state 64 F) p ret base size kind kinds live:
trie_blocks(w2n base)live kinds ->separated_graph_paths s(w2n base)live kinds ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t base size ret ->
(path_block kind ->path_storage t base(w2n base)live kinds) ->
separated_graph_paths t(w2n(heap_next base(n2w size)))(fun n=>live n \/n=base)(extended_kind kinds base kind).
Proof.
intros Blocks Old Run Fresh New n Member Kind.
assert(Grow:w2n base<=w2n(heap_next base(n2w size))) by(pose proof(proj1(proj2 Fresh));lia).
unfold extended_kind in Kind;assert(At:path_storage t n(w2n base)live kinds).
{ destruct(decide(n=base)) as[->|Ne];[exact(New Kind)|].
destruct Member as[In|Eq];[|contradiction].
destruct(Old n In Kind) as(key & len & Ptr & Len & Slice & Disj).
pose proof Fresh as(_ & _ & _ & _ & Away);pose proof(proj1 Blocks n In) as H.
assert(Room:w2n n+48<=w2n base) by(destruct Kind as[E|E];rewrite E in H;cbn in H;lia).
assert(Fm:forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Lt;apply Away;left;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
exists key,len;rewrite !Fm by lia;split;[exact Ptr|split;[exact Len|split;[|exact Disj]]].
destruct Slice as[Zero|Data];[left;exact Zero|right;eapply fresh_frames_backing_slice;eassumption]. }
destruct At as(key & len & Ptr & L & Slice & Disj).
exists key,len;split;[exact Ptr|split;[exact L|split]].
- destruct Slice as[Zero|(Fit & B)];[left;exact Zero|right;split;[lia|exact B]].
- apply(prefix_disjoint_fresh live kinds base kind key len);[destruct Slice as[Zero|(Fit & _)];auto|exact Disj].
Qed.
End Qz91f.

Module Qz920.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz91d Qz8ea.
Import Qz3ed Qz3d4 Qz2c1 Qz91e Qz8e Qz434.
Definition node_post {F}(s:state 64 F) limit live kinds:=
holds(trie_graph_assertion kinds live)(memory s) /\separated_graph_paths s limit live kinds.
End Qz920.

Module Qz921.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz91d Qz8ea.
Import Qz91e.
Import Qz91f.
Definition graph_key_buffer {F}(s:state 64 F) limit live kinds key len:=
(len=n2w 0 \/nibble_slice s key len limit) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds).
Lemma allocated_graph_key {F}(s:state 64 F) old limit live kinds key len:
old<=w2n key ->aligned 3 key ->limit<dimword 64 ->trie_blocks old live kinds ->
nibble_slice s key len limit ->graph_key_buffer s limit live kinds key len.
Proof.
intros Low Align Cap Blocks Slice;split;[right;exact Slice|].
intros a(j & I & ->)(n & In & Lo & Hi).
pose proof(proj1 Blocks n In) as Bound;destruct Slice as(Fit & _).
unfold byte_align in Hi;rewrite w2n_align in Hi;change(w2n(key+n2w j)%w/8*8<w2n n+trie_block_bytes(kinds n)) in Hi.
rewrite frame_slot_offset in Hi by lia.
assert(D:w2n key mod 8=0).
{ apply aligned_iff in Align;exact Align. }
pose proof(N.div_mod (w2n key) 8 ltac:(lia));lia.
Qed.
Lemma borrowed_graph_key_suffix {F}(s:state 64 F) limit live kinds key len off:
limit<dimword 64 ->graph_key_buffer s limit live kinds key len ->off<=w2n len ->
graph_key_buffer s limit live kinds(key+n2w off)%w(n2w(w2n len-off):word64).
Proof.
intros Cap (Slice & Away) B.
assert(Sz:w2n len-off<dimword 64) by(pose proof(w2n_lt len);lia).
split.
- destruct Slice as[->|Data];[left;reflexivity|right;exact(nibble_slice_suffix s key len limit off Cap Data B)].
- intros a(j & I & ->) Node;rewrite w2n_n2w,N.mod_small in I by exact Sz.
eapply Away;[|exact Node];exists(off+j);split;[lia|f_equal;rewrite <-word_add_n2w;word_ring].
Qed.
Lemma stored_graph_key {F}(s:state 64 F) limit live kinds n key len:
separated_graph_paths s limit live kinds ->live n ->path_block(kinds n) ->
memory s(n+n2w 32)%w=Word key ->memory s(n+n2w 40)%w=Word len ->
graph_key_buffer s limit live kinds key len.
Proof. intros Paths In Kind Ptr L;destruct(Paths n In Kind) as(k & l & K & Len & Slice & Away);rewrite Ptr in K;rewrite L in Len;injection K as <-;injection Len as <-;exact(conj Slice Away). Qed.
End Qz921.

Module Qz922.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz888 Qz91b Qz891.
Import Qz91c.
Theorem published_leaf_key_fields {F}(s t:state 64 F) hp nib nlen ptr len ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 32)%w=Word nib /\memory t(hp+n2w 40)%w=Word nlen.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite Map,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact Map|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & Pt & Vl).
destruct(leaf_tail_path entry u hp nib nlen ptr len ret Nd Ni Nl Pt Vl Tail) as(Path & Size).
exact(conj Path Size).
Qed.
End Qz922.

Module Qz923.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8da Qz91d Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz8f0 Qz91f Qz91e Qz920 Qz921 Qz922.
Import Qz8eb Qz8de Qz44f.
Definition path_cells_above {F}(s:state 64 F) lo live kinds:=forall n,live n ->path_block(kinds n) ->
forall key len,memory s(n+n2w 32)%w=Word key ->memory s(n+n2w 40)%w=Word len ->
forall a,nibble_cells key(w2n len)a ->lo<=w2n a.
Definition indexed_path_graph {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Lemma empty_index_path_graph {F}(s:state 64 F) h:empty_index_handle s h ->indexed_path_graph s h.
Proof.
intros(hp & out & dst & Ptr & Hash & Key & Room & Low & IndexLow & Handle).
exists hp,out,dst,(n2w 0),(n2w 0),(fun _:word 64=>False),(fun _:word 64=>leaf_block);split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact IndexLow|]]]]]].
split;[intros n Bad;contradiction|split;[exact Handle|split;[split;intros;contradiction|split;[intros n Bad;contradiction|split;[left;reflexivity|split;intros n Empty;contradiction]]]]].
Qed.
Lemma indexed_path_graph_valid {F}(s:state 64 F) h:indexed_path_graph s h ->indexed_graph s h.
Proof. intros(hp & out & dst & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & H & B & G & Child & _).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Theorem frame_high_paths {F}(s t:state 64 F) lo limit kinds live p res:
limit<=dimword 64 ->trie_blocks limit live kinds ->(forall n,live n ->lo<=w2n n) ->
separated_graph_paths s limit live kinds ->path_cells_above s lo live kinds ->
evaluate(p,s)=(res,t) ->(forall a,lo<=w2n a ->memory t a=memory s a) ->
separated_graph_paths t limit live kinds /\path_cells_above t lo live kinds.
Proof.
intros Lim Blocks Above Paths Keys Run Away.
assert(Header:forall n,live n ->path_block(kinds n) ->forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off B;pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as L.
assert(48<=trie_block_bytes(kinds n)) by(destruct Kind as[E|E];rewrite E;cbn;lia).
apply Away;rewrite frame_slot_offset by lia;lia. }
split.
- intros n In Kind;destruct(Paths n In Kind) as(k & l & K & L & Data & Disj).
exists k,l;rewrite !Header by (assumption || lia);split;[exact K|split;[exact L|split;[|exact Disj]]].
destruct Data as[Zero|Slice];[left;exact Zero|right].
apply(frame_key_slice s t p res k l limit (fun a=>w2n a<lo) Run Slice).
+ intros a Outside;apply Away;lia.
+ intros a A Low;pose proof(Keys n In Kind k l K L a A);lia.
- intros n In Kind k l K L;rewrite Header in K,L by(assumption || lia);exact(Keys n In Kind k l K L).
Qed.
End Qz923.

Module Qz924.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8da Qz91d Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz8f0 Qz91f Qz91e Qz920 Qz921 Qz922.
Import Qz8eb Qz8de Qz44f.
Import Qz923.
Lemma nibble_word_extent key (len hp:word 64) a:
aligned 3 hp ->w2n key+w2n len<=w2n hp ->nibble_cells key(w2n len)a ->w2n a+8<=w2n hp.
Proof.
intros Al Fit Cell;pose proof(nibble_cells_below key len(w2n hp)a Fit(w2n_lt hp)Cell) as Less.
apply aligned_iff in Al;change(w2n hp mod 8=0) in Al.
destruct Cell as(i & B & ->);unfold byte_align in *;rewrite w2n_align in *.
change(w2n(key+n2w i)%w/8*8<w2n hp) in Less;change(w2n(key+n2w i)%w/8*8+8<=w2n hp);lia.
Qed.
Theorem frame_existing_path_region {F}(s t:state 64 F) lo (hp:word 64) next kinds live p res:
aligned 3 hp ->w2n hp<=next ->trie_blocks(w2n hp)live kinds ->(forall n,live n ->lo<=w2n n) ->
separated_graph_paths s(w2n hp)live kinds ->path_cells_above s lo live kinds ->
evaluate(p,s)=(res,t) ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
separated_graph_paths t next live kinds /\path_cells_above t lo live kinds.
Proof.
intros Al Grow Blocks Above Paths Keys Run Away.
assert(Header:forall n,live n ->path_block(kinds n) ->forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off B;pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as L.
assert(48<=trie_block_bytes(kinds n)) by(destruct Kind as[E|E];rewrite E;cbn;lia).
apply Away;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros n In Kind;destruct(Paths n In Kind) as(k & l & K & L & Data & Disj).
exists k,l;rewrite !Header by(assumption || lia);split;[exact K|split;[exact L|split;[|exact Disj]]].
destruct Data as[Zero|Slice];[left;exact Zero|right].
assert(New:nibble_slice t k l(w2n hp)).
{ apply(frame_key_slice s t p res k l (w2n hp)(fun a=>w2n a<lo \/w2n hp<w2n a+8) Run Slice).
- intros a Miss;apply Away;lia.
- intros a A Bad;pose proof(Keys n In Kind k l K L a A);pose proof(nibble_word_extent k l hp a Al(proj1 Slice)A);lia. }
destruct New as(Fit & Bytes);split;[lia|exact Bytes].
- intros n In Kind k l K L;rewrite Header in K,L by(assumption || lia);exact(Keys n In Kind k l K L).
Qed.
End Qz924.

Module Qz925.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz8eb Qz8e6 Qz8e9 Qz8ea.
Import Qz8ec.
Import Qz923 Qz924 Qz921.
Import alignment.
Import Qz91d Qz91e Qz8aa Qz893.
Definition indexed_path_witness {F}(s:state 64 F)h hp out dst root sec live kinds:=
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition encoded_index_paths {F}(s:state 64 F) h:=exists hp out dst root sec live kinds key len,
indexed_path_witness s h hp out dst root sec live kinds /\FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n h+16<=w2n key /\aligned 3 key /\trie_blocks(w2n key)live kinds /\graph_key_buffer s(w2n hp)live kinds key len.
Lemma encoded_index_paths_valid {F}(s:state 64 F) h:encoded_index_paths s h ->indexed_path_graph s h.
Proof. intros(hp & out & dst & root & sec & live & kinds & key & len & Graph & _).
exists hp,out,dst,root,sec,live,kinds;exact Graph. Qed.
Theorem indexed_path_key_binding {F}(start st before:state 64 F) handle:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_body st ->
has_word st(strlit "m")handle ->indexed_path_graph st handle ->
child_run setter_body st setter_root_site before ->
has_word before(strlit "m")handle /\encoded_index_paths before handle.
Proof.
intros M B Site Hm (hp & out & dst & root & sec & live & kinds & Hp & Out & Index & Room & Low & Idx & Above & Handle & Blocks & Graph & Valid & Paths & Keys) Edge.
assert(Nodes:forall n,live n ->key_workspace_end out<=w2n n) by(intros n In;specialize(Above n In);lia).
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site) as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64) by(pose proof(w2n_lt hp);lia).
pose proof(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out) as Transfer.
destruct(setter_handle_footprint handle root sec hp out Room Low) as(Fh & Ph).
destruct(indexed_graph_key_footprint hp kinds live out Blocks Nodes) as(Ft & Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec) as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Graph Exec) as TreeZ.
destruct(trie_key_encoding entry z hp n val C Hp Lim En Fit Exec) as(hashed & More & (Ret & Next & NextCap & Slice) & _).
pose proof(full_globals_sound (strlit "mpt_key_scratch") _ (preserves_key_sound _ 16) _ (proj1 key_preserves_workspaces) entry z _ C Exec) as KeyG.
pose proof(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound _ 16) _ (proj2 key_preserves_workspaces) entry z _ C Exec) as HashG.
destruct(setter_site_heap start st setter_body M B eq_refl Site) as(actual & HH & _ & _ & Al);rewrite Hp in HH;injection HH as <-.
assert(Window:forall a,w2n handle+16<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=word_points_to a(memory st a)).
assert(Foot:owned_below frame hp) by(intros x ->;exact Hi).
assert(Safe:hash_permissions frame sponge_state_address sponge_pad_address out).
{ apply above_key_workspace;intros x ->;lia. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
destruct(frame_existing_path_region entry z(w2n handle+16)hp (w2n(heap_next hp(n2w(2*key_words hashed n)))) kinds live _ _ Al ltac:(lia)
Blocks Above Paths Keys Exec Window) as(New & High).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
exists (heap_next hp(n2w(2*key_words hashed n))),out,dst,root,sec,live,kinds,hp,(n2w(2*key_words hashed n)).
split;[change(indexed_path_witness z handle (heap_next hp(n2w(2*key_words hashed n))) out dst root sec live kinds);unfold indexed_path_witness|].
2:{ split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite Ret;reflexivity|split;[exact Room|split;[exact Al|split;[exact Blocks|]]]].
apply(allocated_graph_key _ (w2n hp));[lia|exact Al|apply w2n_lt|exact Blocks|exact Slice]. }
split;[exact Next|split;[rewrite HashG;exact Out|split;[rewrite KeyG;exact Index|]]].
split;[lia|split;[exact Low|split;[exact Idx|split;[exact Above|split;[exact HandZ|split;[destruct Blocks as(Fits & Sep);split;[intros n0 In;specialize(Fits n0 In);lia|exact Sep]|exact(conj TreeZ(conj Valid(conj New High)))]]]]]].
Qed.
End Qz925.

Module Qz926.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8d9 Qz8dc Qz8d2.
Import Qz8df.

Import Qz8de.
Import Qz8e0 Qz5eb Qz99 Qz2c1 Qz1d1 Qz8e3 Qz303 Qzc7 Qz1e2.
Import Qz8e6.
Import Qz8eb Qz8ec Qz8e7 Qz8ea Qz8e9.
Import Qz923 Qz925 Qz91d Qz91e.
Definition path_returned_root {F}(s:state 64 F) h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F) h:=exists r,has_word s(strlit "m")h /\has_word s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F) h ret:path_replacement s h ->evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys) E.
destruct(setter_store_trace s t h r ret H R E) as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _) as[->|Ne];[lia|reflexivity]. }
destruct(frame_high_paths s t(w2n h+16)(w2n hp) kinds live setter_update_tail (Some(panSem.Return ret)) ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys E Away) as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _) as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _) as[->|];[|reflexivity].
pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as A.
destruct(structural_word_in_block (kinds n)n h ltac:(pose proof(w2n_lt hp);lia) Edge);exfalso;lia.
Qed.
End Qz926.

Module Qz927.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8bc Qz101 Qz734 Qza1 Qz385 Qz344 Qz1d0 Qz22 Qzf3 Qz1f Qz2c0 Qzc4 Qz5cd Qz899.
Import Qz8be Qz8b5 Qzb1 Qz102 Qz735 Qz343 Qz70 Qz885 Qz8c0 Qz8bf Qz87e.
Import Qz8c8 Qz99 Qz3d4.
Import Qzc7 Qz9d Qz1e2.
Lemma assigned_rethrow_exit {F} dst f args eid key fn cleanup(s t:state 64 F) r:
evaluate(panLang.Call(Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key fn cleanup))))f args,s)=(r,t) ->
normal_or_return r ->exists vs p ls rt val u,OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\r=None /\t=set_var dst val(set_locals(locals s)u).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(OPT_MMAP _ _) as[vs|] eqn:A;
[destruct(lookup_code _ _ _) as[[p [ls rt]]|] eqn:L|];try(intros[= <- <-];contradiction).
destruct(clock s=?0);[intros[= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_)) as[[z|]u] eqn:E;[destruct z|];try(intros[= <- <-];contradiction).
- destruct(negb _);[intros[= <- <-];contradiction|];destruct(is_valid_value _ _ _ _);[intros[= <- <-] _;eauto 12|intros[= <- <-];contradiction].
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try(intros[= <- <-];contradiction).
destruct(_ && _)%bool;[intros H G;exfalso;eapply releasing_handler_exit;eassumption|intros[= <- <-];contradiction].
Qed.
Lemma released_other_globals {F}(s t:state 64 F) args:
code s=guest_table ->evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")args,s)=(None,t) ->
locals t=locals s /\memory t=memory s /\forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C E;destruct(ordinary_call_exit _ _ _ _ _ E I) as(vs & p & ls & rt & v & u & Args & L & Run & _ & ->).
rewrite C in L;assert(L0:=L);unfold lookup_code in L;rewrite release_lookup in L;destruct(_ && _)%bool eqn:Sh in L;[|discriminate L].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;inversion Types;subst.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst end.
match goal with H:snd _=shape_of ?x |- _=>destruct(shaped_one x(eq_sym H)) as[sp ->] end.
destruct(release_result _ _ _ s u _ _ L0 Run) as(Gl & Mem);split;[reflexivity|split;[exact Mem|]].
intros k Ne;change(FLOOKUP(globals u)k=FLOOKUP(globals s)k);rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz927.

Module Qz928.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8bc Qz9d Qz101 Qz734 Qza1 Qz385 Qz344 Qz1d0 Qz22 Qzf3 Qz1f Qz2c0 Qzc4 Qz5cd Qz899.
Import Qz8be Qz8b5 Qzb1 Qz102 Qz735 Qz343 Qz70 Qz885 Qz8c0 Qz8bf Qz87e.
Import Qz8c8 Qz99 Qz3d4.
Theorem null_delete_descent_values {F}(s mid:state 64 F):has_word s(strlit "node")(n2w 0) ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->memory mid=memory s /\globals mid=globals s /\has_word mid(strlit "res")(n2w 0) /\eval mid stack_guard=Some(ValWord(n2w 0)).
Proof.
intros Null Run;set(entry:=delete_start s) in *.
assert(Top:has_word entry top_key(n2w 0)) by reflexivity.
assert(Node:has_word(dec_clock entry)(strlit "node")(n2w 0)) by(unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Null).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval entry descent_guard) as[[[w]| |]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:Side;[|injection Run as <-;repeat split;reflexivity];destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(erase_step,dec_clock entry)) as[[r|]u] eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row) as Ord;destruct r;try contradiction;discriminate Run.
- rewrite(null_delete_row _ _ Node Row) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
lazymatch type of Run with context[eval ?st descent_guard]=>assert(Off:eval st descent_guard=Some(ValWord(n2w 0))) by reflexivity;rewrite Off in Run end.
injection Run as <-;repeat split;reflexivity.
Qed.
Theorem empty_delete_body {F}(s t:state 64 F) ret:
has_word s(strlit "node")(n2w 0) ->evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t=memory s /\globals t=globals s.
Proof.
intros Nd E;do 3 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Next & ->);injection Read as <-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s)) as[[o|]u] eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(null_delete_descent_values s u Nd D) as(Mem & G & Res & Off).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p)) in E end;cbn [evaluate_body] in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin)) in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))(n2w 0) ret Res E) as(-> & ->);auto.
Qed.
End Qz928.

Module Qz929.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8bc Qz101 Qz734 Qza1 Qz385 Qz344 Qz1d0 Qz22 Qzf3 Qz1f Qz2c0 Qzc4 Qz5cd Qz899.
Import Qz8be Qz8b5 Qzb1 Qz102 Qz735 Qz343 Qz70 Qz885 Qz8c0 Qz8bf Qz87e.
Import Qz8c8 Qz99 Qz3d4.
Import Qzc7 Qz9d Qz1e2.
Import Qz927 Qz928 Qzb0 Qz2c1.
Theorem empty_delete_wrapper {F}(s t:state 64 F) ret:code s=guest_table ->has_word s(strlit "node")(n2w 0) ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t=memory s /\forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")(n2w 0)) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_delete_body entry finish rv N Inner) as(-> & Mem & Gl).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")(n2w 0)) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))(n2w 0)ret Res Return) as(-> & ->).
split;[reflexivity|split;[change(memory u=memory s);rewrite Memory;exact Mem|]].
intros k Ne;change(FLOOKUP(globals u)k=FLOOKUP(globals s)k);rewrite(Globals k Ne);change(FLOOKUP(globals finish)k=FLOOKUP(globals s)k);rewrite Gl;reflexivity.
Qed.
End Qz929.

Module Qz92a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz929 Qz8e8.
Import Qz8eb.
Import Qz926 Qz924 Qz923.
Lemma path_result_at_writeback {F}(s:state 64 F) h r:
has_word s(strlit "m")h ->has_word s(strlit "root")r ->path_returned_root s h r ->path_replacement s h.
Proof. intros H R Own;exists r;auto. Qed.
Lemma path_delete_empty_update {F}(start s t:state 64 F) h:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->indexed_path_graph s h ->
evaluate(setter_delete,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_delete_wrapper entry z v (path_code _ _ (proj1 M) _ _ Visit) N Run) as(-> & Mem & G).
destruct Own as(hp & out & dst & old & sec & live & kinds & Ptr & Hash & Key & Room & Low & Index & Above & Handle & Blocks & Graph & Valid & Paths & Keys).
destruct(frame_high_paths entry z(w2n h+16)(w2n hp) kinds live _ _ ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys Run ltac:(intros a _;rewrite Mem;reflexivity)) as(New & High).
eapply(path_result_at_writeback _ h (n2w 0));[| |change(path_returned_root z h(n2w 0))];[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
exists hp,out,dst,sec,live,kinds;rewrite Mem,(G (strlit "heap_ptr") ltac:(discriminate)),(G (strlit "mpt_hash_scratch") ltac:(discriminate)),(G (strlit "mpt_key_scratch") ltac:(discriminate)).
split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Index|split;[exact Above|split;[exact(proj2 Handle)|split;[exact Blocks|split;[exact Graph|split;[left;reflexivity|exact(conj New High)]]]]]]]]]]].
Qed.
End Qz92a.

Module Qz92b.
Import alignment.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8d9 Qz8dc Qz8d2.
Import Qz8df.

Import Qz8de.
Import Qz8e0 Qz5eb Qz99 Qz2c1 Qz1d1 Qz8e3 Qz303 Qzc7 Qz1e2.
Import Qz8e6.
Import Qz8eb Qz8ec Qz8e7 Qz8ea Qz8e9.
Import Qz923 Qz91e.
Import Qz91f Qz921 Qz925 Qz91d Qz8aa.
Definition indexed_buffer {F}(s:state 64 F) h key len:=exists hp out dst root sec live kinds,
indexed_path_witness s h hp out dst root sec live kinds /\graph_key_buffer s(w2n hp)live kinds key len /\
forall a,nibble_cells key(w2n len)a ->w2n h+16<=w2n a.
Lemma encoded_index_buffer {F}(s:state 64 F) h:encoded_index_paths s h ->
exists key len,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\indexed_buffer s h key len.
Proof.
intros(hp & out & dst & root & sec & live & kinds & key & len & Layout & Pair & Low & Al & Blocks & Data).
exists key,len;split;[exact Pair|exists hp,out,dst,root,sec,live,kinds;split;[exact Layout|split;[exact Data|]]].
intros a(j & In & ->);destruct Data as([Zero|(Fit & _)] & _).
- subst len;change(j<0) in In;lia.
- unfold byte_align;rewrite w2n_align;change(w2n h+16<=w2n(key+n2w j)%w/8*8).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia). apply aligned_iff in Al;change(w2n key mod 8=0) in Al;lia.
Qed.
Lemma indexed_buffer_suffix {F}(s:state 64 F) h key len off:indexed_buffer s h key len ->off<=w2n len ->
indexed_buffer s h(key+n2w off)%w(n2w(w2n len-off):word64).
Proof.
intros(hp & out & dst & root & sec & live & kinds & Layout & Data & Low) B.
exists hp,out,dst,root,sec,live,kinds;split;[exact Layout|split;[exact(borrowed_graph_key_suffix s(w2n hp) live kinds key len off(w2n_lt hp)Data B)|]].
intros a(j & I & ->);apply Low;exists(off+j);split;[rewrite w2n_n2w,N.mod_small in I by(pose proof(w2n_lt len);lia);lia|f_equal;rewrite <-word_add_n2w;word_ring].
Qed.
Theorem fresh_upper_path_cells {F}(s t:state 64 F) (h base:word 64) size kind live kinds ret:
trie_blocks(w2n base)live kinds ->path_cells_above s(w2n h+16)live kinds ->
fresh_node s t base size ret ->
(path_block kind -> forall k l,memory t(base+n2w 32)%w=Word k ->memory t(base+n2w 40)%w=Word l ->
forall a,nibble_cells k(w2n l)a ->w2n h+16<=w2n a) ->
path_cells_above t(w2n h+16)(fun n=>live n \/n=base)(extended_kind kinds base kind).
Proof.
intros Blocks Above (_ & _ & _ & _ & Away) New n In Kind k l K L;unfold extended_kind in Kind;destruct(decide(n=base)) as[->|Ne];[exact(New Kind k l K L)|].
destruct In as[In|Bad];[|contradiction]. pose proof(proj1 Blocks n In) as Fit.
assert(Room:w2n n+48<=w2n base) by(destruct Kind as[E|E];rewrite E in Fit;cbn in Fit;lia).
assert(Lo:forall off,off<=40 ->outside_allocation base size(n+n2w off)%w) by(intros off B;left;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia).
rewrite Away in K,L by(apply Lo;lia);exact(Above n In Kind k l K L).
Qed.
End Qz92b.

Module Qz92c.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz8f0 Qz91f Qz91e Qz920 Qz921 Qz922.
Lemma publish_path_storage {F}(s t:state 64 F) p ret base size live kinds key len:
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t base size ret ->
graph_key_buffer s(w2n base)live kinds key len ->
memory t(base+n2w 32)%w=Word key ->memory t(base+n2w 40)%w=Word len ->
path_storage t base(w2n base)live kinds.
Proof.
intros Run Fresh (Slice & Disj) P L;exists key,len;split;[exact P|split;[exact L|split;[|exact Disj]]].
destruct Slice as[Zero|Data];[left;exact Zero|right;eapply fresh_frames_backing_slice;eassumption].
Qed.


Theorem leaf_preserves_separated_paths {F}(start s t:state 64 F) base kinds live nib len ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_leaf)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->separated_graph_paths s(w2n base)live kinds ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
graph_key_buffer s(w2n base)live kinds nib len ->evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
let hi:=w2n(heap_next base(n2w 64)) in let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base leaf_block in
trie_blocks hi more ks /\holds(trie_graph_assertion ks more)(memory t) /\separated_graph_paths t hi more ks.
Proof.
intros M B At Hp Blocks Graph Old Ni Len Pt Vl Slice Run;cbn zeta.
destruct(fresh_leaf_graph start s t base kinds live nib len ptr size ret M B At Hp Blocks Graph Ni Len Pt Vl Run) as(New & Edges).
split;[exact New|split;[exact Edges|]].
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_leaf) M B eq_refl At) as(base' & Hp' & _ & Cap & _).
rewrite Hp in Hp';injection Hp' as <-;pose proof(path_code _ _ (proj1 M) _ _ At) as Code.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh s t base ret Code Hp Cap Sc Run) as Fresh.
eapply(fresh_separated_graph_paths s t _ ret base 64 leaf_block kinds live Blocks Old Run Fresh).
intros _;destruct(published_leaf_key_fields s t base nib len ptr size ret Code Hp Cap Ni Len Pt Vl Run) as(P & L).
exact(publish_path_storage s t _ ret base 64 live kinds nib len Run Fresh Slice P L).
Qed.
End Qz92c.

Module Qz92d.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Theorem path_leaf_result {F}(start s t:state 64 F) h nib nlen ptr len ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_leaf)s ->
indexed_buffer s h nib nlen ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Own Ni Nl V L E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp & Ptr & _ & Lim & _).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh s t hp ret (path_code _ _ (proj1 M) _ _ At) Ptr Lim Sc E) as Fresh.
destruct Own as(hp0 & out & dst & old & sec & live & kinds & Layout & Data & LowBytes).
destruct Layout as(Hp & Hash & Key & Room & Low & IndexLow & Above & Handle & Blocks & Graph & Valid & Paths & Keys).
rewrite Ptr in Hp;injection Hp as <-.
destruct(leaf_preserves_separated_paths start s t hp kinds live nib nlen ptr len ret M B At Ptr Blocks Graph Paths Ni Nl V L Data E) as(More & New & Sep).
destruct(published_leaf_key_fields s t hp nib nlen ptr len ret (path_code _ _ (proj1 M) _ _ At) Ptr Lim Ni Nl V L E) as(NF & LF).
assert(High:path_cells_above t(w2n h+16)(fun n=>live n \/n=hp)(extended_kind kinds hp leaf_block)).
{ apply(fresh_upper_path_cells s t h hp 64 leaf_block live kinds ret Blocks Keys Fresh).
intros _ k l K Len;rewrite NF in K;rewrite LF in Len;injection K as <-;injection Len as <-;exact LowBytes. }
destruct Fresh as(Ret & Size & Limit & G & Outside).
exists hp;split;[exact Ret|].
exists(heap_next hp(n2w 64)),out,dst,sec,(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block);rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact Hash|split;[exact Key|split;[lia|split;[exact Low|split;[exact IndexLow|]]]]]].
split;[intros n [In| ->];[exact(Above n In)|exact Room]|].
split;[rewrite Outside;[exact(proj2 Handle)|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact More|split;[exact New|split;[right;right;reflexivity|exact(conj Sep High)]]].
Qed.
End Qz92d.

Module Qz92e.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.
Import Qz92b Qz926 Qz92d Qz891.
Import asm.
Definition row_buffer {F}(s:state 64 F) h:=exists key len level,has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\w2n level<=w2n len /\indexed_buffer s h key len.
Definition null_leaf_args:list(exp 64):=[Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")];Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")];Var Local(strlit "vptr");Var Local(strlit "vlen")].
Theorem assigning_path_leaf {F}(start s t:state 64 F) h dst:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
row_buffer s h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
exists r,has_word t dst r /\path_returned_root t h r.
Proof.
intros M B Site (key & len & level & K & L & Lv & Bound & Buffer) E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
unfold null_leaf_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite K,Lv,L in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[ptr|],(FLOOKUP(locals s)(strlit "vlen")) as[size|];try discriminate Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ptr;size]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H
| H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with S:One=shape_of ?val |- _=>let w:=fresh "word" in destruct(shaped_one val(eq_sym S)) as(w & ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:has_word entry(strlit "nib")(key+level)%w /\has_word entry(strlit "nlen")(len-level)%w)
by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Sc(strlit "vptr") ltac:(cbn;tauto)) as(p & Pt);destruct(Sc(strlit "vlen") ltac:(cbn;tauto)) as(l & Vl).
pose proof(indexed_buffer_suffix s h key len(w2n level)Buffer Bound) as Suffix;rewrite n2w_w2n in Suffix.
rewrite <-(word_sub_w2n len level) in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(path_leaf_result start entry z h (key+level)%w (len-level)%w p l v M B At Suffix (proj1 Ni) (proj2 Ni) Pt Vl Leaf) as(r & -> & Ready).
exists r;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End Qz92e.

Module Qz92f.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz92e Qz92b Qz923 Qz926.
Lemma row_buffer_assign {F}(s:state 64 F) h name v:
name<>strlit "key" ->name<>strlit "klen" ->name<>strlit "level" ->row_buffer s h ->row_buffer(set_var name v s)h.
Proof.
intros A B C(k & l & lv & K & L & V & Le & Key);exists k,l,lv;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;auto 6.
Qed.
Lemma returned_path_frame {F}(s t:state 64 F) h r p res:
path_returned_root s h r ->evaluate(p,s)=(res,t) ->memory t=memory s ->globals t=globals s ->path_returned_root t h r.
Proof.
intros(hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & H & Blocks & Graph & Ch & Paths & Keys) Run Mem G.
destruct(frame_high_paths s t(w2n h+16)(w2n hp)kinds live p res ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys Run ltac:(intros;rewrite Mem;reflexivity)) as(New & High).
exists hp,out,dst,sec,live,kinds;rewrite G,Mem;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj H(conj Blocks(conj Graph(conj Ch(conj New High)))))))))))).
Qed.
Definition path_null_row_result {F}(t:state 64 F) h:=exists r,has_word t(strlit "result")r /\path_returned_root t h r /\inactive(strlit "go")t.
Lemma path_null_relink {F}(s t:state 64 F) h r:code s=guest_table ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "r")r ->
path_returned_root s h r ->inactive(strlit "go")s ->evaluate(insert_tail,s)=(None,t) ->path_null_row_result t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E) as(u & Write & Rotate).
unfold write_parent_link in Write;pose proof(branch_guard s _ (n2w 0)(n2w 0) Slot) as G.
rewrite(take_true _ _ _ _ G) in Write;rewrite(assign_from_word _ _ _ _ _ R Write) in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry) in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl en t None C Rotate) as Obs.
exists r;split;[unfold has_word;rewrite(framed_sound (strlit "result") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact(returned_path_frame en t h r rotate_cursor None Ready Rotate (f_equal fst Obs) (f_equal snd Obs))|].
unfold inactive,has_word;rewrite(framed_sound (strlit "go") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition path_null_row_step {F}(start:state 64 F) h p:=forall s t,reached Qz15.entry_call start p s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->row_buffer s h ->
evaluate(p,s)=(None,t) ->path_null_row_result t h.
Lemma path_null_row_decl {F}(start:state 64 F) h k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->
path_null_row_step start h p ->path_null_row_step start h(Dec k sh e p).
Proof.
intros N S G R K L V Next s t At Node Slot Own E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & z & _ & Site & Run & ->).
destruct(Next _ _ Site ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (row_buffer_assign _ _ _ v K L V Own) Run) as(r & Res & Ready & Off).
exists r;split;[now apply leave_word|split;[exact Ready|apply leave_word;assumption]].
Qed.
Theorem path_null_indexed_row {F}(start:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->path_null_row_step start h insert_row.
Proof.
intros M B;unfold insert_row,outer_step;cbn [first_loop function_body guestFn__mpt_insert_node body].
do 4 (apply path_null_row_decl;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);
destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")(n2w 0)) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _ (n2w 0)(n2w 0) Nd) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test)) as Leaf.
assert(Ref:row_buffer en h) by(eapply row_buffer_assign;[discriminate|discriminate|discriminate|exact Own]).
destruct(assigning_path_leaf start en last h (strlit "r") M B Leaf Ref Choice) as(r & R & Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
apply(path_null_relink last t h r);[rewrite Code;exact(path_code _ _ (proj1 M) _ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "slot") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "go") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz92f.

Module Qz930.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz8eb.
Import Qz92e Qz92f Qz926.
Lemma one_path_insertion_row {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
row_buffer s h ->evaluate(While descent_guard insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At Nd Slot Go Own E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz15.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(path_null_indexed_row start h M B (dec_clock s) u Site Nd Slot Own Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem path_empty_insertion {F}(start s t:state 64 F) h ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")(n2w 0) ->row_buffer s h ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Nd Own Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:row_buffer entry h) by(unfold entry;apply row_buffer_assign;[discriminate|discriminate|discriminate|];apply row_buffer_assign;[discriminate|discriminate|discriminate|];apply row_buffer_assign;[discriminate|discriminate|discriminate|exact Own]).
destruct(one_path_insertion_row start entry u h M B Site N ltac:(reflexivity) ltac:(reflexivity) Buf Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qz930.

Module Qz931.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz8e8 Qz8eb.
Import Qz92a Qz926 Qz92b Qz925 Qz92e Qz930.
Lemma path_insert_empty_update {F}(start s t:state 64 F) h:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->encoded_index_paths s h ->
evaluate(insert_set_call,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[p|],(FLOOKUP(locals s)(strlit "vlen")) as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:row_buffer entry h).
{ exists key,len,(n2w 0);unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
destruct(path_empty_insertion start entry z h v M B Visit N Key Run) as(r & -> & Ready).
eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qz931.

Module Qz932.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz8e8.

Import Qz8eb.
Import Qz926 Qz925 Qz92a Qz931.


Lemma empty_path_arm {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start setter_update_arm s ->has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->
encoded_index_paths s h ->evaluate(setter_update_arm,s)=(None,t) ->path_replacement t h.
Proof.
intros M B Site Handle Root Forest E.
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g) in * end.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate E.
assert(Parent:reached Qz15.entry_call start(If guard setter_delete insert_set_call)s) by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G)) as At.
destruct(negb _) eqn:Side.
- exact(path_delete_empty_update start s t h M B At Handle Root (encoded_index_paths_valid s h Forest) E).
- exact(path_insert_empty_update start s t h M B At Handle Root Forest E).
Qed.
End Qz932.

Module Qz933.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qzb0.
Import Qz8ef Qz8ee.
Import Qz706 Qz730.
Import Qz8c1 Qz101 Qz8a Qzb1 Qza1.
Definition delete_leaf_arm:=match kind_dispatch with If _ p _=>p|_=>panLang.Skip end.
Lemma normal_optional {F} g p(s t:state 64 F):evaluate(If g p panLang.Skip,s)=(None,t) ->evaluate(p,s)=(None,t) \/t=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g) as[[[w]| |]|];try discriminate;destruct(negb _);[auto|rewrite(evaluate_eqn panLang.Skip);intros[= <-];auto].
Qed.
Lemma leaf_delete_value {F}(s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(delete_leaf_arm,s)=(None,t) ->
has_word t(strlit "res")node \/has_word t(strlit "res")(n2w 0).
Proof.
intros C N E;destruct(seq_done _ _ _ _ E) as(mid & A & B).
rewrite(assign_from_word _ _ _ _ _ N A) in B.
apply normal_optional in B as[Cmp| ->];[|left;reflexivity].
destruct(normal_bind _ _ _ _ _ _ _ Cmp) as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Choice & ->).
apply normal_optional in Choice as[Zero| ->].
- destruct(assignment_state _ _ _ _ Zero) as(w & [= <-] & ->);right;apply leave_word;[discriminate|reflexivity].
- left;apply leave_word;[discriminate|];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz933.

Module Qz934.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz9c.
Theorem store_graph_child {F}(s t:state 64 F) limit kinds live parent cell child a rhs:
trie_blocks limit live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live parent ->w2n parent<w2n cell ->w2n cell<w2n parent+trie_block_bytes(kinds parent) ->
live_child live child ->eval s a=Some(ValWord cell) ->eval s rhs=Some(ValWord child) ->
evaluate(panLang.Store a rhs,s)=(None,t) ->holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros(Fit & Apart) Graph Parent Lo Hi Child A R E.
destruct(stored_word s t a rhs cell child A R E) as(_ & New & Other).
assert(Keep:forall x,live_child live(theWord(memory s x)) ->live_child live(theWord(memory t x))).
{ intros x Old;destruct(decide(x=cell)) as[->|Ne];[rewrite New;exact Child|rewrite Other by exact Ne;exact Old]. }
intros n In;destruct(Graph n In) as(Tag & Edges);split.
- rewrite Other;[exact Tag|];intro Eq;subst cell;destruct(decide(parent=n)) as[->|Ne];[lia|].
destruct(Apart parent n Parent In Ne) as[Before|After];[lia|].
destruct(kinds n);cbn [trie_block_bytes] in After;lia.
- destruct(kinds n);cbn [stored_edges] in *;try exact I;[apply Keep,Edges|intros i Lt;unfold slot_at;apply Keep;exact(Edges i Lt)].
Qed.
Theorem store_branch_child_graph {F}(s t:state 64 F) limit kinds live parent i child a rhs:
limit<=dimword 64 ->trie_blocks limit live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live parent ->kinds parent=branch_block ->i<16 ->live_child live child ->
eval s a=Some(ValWord (Qz434.slot_address parent i)) ->eval s rhs=Some(ValWord child) ->
evaluate(panLang.Store a rhs,s)=(None,t) ->holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros Limit Blocks Graph P K I16 C A R E;pose proof(proj1 Blocks parent P) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
eapply(store_graph_child s t limit kinds live parent (Qz434.slot_address parent i) child a rhs Blocks Graph P);[| |exact C|exact A|exact R|exact E];
unfold Qz434.slot_address;rewrite frame_slot_offset by lia;try rewrite K;cbn [trie_block_bytes];lia.
Qed.
Theorem store_extension_child_graph {F}(s t:state 64 F) limit kinds live parent child a rhs:
limit<=dimword 64 ->trie_blocks limit live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live parent ->kinds parent=extension_block ->live_child live child ->
eval s a=Some(ValWord (parent+n2w 48)%w) ->eval s rhs=Some(ValWord child) ->
evaluate(panLang.Store a rhs,s)=(None,t) ->holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros Limit Blocks Graph P K C A R E;pose proof(proj1 Blocks parent P) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
eapply(store_graph_child s t limit kinds live parent (parent+n2w 48)%w child a rhs Blocks Graph P);[| |exact C|exact A|exact R|exact E];
rewrite frame_slot_offset by lia;try rewrite K;cbn [trie_block_bytes];lia.
Qed.
End Qz934.

Module Qz935.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz91d Qz8ea.
Import Qz3ed Qz3d4 Qz2c1 Qz91e Qz8e Qz434.
Import Qz923 Qz9c Qz934.
Lemma stored_height_frame {F}(s t:state 64 F) low live kinds writes:
writes_within writes(memory s)(memory t) ->
(forall n,live n ->path_block(kinds n) -> ~writes(n+n2w 32)%w /\ ~writes(n+n2w 40)%w) ->
path_cells_above s low live kinds ->path_cells_above t low live kinds.
Proof. intros W Header Above n In Kind k l K L;destruct(Header n In Kind) as(A & B).
rewrite(W _ A) in K;rewrite(W _ B) in L;exact(Above n In Kind k l K L). Qed.
End Qz935.

Module Qz936.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Definition split_path_pool {F}(s:state 64 F)(h hp:word 64) live kinds:=exists out dst sec,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\
(forall n,live n ->w2n h+16<=w2n n) /\memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\
holds(trie_graph_assertion kinds live)(memory s) /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition split_buffer {F}(s:state 64 F)(h hp:word 64) live kinds key len:=
graph_key_buffer s(w2n hp)live kinds key len /\forall a,nibble_cells key(w2n len)a ->w2n h+16<=w2n a.
Lemma pool_returned_root {F}(s:state 64 F) h root:
path_returned_root s h root <-> exists hp live kinds,split_path_pool s h hp live kinds /\live_child live root.
Proof.
split.
- intros(hp & out & dst & sec & live & kinds & P & O & D & R & L & I & A & S & B & G & Ch & K & H).
exists hp,live,kinds;split;[exists out,dst,sec;repeat first[assumption|split]|exact Ch].
- intros(hp & live & kinds & (out & dst & sec & P & O & D & R & L & I & A & S & B & G & K & H) & Ch).
exists hp,out,dst,sec,live,kinds;repeat first[assumption|split].
Qed.
Lemma fresh_split_buffer {F}(s t:state 64 F) p ret h hp size live kinds kind key len:
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t hp size ret ->split_buffer s h hp live kinds key len ->
split_buffer t h(heap_next hp(n2w size))(fun x=>live x \/x=hp)(extended_kind kinds hp kind)key len.
Proof.
intros Run Fresh ((Data & Away) & Low);split;[split;[|apply prefix_disjoint_fresh;[destruct Data as[->|(Fit & _)];auto|exact Away]]|exact Low].
destruct Data as[Zero|Slice];[left;exact Zero|right].
destruct(fresh_frames_backing_slice s t p ret hp size key len Run Fresh Slice) as(Fit & Bytes).
split;[pose proof(proj1(proj2 Fresh));lia|exact Bytes].
Qed.
Lemma fresh_split_pool {F}(s t:state 64 F) p ret h hp kind live kinds:
let size:=trie_block_bytes kind in let next:=heap_next hp(n2w size) in let more:=fun x=>live x \/x=hp in let ks:=extended_kind kinds hp kind in
split_path_pool s h hp live kinds ->evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t hp size ret ->
trie_blocks(w2n next)more ks ->holds(trie_graph_assertion ks more)(memory t) ->
(path_block kind ->path_storage t hp(w2n hp)live kinds) ->
(path_block kind ->forall k l,memory t(hp+n2w 32)%w=Word k ->memory t(hp+n2w 40)%w=Word l ->forall a,nibble_cells k(w2n l)a ->w2n h+16<=w2n a) ->
split_path_pool t h next more ks.
Proof.
cbn zeta;intros(out & dst & sec & P & O & D & R & L & I & A & Sec & Blocks & Graph & Paths & Keys) Run Fresh New Edges NewData NewHeight.
pose proof(fresh_separated_graph_paths s t p ret hp _ kind kinds live Blocks Paths Run Fresh NewData) as All.
pose proof(fresh_upper_path_cells s t h hp _ kind live kinds ret Blocks Keys Fresh NewHeight) as High.
destruct Fresh as(_ & Size & _ & G & Outside);exists out,dst,sec;rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact O|split;[exact D|split;[lia|split;[exact L|split;[exact I|]]]]]].
split;[intros n [In| ->];[exact(A n In)|exact R]|].
split;[rewrite Outside;[exact Sec|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|exact(conj New(conj Edges(conj All High)))].
Qed.
End Qz936.

Module Qz937.
Import alignment.
Import Qz96.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz1d5.
Import Qz916 Qz351 Qz509 Qzcc.
Import Qz917.
Import Qz90c.
Import Qz545 Qz919.
Import Qz91a Qz61d.
Import Qz8aa Qz3c6 Qz398.
Import Qz91b Qz91c.
Import Qz8e9 Qz8f1.
Import Qz91d Qz8ea.
Import Qz3ed Qz3d4 Qz2c1 Qz91e Qz8e Qz434.
Import Qz923 Qz9c Qz934.
Import Qz935.
Definition node_changed (n:word 64)(offsets:list N)(a:word 64):=exists off,List.In off offsets /\a=(n+n2w off)%w.
Theorem frame_live_node_writes {F}(s t:state 64 F) limit low kinds live n offsets p res:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds n) /\(path_block(kinds n) ->off<>32 /\off<>40)) ->
separated_graph_paths s limit live kinds ->path_cells_above s low live kinds ->
evaluate(p,s)=(res,t) ->writes_within(node_changed n offsets)(memory s)(memory t) ->
separated_graph_paths t limit live kinds /\path_cells_above t low live kinds.
Proof.
intros Lim Blocks In Offset Paths High Run W.
assert(Cells:forall a,node_changed n offsets a ->live_node_cell live kinds a).
{ intros a(off & Ch & ->);destruct(Offset off Ch) as(Size & Safe);exact(proj1(node_offset_frame live kinds limit n off Lim Blocks In Size Safe)). }
assert(Header:forall x,live x ->path_block(kinds x) -> ~node_changed n offsets(x+n2w 32)%w /\ ~node_changed n offsets(x+n2w 40)%w).
{ intros x L K;split;intros(off & I & Eq);destruct(Offset off I) as(Size & Safe);
destruct(proj2(node_offset_frame live kinds limit n off Lim Blocks In Size Safe)x L K);contradiction. }
exact(conj(separate_paths_frame s t limit live kinds p res _ Run W Cells Header Paths)(stored_height_frame s t low live kinds _ W Header High)).
Qed.
End Qz937.

Module Qz938.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz706 Qz730.
Import Qz926 Qz937 Qz91d Qz3c6.
Theorem invalidate_path_result {F}(s t:state 64 F) h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->path_returned_root t h node /\memory t node=memory s node /\locals t=locals s.
Proof.
intros C (hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & [Z|In] & Paths & High) Nz N E;[contradiction|].
destruct(invalidate_call_words s t node C N E) as(G & Store).
destruct(invalidate_footprint s t node C N E) as(Loc & Away).
pose proof(proj1 Blocks node In) as Fit;pose proof(w2n_lt hp) as Limit.
assert(Size:32<=trie_block_bytes(kinds node)) by(destruct(kinds node);cbn;lia).
assert(Tag:forall n,live n ->memory t n=memory s n).
{ intros n Ln;apply Away;intro Eq;pose proof(f_equal w2n Eq) as V;rewrite frame_slot_offset in V by lia;
destruct(decide(n=node)) as[->|Ne];try lia;destruct(proj2 Blocks n node Ln In Ne);lia. }
assert(Post:holds(trie_graph_assertion kinds live)(memory t)).
{ assert(Child:forall a,live_child live(theWord(memory s a)) ->live_child live(theWord(memory t a))).
{ intros a Old;rewrite Store;destruct(decide _);[left;reflexivity|exact Old]. }
intros n Ln;destruct(Graph n Ln) as(T & Edges);split;[rewrite Tag by exact Ln;exact T|].
destruct(kinds n);cbn [stored_edges] in *;try exact I;[apply Child,Edges|intros i Lt;apply Child,(Edges i Lt)]. }
assert(Offs:forall off,List.In off [8;16;24] ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[<-|[]]]];split;try lia;intros;split;discriminate. }
assert(W:writes_within(node_changed node [8;16;24])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 8|exists 16|exists 24];split;try exact Eq;cbn;tauto. }
destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live node [8;16;24] invalidate_site None ltac:(lia) Blocks In Offs Paths High E W) as(New & After).
split;[|exact(conj(Tag node In)Loc)].
exists hp,out,dst,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj(or_intror In)(conj New After))))].
rewrite Away;[exact Secure| | |];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;specialize(Above node In);lia.
Qed.
End Qz938.

Module Qz939.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz933 Qz102 Qz8e.
Import Qz936 Qz92f Qz938 Qz926.
Lemma stored_delete_arm {F}(s t:state 64 F) h node:
code s=guest_table ->has_word s(strlit "node")node ->path_returned_root s h node ->evaluate(delete_leaf_arm,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl s t None C E) as Obs.
pose proof(returned_path_frame s t h node delete_leaf_arm None Own E (f_equal fst Obs)(f_equal snd Obs)) as Ready.
destruct(leaf_delete_value s t node C N E) as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply pool_returned_root in Ready as(hp & live & ks & Pool & _);apply pool_returned_root;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Theorem stored_leaf_delete_row {F}(s t:state 64 F) h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
has_word s(strlit "node")node ->has_word s(strlit "top")(n2w 0) ->evaluate(erase_step,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Choice).
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Ne:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node (n2w 0) Ne) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(take_false _ _ _ _ G) in Choice.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) Choice) as(val & z & Read & _ & Run & ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1)) by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite <-Tag;destruct(memory s node);reflexivity).
pose proof(node_field_value entry node 0 (n2w 1) val Ne Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
destruct(seq_done _ _ _ _ Rest) as(u & W & Arm).
assert(Nn:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(invalidate_path_result en u h node C Own Nz Nn W) as(Post & Mem & Loc).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Nn).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Arm.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm) as(r & R & Ready).
exists r;split;[apply leave_word;[discriminate|exact R]|split;[exact Ready|split]].
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "go") delete_leaf_arm eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "top") delete_leaf_arm eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End Qz939.

Module Qz93a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Theorem split_allocated_branch {F}(start s t:state 64 F) h hp live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_branch)s ->
split_path_pool s h hp live kinds ->evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=hp in let ks:=extended_kind kinds hp branch_block in let next:=heap_next hp(n2w 176) in
ret=ValWord hp /\split_path_pool t h next more ks /\
forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len.
Proof.
intros M B Site Pool Run;cbn zeta.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl Site) as(base & Ptr & _ & Cap & Al);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(branch_fresh s t hp ret(path_code _ _ (proj1 M) _ _ Site) Hp Cap Al Run) as Fresh.
destruct(branch_constructor_graph start s t hp kinds live ret M B Site Hp Blocks Graph Run) as(New & Post).
split;[exact(proj1 Fresh)|split;[|intros; eapply fresh_split_buffer;eassumption]].
apply(fresh_split_pool s t _ ret h hp branch_block live kinds Pool Run Fresh New Post);intros[Bad|Bad];discriminate.
Qed.
Theorem split_allocated_leaf {F}(start s t:state 64 F) h hp live kinds key len ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_leaf)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds key len ->
has_word s(strlit "nib")key ->has_word s(strlit "nlen")len ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=hp in let ks:=extended_kind kinds hp leaf_block in let next:=heap_next hp(n2w 64) in
ret=ValWord hp /\split_path_pool t h next more ks /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next more ks k l.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Pt Sz Run;cbn zeta.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl Site) as(base & Ptr & _ & Cap & Al);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct(fresh_leaf_graph start s t hp kinds live key len ptr size ret M B Site Hp Blocks Graph Ni Ln Pt Sz Run) as(New & Post).
destruct(published_leaf_key_fields s t hp key len ptr size ret C Hp Cap Ni Ln Pt Sz Run) as(K & L).
split;[exact(proj1 Fresh)|split;[|intros; eapply fresh_split_buffer;eassumption]].
apply(fresh_split_pool s t _ ret h hp leaf_block live kinds Pool Run Fresh New Post).
- intros _;exact(publish_path_storage s t _ ret hp 64 live kinds key len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as <-;injection V as <-;exact Low.
Qed.
End Qz93a.

Module Qz93b.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz937 Qz9c Qz434 Qz934.
Theorem pool_node_change {F}(s t:state 64 F) h hp live kinds node offsets p:
split_path_pool s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)) ->
evaluate(p,s)=(None,t) ->globals t=globals s ->holds(trie_graph_assertion kinds live)(memory t) ->
writes_within(node_changed node offsets)(memory s)(memory t) ->
split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros(out & dst & sec & P & O & D & Room & Low & Idx & Above & Sec & Blocks & Graph & Paths & Keys) In Off Run G Post W.
pose proof(w2n_lt hp) as Lim.
assert(InNode:forall a,node_changed node offsets a ->live_node_cell live kinds a).
{ intros a(i & I & ->);destruct(Off i I) as(Size & Safe);exact(proj1(node_offset_frame live kinds (w2n hp) node i ltac:(lia) Blocks In Size Safe)). }
split.
- destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live node offsets p None ltac:(lia) Blocks In Off Paths Keys Run W) as(New & High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch) as(x & Ix & Le & _);specialize(Above x Ix);rewrite frame_slot_offset in Le by lia;lia].
- intros k l ((Slice & Disj) & Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(frame_key_slice s t p None k l(w2n hp)(node_changed node offsets) Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
Theorem pool_branch_attachment {F}(s t:state 64 F) h hp live kinds br i child a rhs:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->live_child live child ->
eval s a=Some(ValWord(Qz434.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros Pool In K I C A R E;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(store_keeps_bindings _ _ _ _ E) as(_ & G);pose proof(w2n_lt hp) as Cap.
pose proof(store_branch_child_graph s t(w2n hp) kinds live br i child a rhs ltac:(lia) Blocks Graph In K I C A R E) as Post.
apply(pool_node_change s t h hp live kinds br [32+i*8] (panLang.Store a rhs) Pool In);[|exact E|exact G|exact Post|].
- intros off [<-|[]];rewrite K;split;[change(32+i*8+8<=176);lia|intros[B|B];discriminate].
- destruct(stored_word s t a rhs _ _ A R E) as(_ & _ & Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End Qz93b.

Module Qz93c.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Definition split_attachment_post {F}(s t:state 64 F) h hp live kinds br:=exists next more ks,
split_path_pool t h next more ks /\more br /\ks br=branch_block /\locals t=locals s /\
(forall n,live n ->more n /\ks n=kinds n) /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next more ks k l.
Theorem split_terminal_post {F}(s t:state 64 F) h hp live kinds br v vl ptr size:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->has_word s v ptr ->has_word s vl size ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->split_attachment_post s t h hp live kinds br.
Proof.
intros Pool In Kind Br V L Run;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(seq_done _ _ _ _ Run) as(u & A & B).
destruct(terminal_value_frame s u t(w2n hp) kinds live br (strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia) Blocks In Kind Graph Br V L A B) as(Post & G & Loc & Away).
assert(W:Qz3c6.writes_within(Qz937.node_changed br [160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off [160;168] ->off+8<=trie_block_bytes(kinds br) /\(path_block(kinds br)->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(pool_node_change s t h hp live kinds br [160;168] _ Pool In Off Run G Post W) as(End & Keep).
exists hp,live,kinds;split;[exact End|split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]]].
Qed.
Lemma split_buffer_tail {F}(s:state 64 F) h hp live kinds key len:len<>n2w 0 ->
split_buffer s h hp live kinds key len ->
split_buffer s h hp live kinds(key+n2w 1)%w(len-n2w 1)%w.
Proof.
intros Nz(Data & Low).
assert(L:1<=w2n len) by(destruct(N.eq_dec(w2n len)0) as[Z|Ne];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
assert(E:w2n(len-n2w 1)%w=w2n len-1) by(rewrite word_sub_w2n by(apply WORD_LS;exact L);reflexivity).
split;[pose proof(borrowed_graph_key_suffix s(w2n hp)live kinds key len 1(w2n_lt hp)Data L) as T;rewrite <-E,n2w_w2n in T;exact T|].
intros a(i & I & ->);apply Low;exists(1+i);split;[rewrite E in I;lia|f_equal;rewrite <-word_add_n2w;word_ring].
Qed.
End Qz93c.

Module Qz93d.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Theorem split_attached_paths {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(split_attach lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->split_buffer s h hp live kinds key len ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->split_attachment_post s t h hp live kinds br.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & ret & z & u & Args & Look & Enter & Alloc & _ & Site & Write & ->).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "nib")(key+n2w 1)%w /\has_word en(strlit "nlen")(len-n2w 1)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni & Ln & Pt & Sz).
destruct(split_allocated_leaf start en z h hp live kinds _ _ ptr size ret M B Enter Pool (split_buffer_tail s h hp live kinds key len Nz Buf) Ni Ln Pt Sz Alloc) as(-> & New & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Keys:has_word after lf hp /\has_word after(strlit "br")br /\has_word after k key).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf & N & Key).
destruct(Keep key len Buf) as ((Alt & _) & _);destruct Alt as [Bad|(Fit & Bytes)];[contradiction|].
assert(Pos:0<w2n len) by(destruct(N.eq_dec(w2n len)0) as[Z|];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0) in Bytes.
destruct(small_nibble_index after key Bytes) as(i & I & Byte).
pose proof(split_slot_address after _ _ br key i N Key Byte) as Addr.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (FitOld & _) & _).
assert(Old:forall n,live n ->extended_kind kinds hp leaf_block n=kinds n).
{ intros n H;unfold extended_kind;destruct(decide _) as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
destruct(pool_branch_attachment after u h (heap_next hp(n2w 64))(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) br i hp _ (Var Local lf) New (or_introl In) (eq_trans (Old br In) Kind) I (or_intror(or_intror eq_refl)) Addr Leaf Write) as(Post & Frame).
exists (heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block).
split;[exact Post|split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]]].
- destruct(store_keeps_bindings _ _ _ _ Write) as(Loc & _);unfold leave_local;cbn [locals set_locals];rewrite Loc;unfold after;cbn [set_var set_locals locals];apply restore_single.
- split;[intros n H;split;[left|apply Old];exact H|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.
Theorem split_step_paths {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->split_buffer s h hp live kinds key len ->
evaluate(split_step lf k l v vl,s)=(None,t) ->split_attachment_post s t h hp live kinds br.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Run.
pose proof(branch_guard s l len (n2w 0) L) as G;unfold split_step in At,Run.
destruct(bool_decide(len=n2w 0)) eqn:Z.
- rewrite(take_true _ _ _ _ G) in Run;exact(split_terminal_post s t h hp live kinds br v vl ptr size Pool In Kind Br V VL Run).
- rewrite(take_false _ _ _ _ G) in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G)) as Side.
eapply(split_attached_paths start s t h hp live kinds br lf k l v vl key len ptr size);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true) by(apply bool_decide_spec;exact E);congruence.
Qed.
End Qz93d.

Module Qz93e.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Definition split_local_input {F}(s:state 64 F) h hp live kinds k l v vl:=exists key len ptr size,
has_word s k key /\has_word s l len /\has_word s v ptr /\has_word s vl size /\split_buffer s h hp live kinds key len.
Lemma split_named_step {F}(start s t:state 64 F) h hp live kinds br lf k l v vl:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->split_local_input s h hp live kinds k l v vl ->
evaluate(split_step lf k l v vl,s)=(None,t) ->split_attachment_post s t h hp live kinds br.
Proof.
intros M B Site P In Kind Br FB FK (key & len & ptr & size & K & L & V & VL & Buf) Run.
exact(split_step_paths start s t h hp live kinds br lf k l v vl key len ptr size M B Site P In Kind Br K L V VL FB FK Buf Run).
Qed.
Lemma transport_split_input {F}(s t:state 64 F) h hp live kinds next more ks k l v vl:
split_local_input s h hp live kinds k l v vl ->
(forall name w,List.In name [k;l;v;vl] ->has_word s name w ->has_word t name w) ->
(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len) ->
split_local_input t h next more ks k l v vl.
Proof.
intros(key & len & ptr & size & K & L & V & VL & Buf) Loc Keep;exists key,len,ptr,size.
split;[apply Loc;[cbn;auto|exact K]|split;[apply Loc;[cbn;auto|exact L]|split;[apply Loc;[cbn;auto|exact V]|split;[apply Loc;[cbn;auto|exact VL]|apply Keep,Buf]]]].
Qed.
Theorem two_leaf_stored_paths {F}(start s t:state 64 F) h hp live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start split_body s ->
split_path_pool s h hp live kinds ->
split_local_input s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
split_local_input s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\exists next more ks,split_path_pool t h next more ks /\more hp /\ks hp=branch_block /\
(forall n,live n ->more n /\ks n=kinds n) /\forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len.
Proof.
intros M B At Pool First Second Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(split_allocated_branch start en z h hp live kinds val M B Enter Pool Alloc) as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Loc:forall name w,name<>strlit "br" ->has_word s name w ->has_word entry name w).
{ intros name w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:has_word entry(strlit "br")hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=split_step (strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=split_step (strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u)) in Tail.
change(reached Qz15.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br"))))) entry) in Site.
destruct(returning_sequence one _ entry u ret eq_refl Tail) as(x & A & T1).
destruct(returning_sequence two _ x u ret eq_refl T1) as(y & B2 & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A)) as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _)) as At2.
set(h0:=heap_next hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=extended_kind kinds hp branch_block).
assert(R:live0 hp) by(right;reflexivity).
assert(T:ks0 hp=branch_block) by(unfold ks0,extended_kind;destruct(decide _);congruence).
assert(F1:split_local_input entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply transport_split_input;[exact First| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:split_local_input entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact Second| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(split_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 A) as(h1 & live1 & ks1 & P1 & R1 & T1' & L1 & Old1 & Keep1).
assert(Bx:has_word x(strlit "br")hp) by(unfold has_word;rewrite L1;exact Br).
assert(X2:split_local_input x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact F2| |exact Keep1];intros name w _ W;unfold has_word;rewrite L1;exact W. }
destruct(split_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 B2) as(h2 & live2 & ks2 & P2 & R2 & T2 & L2 & Old2 & Keep2).
assert(By:has_word y(strlit "br")hp) by(unfold has_word;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite By in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact R2|split;[exact T2|split]]]].
- intros n H;destruct(Old1 n(or_introl H)) as(I & K);destruct(Old2 n I) as(J & L);split;[exact J|rewrite L,K].
unfold ks0,extended_kind;destruct(decide _) as[->|];[|reflexivity].
destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (Fit & _) & _);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len (Keep1 key len (Keep key len Buf))).
Qed.
End Qz93e.

Module Qz93f.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz908 Qz398 Qz907 Qz3af Qz3d4.
Theorem split_extension_paths {F}(start s t:state 64 F) h hp live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\path_returned_root t h hp.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Ch Valid Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_ext) M B eq_refl Site) as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct(extension_constructor_graph start s t hp kinds live nib len child ret M B Site Hp Blocks Graph Ni Ln Ch Valid Run) as(New & Post).
destruct(new_extension_fields s t nib len child ret C Ni Ln Ch Run) as(n & Val & _ & K & L & _);rewrite(proj1 Fresh) in Val;injection Val as <-.
split;[exact(proj1 Fresh)|apply pool_returned_root;exists(heap_next hp(n2w 56)),(fun x=>live x \/x=hp),(extended_kind kinds hp extension_block);split;[|right;right;reflexivity]].
apply(Qz936.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(publish_path_storage s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as <-;injection V as <-;exact Low.
Qed.
Theorem tail_split_extension_paths {F}(start s t:state 64 F) h hp live kinds x y z nib len child ret:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:forall h' r,path_returned_root u h' r ->path_returned_root t h' r).
{ intros h' r H;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E.
destruct(clock s=?0) eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _) in E;[discriminate|];injection E as <-;exact H. }
unfold args in A;cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
destruct(split_extension_paths start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run) as(V & Post).
exists hp;split;[exact V|apply End,Post].
Qed.
Theorem leaf_split_end_paths {F}(start s t:state 64 F) h hp live kinds nib pl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_end s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib pl ->live_child live child ->has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")child ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) child ret Z R) as(-> & ->);exists child;split;[reflexivity|apply pool_returned_root;exists hp,live,kinds;auto]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
eapply(tail_split_extension_paths start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf Valid X Y Z Tail).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
End Qz93f.

Module Qz940.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz93f Qz909 Qz908 Qz2c0.
Lemma split_buffer_prefix {F}(s:state 64 F) h hp live kinds key len part:
split_buffer s h hp live kinds key len ->w2n part<=w2n len ->split_buffer s h hp live kinds key part.
Proof.
intros ((Slice & Away) & Low) Bound.
assert(Sub:forall a,nibble_cells key(w2n part)a ->nibble_cells key(w2n len)a) by(intros a(i & I & ->);exists i;split;[lia|reflexivity]).
split;[split;[|intros a H;apply Away,Sub,H]|intros a H;apply Low,Sub,H].
destruct Slice as[Z|(Fit & Bytes)].
- left;rewrite Z in Bound;change(w2n part<=0) in Bound;rewrite <-(n2w_w2n part);f_equal;lia.
- right;split;[lia|intros i I;apply Bytes;lia].
Qed.
Lemma split_buffer_suffix {F}(s:state 64 F) h hp live kinds key len off:
split_buffer s h hp live kinds key len ->w2n off<=w2n len ->split_buffer s h hp live kinds(key+off)%w(len-off)%w.
Proof.
intros (Data & Low) Bound.
assert(E:w2n(len-off)%w=w2n len-w2n off) by(apply word_sub_w2n,WORD_LS,Bound).
split;[pose proof(borrowed_graph_key_suffix s(w2n hp)live kinds key len(w2n off)(w2n_lt hp)Data Bound) as T;rewrite <-E,!n2w_w2n in T;exact T|].
intros a(i & I & ->);apply Low;exists(w2n off+i);split;[rewrite E in I;lia|f_equal;rewrite <-word_add_n2w,n2w_w2n;word_ring].
Qed.
Theorem leaf_split_binding_paths {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_bind s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with [?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;destruct(eval s v) as[vp|] eqn:P;[|repeat destruct(eval s _) in Args;discriminate Args];
destruct(eval s vl) as[vn|] eqn:Sz;[|repeat destruct(eval s _) in Args;discriminate Args] end.
destruct(scalar_load_word _ _ _ P) as(oldp & ->);destruct(scalar_load_word _ _ _ Sz) as(oldsz & ->).
cbn [eval extra.OPT_MMAP] in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(F1:split_local_input en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:split_local_input en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(two_leaf_stored_paths start en z h hp live kinds val M B Enter Pool F1 F2 Run) as(-> & next & more & ks & Post & Live & _ & _ & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "ek")ek /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
exact(leaf_split_end_paths start after u h next more ks ek pl hp ret M B Site Post (Keep ek pl(split_buffer_prefix s h hp live kinds ek el pl Old B1)) (or_intror Live) X Y Z End).
Qed.
End Qz940.

Module Qz941.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz258 Qz88d Qz45e Qz5ef.
Import alignment.
Import Qz2ef Qz890.
Import Qz908 Qz7ce.
Import Qz909 Qz101.
Definition leaf_split_prefix:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
End Qz941.

Module Qz942.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Lemma split_read_frame {F}(s t:state 64 F) h hp live kinds:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(split_path_pool s h hp live kinds ->split_path_pool t h hp live kinds) /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros Mem G Dom End;split.
- unfold split_path_pool,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Mem,G,Dom,End;auto.
- unfold split_buffer,graph_key_buffer,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Mem,Dom,End;auto.
Qed.
Theorem leaf_path_prefix {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_prefix s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Qz2fa.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
destruct(split_read_frame s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE) as(P & K).
apply(leaf_split_binding_paths start after u h hp live kinds ek el rk rl pl ptr size ret M B Site (P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz942.

Module Qz943.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz89c Qz30f.
Import Qz89b Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Qz8b6 Qz881 Qz884 Qz8b9 Qz8ba Qzaf Qzb2 Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8bc Qz9d Qza1 Qz70 Qzf3 Qz1f Qz2c0.
Import Qz8be Qz8b5 Qzb1 Qz343 Qz885 Qz8c0 Qz8bf Qz87e.
Import Qz8c8 Qz99 Qz3d4.


Import Qz258.
Import Qz86b.
Import Qz702 Qz2f7 Qz2f8 Qz2f4 Qz100 Qza2.
Import Qz8e7.
Import Qz929 Qz8e8.
Import Qz8eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc7 Qz1e2.
Import Qz927 Qz928 Qzb0 Qz2c1.
Import Qz939 Qz926 Qz936 Qz925 Qz92a Qz942 Qz923 Qz92b Qz545 Qz854 Qz856 Qz91e.
Lemma stored_leaf_descent_end {F}(s mid:state 64 F) h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
exists r,has_word mid(strlit "res")r /\path_returned_root mid h r /\eval mid stack_guard=Some(ValWord(n2w 0)).
Proof.
intros C Own Nz Tag N Run;set(entry:=delete_start s) in *.
assert(Top:has_word entry top_key(n2w 0)) by reflexivity.
assert(Node:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry descent_guard=Some(ValWord(n2w 1))) by reflexivity;rewrite Go in Run;cbn [bool_decide] in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(erase_step,dec_clock entry)) as[[v|]u] eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row) as Ord;destruct v;try contradiction;discriminate Run.
- destruct(stored_leaf_delete_row (dec_clock entry) u h node C Own Nz Tag Node Top Row) as(r & R & Ready & Off & Stack).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;exists r;split;[exact R|split;[exact Ready|cbn [stack_guard run_guard eval];rewrite Stack;reflexivity]].
Qed.
Theorem stored_leaf_delete_body {F}(s t:state 64 F) h node ret:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros C Own Nz Tag Nd E;do 3 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Next & ->);injection Read as <-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s)) as[[o|]u] eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(stored_leaf_descent_end s u h node C Own Nz Tag Nd D) as(r & Res & Ready & Off).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p)) in E end;cbn [evaluate_body] in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin)) in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res E) as(-> & ->);exists r;auto.
Qed.

Theorem stored_leaf_delete_wrapper {F}(s t:state 64 F) h node ret:code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros C Own Nz Tag Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(stored_leaf_delete_body entry finish h node rv C Own Nz Tag N Inner) as(r & -> & Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")r) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res Return) as(-> & ->).
exists r;split;[reflexivity|change(path_returned_root u h r)].
pose proof(evaluate_invariants _ _ _ _ Release) as(Dom & _ & Endian & _).
unfold path_returned_root,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Dom,Endian,Memory,(Globals (strlit "heap_ptr") ltac:(discriminate)),(Globals (strlit "mpt_hash_scratch") ltac:(discriminate)),(Globals (strlit "mpt_key_scratch") ltac:(discriminate));exact Ready.
Qed.
Theorem path_delete_leaf_update {F}(start s t:state 64 F) h node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
evaluate(setter_delete,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Forest Cell Nz Tag E;assert(Own:path_returned_root s h node).
{ destruct(encoded_index_buffer s h Forest) as(k & len & _ & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & Low & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _);rewrite Cell in R;injection R as <-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(stored_leaf_delete_wrapper entry z h node v (path_code _ _ (proj1 M) _ _ Visit) Own Nz Tag N Run) as(r & -> & Ready).
eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qz943.

Module Qz944.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz909 Qz706.
Import Qz8c1 Qz2fc Qz385.
Definition checked_node_choice (yes rest:prog 64):=If(Cmp asm.Equal(Var Local(strlit "node"))(panLang.Const(n2w 0)))yes
(Dec(strlit "k")One(panLang.Load One(increment(strlit "node")(n2w 0)))(Seq reject_hash rest)).
Lemma normal_node_choice_tag {F}(s t:state 64 F) yes rest node:
code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(checked_node_choice yes rest,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;unfold checked_node_choice in E.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(take_false _ _ _ _ G) in E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & Read & _ & Run & ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory s(node+n2w 0)%w=Word tag) by(rewrite(proj1 WORD_ADD_0);unfold tag;destruct(memory s node);reflexivity).
pose proof(node_field_value s node 0 tag v N Cell Read) as ->.
destruct(seq_done _ _ _ _ Run) as(u & Reject & _);exact(proj1(reject_hash_normal (set_var(strlit "k")(ValWord tag)s) u tag C ltac:(reflexivity) Reject)).
Qed.
Lemma normal_insert_choice_tag {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(insert_choice,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof. intros C N Nz E;eapply(normal_node_choice_tag s t _ _ node C N Nz);exact E. Qed.
Lemma normal_delete_row_tag {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(erase_step,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Test);destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Test with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
eapply(normal_node_choice_tag en t _ _ node C Nd Nz);exact Test.
Qed.
End Qz944.

Module Qz945.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8bc Qz9d Qz101 Qz734 Qza1 Qz344 Qz1d0 Qz22 Qzf3 Qz1f Qz2c0 Qzc4 Qz5cd Qz899.
Import Qz8be Qz8b5 Qz102 Qz735 Qz343 Qz70 Qz885 Qz8c0 Qz8bf Qz87e.
Import Qz8c8 Qz99 Qz3d4.
Import Qz2f4 Qz944 Qz2f7 Qz2f8 Qz385 Qzb1.
Lemma normal_insert_row_tag {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(insert_row,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 4 (let v:=fresh "value" in let z:=fresh "end_" in destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & _ & _ & Inner & ->);clear E;rename Inner into E).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & _).
destruct(assignment_state _ _ _ _ Reset) as(v0 & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(normal_insert_choice_tag en z node C Nd Nz Choice).
Qed.
Lemma while_first_normal_row {F}(s t:state 64 F) g row:
ordinary_with_bytes row=true ->eval s g=Some(ValWord(n2w 1)) ->evaluate(While g row,s)=(None,t) ->
exists u,evaluate(row,dec_clock s)=(None,u).
Proof.
intros Ord G E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(row,dec_clock s)) as[[r|]u] eqn:Row;[|eauto].
pose proof(byte_flow_sound row Ord _ _ _ Row) as Ok;destruct r;try contradiction;discriminate E.
Qed.
Theorem insert_row_return_tag {F}(s t:state 64 F) node ret:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 3 (let fin:=fresh "final" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Inner & ->);injection Read as <-;clear E;rename Inner into E).
lazymatch type of E with evaluate(Seq ?w ?q,?st)=_=>set(entry:=st) in *;change w with(While descent_guard insert_row) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;destruct(evaluate(While descent_guard insert_row,entry)) as[[r|]z] eqn:Loop.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- destruct(while_first_normal_row entry z descent_guard insert_row eq_refl ltac:(reflexivity) Loop) as(u & Row).
assert(Nd:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(normal_insert_row_tag (dec_clock entry) u node C Nd Nz Row).
Qed.
Theorem erase_step_return_tag {F}(s t:state 64 F) node ret:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 3 (let fin:=fresh "final" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Inner & ->);injection Read as <-;clear E;rename Inner into E).
lazymatch type of E with evaluate(Seq ?w ?q,?st)=_=>set(entry:=st) in *;change w with(While descent_guard erase_step) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;destruct(evaluate(While descent_guard erase_step,entry)) as[[r|]z] eqn:Loop.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ Loop)).
- destruct(while_first_normal_row entry z descent_guard erase_step eq_refl ltac:(reflexivity) Loop) as(u & Row).
assert(Nd:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(normal_delete_row_tag (dec_clock entry) u node C Nd Nz Row).
Qed.
End Qz945.

Module Qz946.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad.
Import Qz258 Qz8b6.
Import Qz86b.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz8e8 Qz8eb.
Import Qz909.
Import Qz1e2 Qz89a Qzc7 Qz945 Qz927 Qz928 Qz99 Qz3d4 Qzb0 Qz112.
Theorem returning_delete_wrapper_tag {F}(s t:state 64 F) node ret:code s=guest_table ->node<>n2w 0 ->has_word s(strlit "node")node ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
theWord(memory s node)<>n2w 0.
Proof.
intros C Nz Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(erase_step_return_tag entry finish node rv C N Nz Inner).
Qed.
Lemma normal_insert_setter_tag {F}(start s t:state 64 F) node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_set_call s ->
has_word s(strlit "root")node ->node<>n2w 0 ->
evaluate(insert_set_call,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros M B At Old Nz E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c;?d;?e]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c),(eval s d),(eval s e);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(insert_row_return_tag entry z node v (path_code _ _ (proj1 M) _ _ Visit) N Nz Run).
Qed.
Lemma normal_delete_setter_tag {F}(start s t:state 64 F) node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_delete s ->
has_word s(strlit "root")node ->node<>n2w 0 ->
evaluate(setter_delete,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros M B At Old Nz E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(returning_delete_wrapper_tag entry z node v (path_code _ _ (proj1 M) _ _ Visit) Nz N Run).
Qed.
End Qz946.

Module Qz947.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz926 Qz937.
Theorem matched_leaf_path_root {F}(s t:state 64 F) h n ptr len ret:
code s=guest_table ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->ret=ValWord n /\path_returned_root t h n.
Proof.
intros C (hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & [Z|In] & Paths & High) Nz Tag Nd P L E;[contradiction|].
pose proof(proj1(Graph n In)) as T;rewrite Tag in T.
assert(K:kinds n=leaf_block) by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(w2n_lt hp) as Limit;pose proof(proj1 Blocks n In) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
destruct(returning_leaf_probe s t (w2n hp) kinds live n ptr len ret C ltac:(lia) Blocks In K Graph Nd P L E) as(R & G & Post).
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E) as(_ & _ & Frame).
assert(Offs:forall off,List.In off [48;56] ->off+8<=trie_block_bytes(kinds n) /\(Qz91d.path_block(kinds n) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:Qz3c6.writes_within(node_changed n [48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live n [48;56] leaf_probe (Some(panSem.Return ret)) ltac:(lia) Blocks In Offs Paths High E W) as(New & After).
split;[exact R|];exists hp,out,dst,sec,live,kinds;rewrite G.
split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj(or_intror In)(conj New After))))].
rewrite Frame;[exact Secure| |];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;specialize(Above n In);lia.
Qed.
End Qz947.

Module Qz948.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ed Qz8ee.
Import Qz423 Qz4cb.
Theorem continuing_leaf_probe {F}(s t:state 64 F):
code s=guest_table ->evaluate(leaf_probe,s)=(None,t) ->
memory t=memory s /\globals t=globals s /\locals t=locals s.
Proof.
intros C E;let p:=eval hnf in leaf_probe in lazymatch p with If ?g ?b panLang.Skip=>change(evaluate(If g b panLang.Skip,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as[[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;auto].
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & u & Args & L & Compare & Q & ->).
rewrite C in L;pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt L (set_locals ls(dec_clock s))z _ C Compare) as Obs.
lazymatch type of Q with evaluate(If ?g ?yes panLang.Skip,?en)=_=>set(entry:=en) in *;set(arm:=yes) in Q end.
rewrite evaluate_eqn in Q;cbn [evaluate_body] in Q;destruct(eval entry _) as[[[v]| |]|];try discriminate Q.
destruct(negb _);[exfalso;exact(return_never_normal arm eq_refl entry u Q)|].
rewrite(evaluate_eqn panLang.Skip) in Q;injection Q as <-.
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|]].
unfold leave_local,entry;cbn [set_var set_locals locals];apply restore_single.
Qed.
End Qz948.

Module Qz949.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Theorem insert_stored_leaf {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & Paths & High).
pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w) as[ek] eqn:K;destruct(memory s(node+n2w 40)%w) as[el] eqn:L.
assert(Path:path_block(kinds node)) by(left;exact Kind).
assert(Old:split_buffer s h hp live kinds ek el) by(split;[eapply stored_graph_key;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na L A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & P & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached Qz15.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-;exists node;apply(matched_leaf_path_root en mid h node ptr size ret C);[apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))|exact Nz|exact Tag|exact Nd|exact P|exact Ln|exact Probe].
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
apply(leaf_path_prefix start mid z h hp live kinds ek el rk rl ptr size ret M B Next (PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold has_word;rewrite Loc;assumption.
Qed.
End Qz949.

Module Qz94a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz86b Qz112 Qz2f7 Qz8c1 Qz2fc Qz937.
Lemma invalidate_split_pool {F}(s t:state 64 F) h hp live kinds node:
code s=guest_table ->split_path_pool s h hp live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->split_path_pool t h hp live kinds /\locals t=locals s /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros C Pool In N E;pose proof Pool as(out & dst & sec & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Paths & High).
destruct(invalidate_call_words s t node C N E) as(G & Store).
destruct(invalidate_footprint s t node C N E) as(Loc & Away).
pose proof(proj1 Blocks node In) as Fit;pose proof(w2n_lt hp) as Limit.
assert(Size:32<=trie_block_bytes(kinds node)) by(destruct(kinds node);cbn;lia).
assert(Tag:forall n,live n ->memory t n=memory s n).
{ intros n Ln;apply Away;intro Eq;pose proof(f_equal w2n Eq) as V;rewrite frame_slot_offset in V by lia;
destruct(decide(n=node)) as[->|Ne];try lia;destruct(proj2 Blocks n node Ln In Ne);lia. }
assert(Post:holds(trie_graph_assertion kinds live)(memory t)).
{ assert(Child:forall a,live_child live(theWord(memory s a)) ->live_child live(theWord(memory t a))).
{ intros a Old;rewrite Store;destruct(decide _);[left;reflexivity|exact Old]. }
intros n Ln;destruct(Graph n Ln) as(T & Edges);split;[rewrite Tag by exact Ln;exact T|].
destruct(kinds n);cbn [stored_edges] in *;try exact I;[apply Child,Edges|intros i Lt;apply Child,(Edges i Lt)]. }
assert(Offs:forall off,List.In off [8;16;24] ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[<-|[]]]];split;try lia;intros;split;discriminate. }
assert(W:writes_within(node_changed node [8;16;24])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 8|exists 16|exists 24];split;try exact Eq;cbn;tauto. }
destruct(pool_node_change s t h hp live kinds node [8;16;24] invalidate_site Pool In Offs E G Post W) as(Ready & Keep);auto.
Qed.
Lemma assign_stored_leaf {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r,has_word t dst r /\path_returned_root t h r.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & L & Run & ->).
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply assigned_call_clock;exact E]]]. }
unfold args in Args;cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "node"))) with(FLOOKUP(locals s)(strlit "node")) in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(function_body guestFn__insert_into_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd & K & Ln & P & Sz).
destruct(insert_stored_leaf start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run) as(r & -> & Post).
exists r;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Definition leaf_row_keys {F}(s:state 64 F) key len level ptr size:=has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")size.
Theorem stored_leaf_dispatch {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(insert_choice,s)=(None,t) ->exists r,has_word t(strlit "r")r /\path_returned_root t h r /\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 1) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test)) as Call.
assert(Args:leaf_row_keys u key len level ptr size).
{ unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk & Ul & Ue & Uv & Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(assign_stored_leaf start u z h hp live kinds node (strlit "r") _ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu (KeepBuf _ _ Buf) X Y Uv Uvl Choice) as(r & R & Ready).
exists r;split;[apply leave_word;[discriminate|exact R]|split;[exact Ready|]].
intros k w Kr Kk H;apply leave_word;[congruence|].
destruct(assignment_call _ _ _ _ _ Choice) as(vs & pc & ls & rt & v & fin & _ & _ & _ & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz94a.

Module Qz94b.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz86b Qz112 Qz8c1 Qz2fc Qz937.
Import Qz94a Qz92f Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz909.
Theorem stored_leaf_root_row {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_row s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At N Sl Pool In Kind Nz Buf (K & L & Lv & V & VL) E.
unfold insert_row,outer_step in At,E;cbn [first_loop function_body guestFn__mpt_insert_node body] in At,E.
do 4 (let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & u & _ & Next & Body & ->);clear At E;rename Next into At;rename Body into E).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(vr & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "slot")(n2w 0) /\leaf_row_keys en key len level ptr size).
{ unfold en,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd & Slot & Keys).
destruct(stored_leaf_dispatch start en last h hp live kinds node key len level ptr size M B ChoSite Pool In Kind Nz Nd Buf Keys Choice) as(r & R & Ready & Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
destruct(path_null_relink last _ h r ltac:(rewrite Code;exact(path_code _ _ (proj1 M) _ _ ChoSite)) (Keep (strlit "slot") (n2w 0) ltac:(discriminate) ltac:(discriminate) Slot) R Ready (Keep (strlit "go") (n2w 0) ltac:(discriminate) ltac:(discriminate) eq_refl) Tail) as(root & Res & Post & Off).
exists root;split;[repeat apply leave_word;try discriminate;exact Res|split;[exact Post|unfold inactive in *;repeat apply leave_word;try discriminate;exact Off]].
Qed.
End Qz94b.

Module Qz94c.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz86b Qz112 Qz8c1 Qz2fc Qz937.
Import Qz94a Qz92f.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz8eb.
Import Qz909.
Import Qz94b.
Lemma one_stored_leaf_row {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(While descent_guard insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz15.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(stored_leaf_root_row start (dec_clock s) u h hp live kinds node key len level ptr size M B Site Nd Slot Pool In Kind Nz Buf Keys Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem stored_leaf_root_insertion {F}(start s t:state 64 F) h hp live kinds node key len level ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:leaf_row_keys entry key len level ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(one_stored_leaf_row start entry u h hp live kinds node key len level ptr size M B Site N ltac:(reflexivity) ltac:(reflexivity) Pool In Kind Nz Buf Args Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qz94c.

Module Qz94d.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9.
Import Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz8c1 Qz2fc Qz937.
Import Qz94a Qz92f Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz8e8 Qz8eb.
Import Qz92b Qz925 Qz92e Qz930.
Import Qz94c Qz931 Qz92a Qz926.
Theorem path_insert_leaf_update {F}(start s t:state 64 F) h node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
evaluate(insert_set_call,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own Cell Nz Tag E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & hp & out & dst & root & sec & live & kinds & Layout & Data & Upper).
destruct Layout as(Ptr & Hash & Idx & Room & Low & KLow & Above & (Root & Secure) & Blocks & Graph & Valid & Paths & High).
rewrite Cell in Root;injection Root as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=leaf_block) by(pose proof(proj1(Graph node In)) as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
assert(Pool:split_path_pool s h hp live kinds) by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:split_buffer s h hp live kinds key len) by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[p|],(FLOOKUP(locals s)(strlit "vlen")) as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn [List.map] in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H | H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
destruct(shaped_one p ltac:(congruence)) as(ptr & ->);destruct(shaped_one l ltac:(congruence)) as(size & ->).
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:leaf_row_keys entry key len (n2w 0) ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:split_buffer entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w) by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(stored_leaf_root_insertion start entry z h hp live kinds node key len (n2w 0) ptr size v M B Visit N Pool In Kind Nz Buf0 Keys Run) as(r & -> & Ready).
eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qz94d.

Module Qz94e.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import words.
Import Qz207 Qz206 Qz2d3 Qz2d6 Qz12c Qzf6 Qz6f Qzfc Qz1d0 Qz70 Qzbf.
Import Qz2db.
Import Qz2dc Qz352.
Import Qz2e4 Qz35b Qz368 Qz364.
Import Qz36a Qz379 Qz119 Qz145 Qz18d Qz104.
Import Qz782 Qz367.
Lemma priced_spill_loop {F} root (start s:state 64 F) price cap:
(driver_active s ->exists n,gas_potential s n /\ n<=cap) ->
spill_transitions root start ->reached_budget root start frame_iteration price ->
reached root start frame_loop s ->mapped s ->Qz119.work_at s frame_loop (4+(4+price)*cap).
Proof.
intros Initial Pay Row Site M r t k E NT W.
assert(Entry:exists j,spill_invariant root start s j /\ j<=cap).
{ destruct(classical_dec(driver_active s)) as [On|Off].
- destruct(Initial On) as (n & Bal & Bound);exists n;split;[split;[exact Site|split;[exact M|right;exact Bal]]|exact Bound].
- exists 0;split;[split;[exact Site|split;[exact M|left;auto]]|lia]. }
destruct Entry as (j & Inv & Bound);eapply N.le_trans with (m:=4+(4+price)*j);[|nia].
refine(ranked_fine_work statement_steps frame_guard frame_iteration (spill_invariant root start) price _ j s r t Inv E NT k W).
intros a n v res u (Here & Map & Info) Guard NZ Fuel Run Good.
assert(On:driver_active a) by(exists v;auto).
destruct Info as [(Off & _)|Bal];[contradiction|];pose proof(potential_positive a n Bal) as Positive.
split.
- intros h H;apply(Row (dec_clock a) res u h);try assumption.
eapply reached_child;[exact Here|eapply while_body_run;[exact Guard|exact NZ|lia]].
- destruct res as [res|];[destruct res|];try solve[lia|exfalso;exact(frame_iteration_flow _ _ _ Run)].
assert(Next:reached root start frame_loop u) by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Run|auto]]).
pose proof(mapped_preserved _ _ _ _ Run Map) as Mu.
destruct(classical_dec(driver_active u)) as [Active|Off].
+ destruct(Pay _ _ _ Here Map On ltac:(lia) Bal Run Active) as (h & B & Less).
exists h;split;[exact Less|split;[exact Next|split;[exact Mu|right;exact B]]].
+ exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Import Qz119 Qz145 Qz18d Qz104.
Theorem priced_spill_run_frames_from_transitions {F} root (start:state 64 F) price cap:
spill_transitions root start ->(forall s,reached root start(function_body guestFn_run_frames)s ->mapped s ->exists n,gas_potential s n /\n<=cap) ->reached_budget root start frame_iteration price ->
reached_budget root start (function_body guestFn_run_frames)(9+(4+price)*cap).
Proof.
intros Steps Initial Row s r t k Site M E NT W.
change(9+(4+price)*cap) with (9+(4+price)*cap).
replace(9+(4+price)*cap) with (2+(1+((4+(4+price)*cap)+2))) by lia.
apply(fine_decl_at (strlit "go") One (panLang.Const(n2w 1)) (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) s t r k _);[|exact E|exact NT|exact W].
intros v [= <-] u o h Run Good Work;refine(seq_after_work _ frame_loop _ (4+(4+price)*cap) 2 _ _ o u h Run Good Work).
- apply(priced_spill_loop root start _ price cap);[intro;destruct(Initial _ Site M) as(n & Pot & Bound);exists n;split;[exact(potential_memory s (set_var(strlit "go")(ValWord(n2w 1)) s) n eq_refl eq_refl Pot)|exact Bound]|exact Steps|exact Row| |exact M].
eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;reflexivity]|apply seq_left_run].
- intros mid _ res z n _ _ H;rewrite Qzec.source_work_unfold in H;injection H as <-;reflexivity.
Qed.
End Qz94e.

Module Qz94f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz73c Qz736 Qz733 Qz71c Qz717 Qz719 Qz71a.
Import Qz744 Qz745 Qz73f Qz746 Qz26 Qz6c1 Qz11d Qz11c.
Import Qz6f Qzb Qz1e3 Qz102 Qz747 Qz269 Qz209 Qzf6 Qz263 Qz45f.
Import Qz748 Qz75d Qz75b Qz757 Qz52e.
Import Qz12c Qz70 Qz193 Qz194 Qz191 Qz752 Qz762 Qz760 Qz530 Qzc4 Qzb0 Qz75c.
Import words.

Import Qz771 Qz197 Qzeb Qz6f Qz772 Qz104 Qz105.
Import Qz207 Qz773 Qz774 Qz775 Qz769 Qz275 Qz364 Qz6df Qz6e8 Qz6f0 Qz6f7 Qz36b Qz36a Qz6e7 Qz352 Qz37a Qz776.
Import Parameters.
Import Qz777.
Import Qz3df Qz77d Qz77a Qz77b Qz779 Qz3f2 Qz77c Qz778 Qz3e1 Qz746 Qz384 Qz1dd Qz747.
Import Qz77e Qz749 Qz74a.
Import Qz751.
Import Qz77f Qz94e Qz782 Qz6c7 Qz6c2.
Definition word_driver:=9+(4+ordered_row)*word_root_cap.
Definition word_message_quote:=normal_lookup(message_table_at word_driver)(strlit "process_message_call").
Definition word_message:=Eval vm_compute in match word_message_quote with Some n=>n|None=>0 end.


Definition word_transaction_quote:=transaction_cost word_message incorporation_work.
Definition word_transaction:=Eval vm_compute in match word_transaction_quote with Some n=>n|None=>0 end.
End Qz94f.

Module Qz950.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Local Opaque guestAst guest_table evaluate.
Import Qz37f Qz380 Qz37e Qz1dd.
Import Qz470 Qz33d Qz33b Qz339 Qz337 Qz33c Qz8a Qz12c.
Import alignment.
Import Parameters.
Import Qz471.
Import Qz7cd Qz7ca Qz87a Qz7ad Qz77d Qz878.

Lemma reflected_pair_order_complete {F} tag (s:state 64 F):
(forall scratch frame,eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->pair_words_check tag s=true.
Proof.
intros Order;unfold pair_words_check,read_size_word.
destruct(eval s(scratch_operand tag)) as [[[scratch]| | ]|] eqn:S;try reflexivity.
destruct(eval s(frame_operand tag)) as [[[frame]| | ]|] eqn:Fm;try reflexivity.
destruct(Order scratch frame eq_refl eq_refl) as (End & Align & P).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,frame_order_exact.
apply aligned_iff in Align;change(2^3) with 8 in Align;tauto.
Qed.
Lemma paired_launch_words {F} (start limit:state 64 F) scratch frame:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start (clock limit+1) ->
saved_pair_words Qz15.entry_call start (clock limit+1) ->
launched_pair start limit scratch frame ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame.
Proof.
intros M Base Prior Pairs Launch.
destruct(launch_capture _ _ _ _ (proj1 M) Launch) as (old & (tail & At) & Old & Sp & Fp).
destruct(consumer_arenas start old (DecCall sk One(strlit "scratch_mark")[]tail)(clock limit+1) M Base Prior Pairs eq_refl At ltac:(lia))
as (hp & fp & sp & (_ & FG & SG) & _ & _ & Low & Ord & End & _ & Al & Align).
rewrite Sp in SG;injection SG as <-;rewrite Fp in FG;injection FG as <-.
exact(conj End(conj Align(conj Low(conj Ord Al)))).
Qed.
End Qz950.

Module Qz951.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz78a Qz4f8.
Lemma mapped_handler_root {F}(s t:state 64 F) ev rec err ret:
mapped s ->empty_word s ->singleton_root s ev rec ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros M [empty Empty] (Ev & Rec & Tag) Sep (Room & Access) Err Run.
pose proof(proj1 M) as C.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
split;[exact Et|split;[exact Ct|unfold gas_cell;rewrite Safe;[exact Tag|split]]].
- intros j J Eq;apply(f_equal w2n) in Eq;destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !frame_address in Eq by lia;lia.
- intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq.
Qed.
Lemma startup_tail_root {F}(s t:state 64 F) ev rec ret:singleton_root s ev rec ->
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros(E & R & Tag) Run;destruct(startup_tail_writes s t rec ret R Run) as(G & [Eq|(_ & Keep)]);
unfold singleton_root;rewrite G;split;[exact E|split;[exact R|]|exact E|split;[exact R|]];unfold gas_cell.
- rewrite Eq;exact Tag.
- rewrite Keep;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qz951.

Module Qz952.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz376 Qz374 Qz375 Qz1d0 Qza0 Qza1 Qzf Qzd Qz8a Qz483 Qz1d1 Qz99 Qz171.

Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition prologue_call:prog 64:=
Call(Some(Some(Local,strlit "done"),Some(strlit "EvmErr",(strlit "err",startup_catch))))
(strlit "frame_prologue") [].
Local Example start_body_shape:
start_body=Dec(strlit "err")One(Const(n2w 0))
(Dec(strlit "done")One(Const(n2w 0))(Seq prologue_call startup_tail)).
Proof. reflexivity. Qed.

Local Example prologue_decl:
FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.

Definition frame_start_prologue_entry {F}(s:state 64 F):state 64 F:=
set_locals FEMPTY(dec_clock s).

Theorem frame_start_reaches_prologue {F}(s:state 64 F):
code s=guest_table ->clock s<>0 ->
reached start_body s prologue(frame_start_prologue_entry s).
Proof.
intros Code Tick.
set(bound:=set_var(strlit "err")(ValWord(n2w 0))s).
set(at_call:=set_var(strlit "done")(ValWord(n2w 0))bound).
unfold frame_start_prologue_entry.
change(set_locals FEMPTY(dec_clock s))with(set_locals FEMPTY(dec_clock at_call)).
assert(Enter:Qz1d0.entry_call at_call(strlit "frame_prologue")[]prologue FEMPTY One).
{ exists [];split;[reflexivity|split;[|exact Tick]].
unfold lookup_code;change(code at_call)with(code s);rewrite Code,prologue_decl.
lazymatch goal with |-context[bool_decide ?P]=>
assert(Shape:bool_decide P=true)by(apply bool_decide_spec;constructor)
end;rewrite Shape;reflexivity. }
refine(reached_child _ _ prologue_call at_call _ _ _ (called_run _ _ _ _ _ _ _ Enter)).
refine(reached_child _ _ (Seq prologue_call startup_tail) at_call _ _ _
(seq_left_run _ _ _)).
refine(reached_child _ _ (Dec(strlit "done")One(Const(n2w 0))(Seq prologue_call startup_tail))
bound _ _ _ _);[|eapply dec_run;reflexivity].
rewrite start_body_shape.
refine(reached_child _ _ _ s _ _ (reached_root _ _) _).
eapply dec_run;reflexivity.
Qed.

Theorem reached_frame_start_path {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\
reached (function_body guestFn_frame_start) s prologue entry /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\memory_globals before=memory_globals z) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) eqn:Tick in B2;[discriminate B2|].
apply N.eqb_neq in Tick.
change(clock s<>0)in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
assert(At:reached (function_body guestFn_frame_start) s prologue entry).
{ exact(frame_start_reaches_prologue s C Tick). }
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact At|split;[left;exists v;auto|auto]]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact At|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
End Qz952.

Module Qz953.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz256.
Open Scope N_scope.
Import Qzf Qz1d0 Qz1dd Qz256.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Local preservation and return-freedom for fragments with exception handlers (try/catch). A
   local survives unless the fragment assigns it, binds it as a call result or as a handler's
   exception variable; Dec and DecCall restore their own binding on exit. *)
Definition normal_end {a}(r:option(result a)):=r=None \/r=Some Break \/r=Some Continue.
Fixpoint keeps_local(key:varname)(p:prog 64):bool:=match p with
| Assign Local x _|Primitive x _ _|ShMemLoad _ Local x _=>negb(bool_decide(key=x))
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>keeps_local key b
| Seq a b|If _ a b=>keeps_local key a && keeps_local key b
| Call(Some(d,h))_ _=>(match d with Some(Local,x)=>negb(bool_decide(key=x)) | _=>true end) &&
(match h with Some(_,(ev,b))=>negb(bool_decide(key=ev)) && keeps_local key b | None=>true end)
| _=>true end.
Fixpoint no_return(p:prog 64):bool:=match p with
| panLang.Return _|Call None _ _=>false
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>no_return b
| Seq a b|If _ a b=>no_return a && no_return b
| Call(Some(_,h))_ _=>match h with Some(_,(_,b))=>no_return b | None=>true end
| _=>true end.
Lemma res_var_lookup(m:fmap varname(v 64)) x o k:FLOOKUP(res_var m(x,o))k=if decide(x=k) then o else FLOOKUP m k.
Proof. destruct o as[w|];cbn [res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(x=k));reflexivity. Qed.
Lemma restore_key {F}(st u:state 64 F) x key:(x<>key ->FLOOKUP(locals u)key=FLOOKUP(locals st)key) ->
FLOOKUP(res_var(locals u)(x,FLOOKUP(locals st)x))key=FLOOKUP(locals st)key.
Proof. intros H;rewrite res_var_lookup;destruct(decide(x=key))as[<-|D];[reflexivity|exact(H D)]. Qed.
Lemma set_var_key {F}(s:state 64 F) x v key:x<>key ->FLOOKUP(locals(set_var x v s))key=FLOOKUP(locals s)key.
Proof. intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=key));[contradiction|reflexivity]. Qed.
Lemma neq_of_negb(key x:varname):negb(bool_decide(key=x))=true ->x<>key.
Proof. intros N E;subst;rewrite(proj2(bool_decide_spec(key=key))eq_refl)in N;discriminate N. Qed.
Theorem keeps_local_sound {F} key(x:prog 64*state 64 F):keeps_local key(fst x)=true ->
forall r t,evaluate x=(r,t) ->normal_end r ->FLOOKUP(locals t)key=FLOOKUP(locals(snd x))key.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros K r t E N.
assert(Desc:forall q u,child_run p st q u ->keeps_local key q=true ->forall rr v,evaluate(q,u)=(rr,v) ->normal_end rr ->
FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros q u Step Kq rr v Ev Nv;exact(IH(q,u)(child_decreases _ _ _ _ Step)Kq rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [keeps_local] in K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D]].
- (* Dec *) destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;cbn [set_locals locals].
apply restore_key;intros D;rewrite(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B N);exact(set_var_key st x val key D).
- (* Assign *) destruct(eval st e);[|injection E as <- <-;reflexivity];destruct(is_valid_value _ _ _ _);injection E as <- <-;[|reflexivity].
destruct vk;[exact(set_var_key st x _ key(neq_of_negb _ _ K))|reflexivity].
- (* Primitive *) destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];destruct(pan_primop _ _);[|injection E as <- <-;reflexivity].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[exact(set_var_key st x _ key(neq_of_negb _ _ K))|reflexivity].
- (* Seq *) apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L N).
+ rewrite(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E N);exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L(or_introl eq_refl)).
- (* If *) apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E N)|exact(Desc _ _ Step K2 _ _ E N)].
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_intror(or_introl eq_refl)))];
try solve[rewrite(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ _ E N);
exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_intror(or_intror eq_refl)))].
+ rewrite(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ _ E N).
exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_introl eq_refl)).
- (* Call *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
+ destruct(negb _)in E;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|reflexivity].
apply Bool.andb_true_iff in K as(K1 & _);exact(set_var_key _ name _ key(neq_of_negb _ _ K1)).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
apply Bool.andb_true_iff in K as(_ & Kh);apply Bool.andb_true_iff in Kh as(Ke & Kb).
rewrite(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)Kb _ _ E N).
exact(set_var_key _ binding _ key(neq_of_negb _ _ Ke)).
- (* DecCall *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-;cbn [set_locals locals].
apply restore_key;intros D;rewrite(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ _ Tail N).
exact(set_var_key _ x val key D).
- (* ShMemLoad *) destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(lookup_kvar Local x st)as[[[old]| | ]|];try solve[injection E as <- <-;reflexivity].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;
injection E as <- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D|exact(set_var_key _ x _ key(neq_of_negb _ _ K))].
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
Theorem no_return_sound {F}(x:prog 64*state 64 F):no_return(fst x)=true ->
forall r t,evaluate x=(r,t) ->forall v,r<>Some(panSem.Return v).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros K r t E w ->.
assert(Desc:forall q u,child_run p st q u ->no_return q=true ->forall v,evaluate(q,u)<>(Some(panSem.Return w),v)).
{ intros q u Step Kq v Ev;exact(IH(q,u)(child_decreases _ _ _ _ Step)Kq _ _ Ev w eq_refl). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [no_return] in K;try discriminate K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
- destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as -> _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as -> _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ E)|exact(Desc _ _ Step K2 _ E)].
- destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:v<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;try discriminate E;
try solve[exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ E)];
injection E as -> _;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ B).
+ exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct o as[[dst h]|];[|discriminate K].
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate E.
+ destruct(negb _)in E;[discriminate E|].
destruct dst as[[k name]|];[destruct(is_valid_value _ _ _ _)in E|];discriminate E.
+ destruct h as[[label[binding body]]|];[|discriminate E].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|discriminate E].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E].
apply Bool.andb_true_iff in Ok as[T V].
apply bool_decide_spec in T;exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)K _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try discriminate E.
destruct(_ && _)%bool eqn:Shp;[|discriminate E];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as -> _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ Tail).
Qed.
End Qz953.

Module Qz954.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz1de Qz256 Qz459.
Open Scope N_scope.
(* Writes that happen at or after a clock cutoff (that is, not later than the state the cutoff
   comes from) miss a given word. *)
Definition clocked_writes_separate {F} root (start:state 64 F) addr cut:=
(forall e value s dst v,reached root start (Store e value) s ->cut<=clock s ->eval s e=Some(ValWord dst) ->
eval s value=Some v ->misses_words addr dst (flatten v)) /\
(forall e value s dst,reached root start (StoreByte e value) s ->cut<=clock s ->eval s e=Some(ValWord dst) ->addr<>byte_align dst).


Section Clocked.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64) (cut:N).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:clocked_writes_separate root start addr cut.
Lemma leaf_layout cmd st:reached root start cmd st ->cut<=clock st ->(forall q u,~child_run cmd st q u) ->
table_writes_separate cmd st addr.
Proof.
intros Reach Cst Leaf;split.
- intros e value s dst v R;destruct(reach_first _ _ _ _ R)as[(-> & ->)|(q & u & Step & _)];[|exfalso;exact(Leaf _ _ Step)].
exact(proj1 Layout e value s dst v Reach Cst).
- intros e value s dst R;destruct(reach_first _ _ _ _ R)as[(-> & ->)|(q & u & Step & _)];[|exfalso;exact(Leaf _ _ Step)].
exact(proj2 Layout e value s dst Reach Cst).
Qed.
Ltac clk:=cbn [clock set_var set_locals dec_clock set_clock set_memory set_globals set_kvar set_global empty_locals] in *;lia.
Lemma clocked_run_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->cut<=clock t ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E Cut.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
pose proof(evaluate_clock _ _ _ _ E) as Ct.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->cut<=clock v ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
clear IH.
assert(Cst:cut<=clock st) by lia.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
lazymatch type of Reach with reached _ _ ?cmd _=>exact(proj1 (separated_stores cmd st addr (leaf_layout cmd st Reach Cst ltac:(intros ? ? Step;inversion Step))) cmd eq_refl _ _ _ (reached_root _ _) E) end|
exact(proj2 (separated_stores _ st addr (leaf_layout _ st Reach Cst ltac:(intros ? ? Step;inversion Step))) _ _ eq_refl _ _ _ (reached_root _ _) E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B ltac:(clk)).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact(D Cut)|].
pose proof(evaluate_clock _ _ _ _ E) as Cr.
rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E Cut);exact(D ltac:(lia)).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E Cut).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact(D Cut)].
all:pose proof(evaluate_clock _ _ _ _ E) as Cr.
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E Cut) (D ltac:(lia)));auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
+ destruct(negb _) in E;[injection E as <- <-;exact(D ltac:(clk))|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact(D ltac:(clk)).
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(D ltac:(clk))].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact(D ltac:(clk))].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact(D ltac:(clk))].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
pose proof(evaluate_clock _ _ _ _ E) as Cr.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E Cut) (D ltac:(clk))).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(D ltac:(clk))];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
pose proof(evaluate_clock _ _ _ _ Tail) as Cr.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail ltac:(clk)) (D ltac:(clk))).
Qed.
End Clocked.


(* A word at a reached state equals its value at the root when every store executed on the way
   (at a clock no smaller than the reached state's) misses it. *)
End Qz954.

Module Qz955.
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
Import SourceSemantics Parameters.
Import Qzd Qzf Qzb Qz1e Qz96 Qz12c Qz327 Qz136 Qz18e Qz258 Qz2d2 Qz99 Qz2d0 Qz135.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Frame placement for the interpreter's frame stack. The continuation records installed by
   frame_open form a chain in scratch memory from cur_cont down to the base record of the
   top-level process_message (kind 0). Each nested record (kind 1 or 2) saves a parent frame
   record at +0 and the previous continuation at +8. Every record and saved frame lies at or
   above a floor, so the chain only depends on memory above that floor. *)
Inductive cont_chain {F}(s:state 64 F)(base:word 64)(floor:N):word 64->Prop:=
| chain_base:cont_chain s base floor base
| chain_link rec parent prev kind:floor<=w2n rec ->w2n rec+104<=scratchEnd ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->frame_record parent ->floor<=w2n parent ->cont_chain s base floor prev ->cont_chain s base floor rec.
(* The base record carries kind 0; ev is a frame record above the floor. *)


Lemma record_cell_above (rec:word 64) floor off:floor<=w2n rec ->w2n rec+104<=scratchEnd ->off<=16 ->
floor<=w2n(rec+n2w off)%w.
Proof.
intros Lo Hi Off;rewrite frame_slot_offset;[lia|].
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma record_cell_frame {F}(s t:state 64 F) floor (rec:word 64) off:
(forall a,floor<=w2n a ->memory t a=memory s a) ->floor<=w2n rec ->w2n rec+104<=scratchEnd ->off<=16 ->
gas_cell t rec off=gas_cell s rec off.
Proof. intros Keep Lo Hi Off;unfold gas_cell;apply Keep;exact(record_cell_above rec floor off Lo Hi Off). Qed.
(* The chain depends only on memory at or above the floor. *)
Lemma chain_frame {F}(s t:state 64 F) base floor rec:
(forall a,floor<=w2n a ->memory t a=memory s a) ->cont_chain s base floor rec ->cont_chain t base floor rec.
Proof.
intros Keep Chain;induction Chain as[|rec parent prev kind Lo Hi P V K Nz Fr Fl _ IH];[apply chain_base|].
apply(chain_link t base floor rec parent prev kind Lo Hi);try assumption;
rewrite(record_cell_frame s t floor rec);try assumption;lia.
Qed.




(* A record whose kind word is nonzero is not the base record, so it is a nested link. *)


(* Reading the kind word 0 at a chained record identifies the base record. *)


Lemma global_assign_effect {F} k e(s t:state 64 F):evaluate(Assign Global k e,s)=(None,t) ->
exists v,eval s e=Some v /\t=set_global k v s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(is_valid_value _ _ _ _);[|discriminate];intro E;injection E as <-;exists v;split;reflexivity.
Qed.
(* The pop in finish_child: ev = parent; cur_cont = lds(rec+8). *)
Definition finish_pop_ev:prog 64:=Assign Global(strlit "ev")(Var Local(strlit "parent")).
Definition finish_pop_cont:prog 64:=Assign Global(strlit "cur_cont")(panLang.Load One(increment(strlit "rec")(n2w 8))).
Definition is_finish_pop(x y:prog 64):bool:=match x,y with
| Assign Global k(Var Local p),Seq(Assign Global k'(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c])))_=>
bool_decide(k=strlit "ev") && bool_decide(p=strlit "parent") && bool_decide(k'=strlit "cur_cont") &&
bool_decide(r=strlit "rec") && bool_decide(c=n2w 8)
| _,_=>false end.
Fixpoint pops_at(p:prog 64):bool:=match p with
| Seq x y=>is_finish_pop x y || pops_at x || pops_at y
| If _ x y=>pops_at x || pops_at y
| While _ x|Dec _ _ _ x|DecCall _ _ _ _ x=>pops_at x
| _=>false end.




(* frame_open allocates a frame record below the scratch pointer, independently of its parent. *)
Lemma frame_open_child_record {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\frame_record child /\w2n child+280<=w2n sp.
Proof.
intros C Fp Sp Low Order Hi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & P & Body & _).
destruct(scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Body)
as(vs & p & ls & sh & value & u & z & Args & Look & New & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code] in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(frame_new_record entry u fp sp value C Fp Sp Low Order Hi New)as(child & -> & Record & Gap).
exists child;split;[|exact(conj Record Gap)].
eapply(returns_binding_sound _ _ checked_open_return);[|exact Tail];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
(* The common effect of frame_open used by both pushes. *)
Lemma frame_open_push_effect {F}(s t:state 64 F) parent prev kind msg fp sp len gas bank ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
empty_word s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists (child rec:word 64),ret=ValWord child /\frame_record child /\w2n child+280<=w2n sp /\w2n rec+104<=w2n child /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t rec 0=panSem.Word parent /\gas_cell t rec 8=panSem.Word prev /\gas_cell t rec 16=panSem.Word kind /\
(forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run.
destruct(frame_open_disjoint_memory s t parent kind msg fp sp len gas bank ret M Ev(ex_intro _ prev Cc)K Msg Fp Sp Order Place Room Len Fit Gas Bank Run)
as(child & Keep & -> & Evt & Gap & _ & _ & _ & (rec & Rt & Below)).
destruct(frame_open_child_record s t fp sp _ (proj1 M) Fp Sp Low Order Hi Run)as(child' & E' & Record & _);injection E' as <-.
destruct(frame_open_saved_link s t parent prev kind msg _ (proj1 M) Ev Cc K Msg Run)as(child' & rec' & _ & _ & Rt' & L0 & L8 & L16 & _).
rewrite Rt in Rt';injection Rt' as <-.
exists child,rec;split;[reflexivity|split;[exact Record|split;[exact Gap|split;[exact Below|split;[exact Evt|split;[exact Rt|]]]]]].
split;[unfold gas_cell;rewrite(proj1 WORD_ADD_0 rec);exact L0|split;[exact L8|split;[exact L16|exact(Keep Empty)]]].
Qed.
(* Nested push (start_child, kind 1 or 2): the saved parent is the current frame, so the chain
   grows by one link and the new floor is the new record. *)


(* Base push (process_message, kind 0): the new record is the base of a fresh chain whatever the
   outer ev is. *)
End Qz955.

Module Qz956.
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
Import SourceSemantics Parameters.
Import Qzd Qzf Qzb Qz1e Qz96 Qz12c Qz327 Qz136 Qz18e Qz2d0 Qz955 Qz255.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The ordered frame stack. The top continuation record rec lies just below its frame ev
   (rec+104 <= ev). A nested record saves the parent frame at +0, the previous record at +8 and
   kind <> 0 at +16, and the older stack starts above the frame (ev+280 <= prev). The base record
   has kind 0 at +16 and also keeps the outer ev and cur_cont at +0 and +8. All link cells
   therefore lie in [rec, rec+24) or at or above ev+280, so any write into [rec+24, ev+280),
   which covers the current frame and the rest of the current record, keeps the stack. *)
Inductive framed_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| framed_base ev:w2n base+104<=w2n ev ->frame_record ev ->gas_cell s base 16=panSem.Word(n2w 0) ->framed_chain s base base ev
| framed_link rec ev parent prev kind:w2n rec+104<=w2n ev ->frame_record ev ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->w2n ev+280<=w2n prev ->framed_chain s base prev parent ->framed_chain s base rec ev.
Definition stack_placement {F}(s:state 64 F) base oev ocont rec ev:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
framed_chain s base rec ev /\gas_cell s base 0=panSem.Word oev /\gas_cell s base 8=panSem.Word ocont.
(* Addresses that hold the stack: the cells of the top record or anything above the frame. *)
Definition stack_cells(rec ev a:word 64):=w2n rec<=w2n a<w2n rec+24 \/w2n ev+280<=w2n a.
Lemma framed_top {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->w2n rec+104<=w2n ev /\frame_record ev.
Proof. intros[ev' B R _|rec' ev' parent prev kind B R _ _ _ _ _ _];exact(conj B R). Qed.
Lemma frame_record_room ev:frame_record ev ->w2n ev+280<=scratchEnd /\scratchStart<=w2n ev.
Proof. intros(Lo & Hi & _);lia. Qed.
Lemma cell_offset(rec ev:word 64) k:frame_record ev ->w2n rec+104<=w2n ev ->k<=104 ->w2n(rec+n2w k)%w=w2n rec+k.
Proof.
intros R B K;destruct(frame_record_room ev R)as(Hi & _);apply frame_slot_offset.
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma framed_base_above {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->rec=base \/w2n ev+280<=w2n base.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[left;reflexivity|right].
destruct IH as[<-|Far];[lia|destruct(framed_top s base prev parent Tail)as(Bp & _);lia].
Qed.
Lemma framed_base_room {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->w2n base+104<=scratchEnd.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[|exact IH].
destruct(frame_record_room ev R);lia.
Qed.
Lemma base_offset {F}(s:state 64 F) base rec ev k:framed_chain s base rec ev ->k<=104 ->w2n(base+n2w k)%w=w2n base+k.
Proof.
intros Chain Kk;pose proof(framed_base_room s base rec ev Chain)as Hi;apply frame_slot_offset.
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.




(* Nested push at frame_open (kind <> 0, from start_child). *)


(* Base push at process_message's frame_open (kind 0): the outer ev and cur_cont are saved in
   the base record. *)
Theorem stack_base_push {F}(s t:state 64 F) oev ocont msg fp sp len gas bank ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) ->
has_word s(strlit "kind")(n2w 0) ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
empty_word s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),ret=ValWord child /\w2n child+280<=w2n sp /\stack_placement t rec oev ocont rec child.
Proof.
intros M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run.
destruct(frame_open_push_effect s t oev ocont(n2w 0)msg fp sp len gas bank ret M Ev Cc K Msg Fp Sp Low Order Hi
Place Room Len Fit Gas Bank Empty Run)as(child & rec & -> & Record & Gap & Below & Evt & Rt & L0 & L8 & L16 & _).
exists child,rec;split;[reflexivity|split;[exact Gap|]].
exact(conj Evt(conj Rt(conj(framed_base t rec child Below Record L16)(conj L0 L8)))).
Qed.
(* finish_child pop: ev = parent; cur_cont = lds(rec+8). *)


(* run_frames exit (kind word 0): ev = lds(cur_cont+0); cur_cont = lds(cur_cont+8) restores the
   outer ev and cur_cont saved in the base record. *)
Definition exit_ev:prog 64:=Assign Global(strlit "ev")(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 0)])).
Definition exit_cont:prog 64:=Assign Global(strlit "cur_cont")(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 8)])).
Definition is_frames_exit(x y:prog 64):bool:=match x,y with
| Assign Global k(panLang.Load One(Op asm.Add[Var Global c;panLang.Const z])),
Seq(Assign Global k'(panLang.Load One(Op asm.Add[Var Global c';panLang.Const e])))_=>
bool_decide(k=strlit "ev") && bool_decide(c=strlit "cur_cont") && bool_decide(z=n2w 0) &&
bool_decide(k'=strlit "cur_cont") && bool_decide(c'=strlit "cur_cont") && bool_decide(e=n2w 8)
| _,_=>false end.
Fixpoint exits_at(p:prog 64):bool:=match p with
| Seq x y=>is_frames_exit x y || exits_at x || exits_at y
| If _ x y=>exits_at x || exits_at y
| While _ x|Dec _ _ _ x|DecCall _ _ _ _ x=>exits_at x
| _=>false end.


Lemma global_increment_eval {F}(s:state 64 F) k w step:FLOOKUP(globals s)k=Some(ValWord w) ->
eval s(Op asm.Add[Var Global k;panLang.Const step])=Some(ValWord(w+step)%w).
Proof.
intro H;cbn [eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(w+(step+n2w 0))%w)=Some(ValWord(w+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem stack_exit {F}(u u1 u2:state 64 F) base oev ocont rec ev:
stack_placement u base oev ocont rec ev ->gas_cell u rec 16=panSem.Word(n2w 0) ->
evaluate(exit_ev,u)=(None,u1) ->evaluate(exit_cont,u1)=(None,u2) ->
rec=base /\FLOOKUP(globals u2)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u2)(strlit "cur_cont")=Some(ValWord ocont) /\
memory u2=memory u.
Proof.
intros(Ev & Cc & Chain & O0 & O8)K E1 E2.
assert(Rb:rec=base).
{ destruct Chain as[|rec' ev' parent prev kind _ _ _ _ K' Nz _ _];[reflexivity|rewrite K' in K;injection K as ->;contradiction]. }
subst rec.
destruct(global_assign_effect _ _ _ _ E1)as(v1 & V1 & ->).
destruct(load_scalar_word _ _ _ _ (global_increment_eval _ _ _ (n2w 0) Cc) V1)as(w1 & -> & M1).
change(gas_cell u base 0=panSem.Word w1)in M1;rewrite O0 in M1;injection M1 as <-.
destruct(global_assign_effect _ _ _ _ E2)as(v2 & V2 & ->).
assert(Cc1:FLOOKUP(globals(set_global(strlit "ev")(ValWord oev)u))(strlit "cur_cont")=Some(ValWord base))
by(cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact Cc).
destruct(load_scalar_word _ _ _ _ (global_increment_eval _ _ _ (n2w 8) Cc1) V2)as(w2 & -> & M2).
change(gas_cell u base 8=panSem.Word w2)in M2;rewrite O8 in M2;injection M2 as <-.
split;[reflexivity|];cbn [set_global set_globals globals memory];rewrite !FLOOKUP_UPDATE;cbn.
exact(conj eq_refl(conj eq_refl eq_refl)).
Qed.
(* Word stores into the current record above its link cells (start_child's cur_cont+24..96,
   frame_start/frame_exception's cur_cont+32) keep the stack. *)
Lemma store_effect {F} a e(s t:state 64 F):evaluate(panLang.Store a e,s)=(None,t) ->
exists dst v m,eval s a=Some(ValWord dst) /\eval s e=Some v /\mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m /\t=set_memory m s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(eval s a)as[[[dst]| |]|];try discriminate;destruct(eval s e)as[v|];try discriminate.
destruct(mem_stores _ _ _ _)as[m|]eqn:S;[|discriminate];intro E;injection E as <-.
exists dst,v,m;repeat split;assumption.
Qed.
End Qz956.

Module Qz957.
Import Base Classical.
Import words.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 Qz257 Qz954 Qz1e3 Qz96 Qz12c Qz136 Qz955 Qz956.
Open Scope N_scope.
(* Frame-neutral functions: those whose call closure avoids the five functions that assign ev
   or cur_cont. Their runs keep both globals, so a run from a placed state stays placed as long
   as its stores miss the stack cells. Stores at ev+k with k+8n <= 280 land inside the current
   frame and miss both the stack cells and everything below scratchStart. *)
Definition frame_specials:list funname:=map strlit["frame_open";"finish_child";"run_frames";"process_message";"process_create_message"].
Fixpoint callees(p:prog 64):list funname:=match p with
| Seq a b|If _ a b=>callees a++callees b
| While _ b|Dec _ _ _ b=>callees b
| DecCall _ _ f _ b=>f::callees b
| panLang.Call(Some(_,Some(_,(_,b))))f _=>f::callees b
| panLang.Call _ f _=>[f]
| _=>[] end.
Definition body_named(f:funname):prog 64:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with
| Some(_,(_,(b,_)))=>b | None=>panLang.Skip end.
Fixpoint call_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>
match todo with []=>seen|f::r=>if existsb(fun g=>bool_decide(g=f))seen then call_closure n seen r
else call_closure n(f::seen)(callees(body_named f)++r)end end.
Definition reaches_special(f:funname):bool:=
existsb(fun g=>existsb(fun h=>bool_decide(g=h))frame_specials)(call_closure 5000 [] [f]).
Definition neutral_names:list funname:=Eval vm_compute in
List.filter(fun f=>negb(reaches_special f))(map fst(functions guestAst)).
Definition neutral(f:funname):bool:=existsb(fun g=>bool_decide(g=f))neutral_names.
Example neutral_frame_globals:
List.forallb(Qz257.entry_ok(strlit "ev")neutral)(functions guestAst)=true /\
List.forallb(Qz257.entry_ok(strlit "cur_cont")neutral)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Section Neutral.
Context {F:Type}.
(* Inside a neutral call every reached state has the caller's ev and cur_cont. *)
Lemma neutral_reached_globals(st:state 64 F) f args pc ls sh p u:
code st=guest_table ->neutral f=true ->Qz1d0.entry_call st f args pc ls sh ->
reached pc(set_locals ls(dec_clock st))p u ->
FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals st)(strlit "ev") /\
FLOOKUP(globals u)(strlit "cur_cont")=FLOOKUP(globals st)(strlit "cur_cont").
Proof.
intros C N Entry Path;destruct neutral_frame_globals as(Gev & Gcc).
split;[exact(proj2(reached_keeps_key(strlit "ev")neutral Gev pc(set_locals ls(dec_clock st))p u C(allowed_callee(strlit "ev")neutral Gev st f args pc ls sh C Entry N)Path))|
exact(proj2(reached_keeps_key(strlit "cur_cont")neutral Gcc pc(set_locals ls(dec_clock st))p u C(allowed_callee(strlit "cur_cont")neutral Gcc st f args pc ls sh C Entry N)Path))].
Qed.
(* A neutral call keeps the placement when its reached stores miss the stack cells. *)


End Neutral.
(* Frame geometry: words written at ev+k, ev+k+8, ... with k+8n <= 280 miss every address
   outside [ev, ev+280). *)
Lemma frame_words_miss(ev a:word 64) k ws:frame_record ev ->k+8*N.of_nat(length ws)<=280 ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a(ev+n2w k)%w ws.
Proof.
intros R;destruct(frame_record_room ev R)as(Hi & Lo);revert k;induction ws as[|w ws IH];intros k Fit Out;[exact I|].
cbn [misses_words length]in *;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite frame_slot_offset in Eq;
[|unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia];lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;[lia|exact Out].
Qed.
End Qz957.

Module Qz958.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz256.
Open Scope N_scope.
(* A generic local-shape invariant: for any per-name predicate good on shapes satisfied by every
   declaration in the guest (parameters, Dec, DecCall), every bound local at every reached state
   of guest code has a good shape. *)
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with
| Dec v sh _ b=>(v,sh)::body_decls b
| DecCall v sh _ _ b=>(v,sh)::body_decls b
| Seq a b|If _ a b=>body_decls a++body_decls b
| While _ b=>body_decls b
| Call(Some(_,Some(_,(_,h))))_ _=>body_decls h
| _=>[] end.
Definition all_decls:list(varname*shape):=
List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Lemma guest_table_in f d:FLOOKUP guest_table f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold guest_table at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma valid_local {F}(s:state 64 F) x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w /\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64)) x v:
LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn [MAP ZIP] in I;destruct I as[E|I];[injection E as <- <-;left;cbn in *;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Section Good.
Variable good:varname->shape->bool.
Fixpoint decls_good(p:prog 64):bool:=match p with
| Dec v sh _ b=>good v sh && decls_good b
| DecCall v sh _ _ b=>good v sh && decls_good b
| Seq a b|If _ a b=>decls_good a && decls_good b
| While _ b=>decls_good b
| Call(Some(_,Some(_,(_,h))))_ _=>decls_good h
| _=>true end.
Definition function_good(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
decls_good(fst(snd(snd d))) && forallb(fun ps=>good(fst ps)(snd ps))(fst(snd d)).
Hypothesis guest_good:forallb function_good(functions guestAst)=true.
Lemma guest_function_good f d:FLOOKUP guest_table f=Some d ->function_good(f,d)=true.
Proof.
intros L;pose proof guest_good as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
Definition gl_map(m:fmap varname(v 64)):=forall x v,FLOOKUP m x=Some v ->good x(shape_of v)=true.
Definition good_locals {F}(s:state 64 F):=gl_map(locals s).
Lemma gl_empty:gl_map FEMPTY.
Proof. intros x v L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma gl_update m x v:gl_map m ->good x(shape_of v)=true ->gl_map(m |+ (x,v)).
Proof.
intros W S y w L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as <-;exact S|exact(W y w L)].
Qed.
Lemma gl_valid m x v w:gl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->gl_map(m |+ (x,v)).
Proof. intros W L S;apply(gl_update m x v W);rewrite S;exact(W x w L). Qed.
Lemma gl_restore m x o:gl_map m ->(forall v,o=Some v ->good x(shape_of v)=true) ->gl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn [res_var].
- exact(gl_update m x v W(O v eq_refl)).
- intros y w L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w L)].
Qed.
Lemma entry_good_locals {F}(s:state 64 F) f vs b ls rt:code s=guest_table ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->gl_map ls /\decls_good b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
pose proof(guest_function_good f _ T)as Ok;unfold function_good in Ok;cbn [fst snd] in Ok.
apply Bool.andb_true_iff in Ok as(Body & Params);split;[|exact Body].
intros x v Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(Params _ In_).
Qed.
Local Opaque evaluate guest_table.
Lemma child_decls_good {F} p(s:state 64 F) q u:child_run p s q u ->code s=guest_table ->decls_good p=true ->decls_good q=true.
Proof.
intros Step C Q;destruct Step;cbn [decls_good] in Q;repeat match type of Q with(_ && _)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;
try assumption;try(destruct(negb _);assumption);
try match goal with H:entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);exact(proj2(entry_good_locals _ _ vs _ _ _ C L))end.
Qed.
Ltac gl_close W:=first[exact W|exact gl_empty].
Lemma run_good_locals {F}(x:prog 64*state 64 F):code(snd x)=guest_table ->decls_good(fst x)=true ->good_locals(snd x) ->
forall r t,evaluate x=(r,t) ->good_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->good_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->good_locals v).
{ intros q u Step Wu;exact(IH(q,u)(child_decreases _ _ _ _ Step)
(path_code _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(child_decls_good _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact W.
- (* Dec *) cbn [decls_good] in Q;apply Bool.andb_true_iff in Q as(D & _).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Wd:good_locals(set_var x val st)).
{ apply(gl_update(locals st)x val W);rewrite <-S;exact D. }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(gl_restore(locals u)x _ Du);intros w L;exact(W x w L).
- (* Assign *) destruct(eval st e)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(gl_valid _ _ _ _ W L Sh).
- (* Primitive *) destruct(OPT_MMAP _ _);[|injection E as <- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(gl_valid _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- (* Seq *) destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as <- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
- (* If *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as <- <-;exact W.
- injection E as <- <-;exact W.
- (* Call *) destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(entry_good_locals st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;first[exact D|exact gl_empty]].
+ destruct(negb _)in E;[injection E as <- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[exact D|exact gl_empty|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & Lw & Sh);exact(gl_valid _ _ _ _ W Lw Sh).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;exact gl_empty].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact gl_empty].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w & Lw & Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(gl_valid _ _ _ _ W Lw Shw)_ _ E).
- (* DecCall *) cbn [decls_good] in Q;apply Bool.andb_true_iff in Q as(Dk & _).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(entry_good_locals st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;first[exact D|exact gl_empty]].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
assert(Wk:good_locals(set_var x val(set_locals(locals st)u))).
{ apply(gl_update(locals st)x val W);rewrite S;exact Dk. }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(gl_restore(locals z)x _ Dz);intros w Lw;exact(W x w Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- (* ShMemLoad *) destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;exact W].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lk;try solve[injection E as <- <-;exact W].
unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;first[exact W|exact gl_empty|(apply(gl_update(locals st)x _ W);exact(W x _ Lk))].
+ repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;gl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- injection E as <- <-;exact W.
Qed.
(* Every state reached from a word-local state inside guest code is word-local. *)
Theorem reached_good_locals {F} root(start:state 64 F) p s:code start=guest_table ->decls_good root=true ->good_locals start ->
reached root start p s ->good_locals s /\decls_good p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws & Qp);pose proof(path_code _ _ C _ _ Path)as Cs;split;[|exact(child_decls_good _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(gl_update(locals s)x val Ws);rewrite <-H0;exact D.
- exact Ws.
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(Q1 & _);exact(run_good_locals(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs & _ & L & _);exact(proj1(entry_good_locals s _ vs body ls rt Cs L)).
- destruct H as(vs & _ & L & _);exact(proj1(entry_good_locals s _ vs body ls rt Cs L)).
- exact Ws.
- exact(run_good_locals(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w & Lw & Sh);exact(gl_valid _ _ _ _ Ws Lw Sh).
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(gl_update(locals s)key val Ws);rewrite H1;exact D.
Qed.
End Good.
End Qz958.

Module Qz959.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz256.
Open Scope N_scope.
Import Qzf Qz1d0 Qz1dd Qz256.
Open Scope N_scope.
Import Qz953 Qz957 Qz958.
Open Scope N_scope.
(* Fragments that never end in an EvmErr exception: no Raise EvmErr, and every callee is in a
   set of functions whose bodies satisfy the same check. *)
Definition evm_tag:mlstring:=strlit "EvmErr".
Fixpoint evm_free(allow:funname->bool)(p:prog 64):bool:=match p with
| Raise e _=>negb(bool_decide(e=evm_tag))
| Dec _ _ _ b|While _ b=>evm_free allow b
| DecCall _ _ f _ b=>allow f && evm_free allow b
| Seq a b|If _ a b=>evm_free allow a && evm_free allow b
| Call c f _=>allow f && match c with Some(_,Some(_,(_,b)))=>evm_free allow b | _=>true end
| _=>true end.
Fixpoint raises_evm(p:prog 64):bool:=match p with
| Raise e _=>bool_decide(e=evm_tag)
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>raises_evm b
| Seq a b|If _ a b=>raises_evm a || raises_evm b
| Call(Some(_,Some(_,(_,b)))) _ _=>raises_evm b
| _=>false end.
Definition evm_risky:list funname:=map strlit
["check_gas"; "charge_gas"; "charge_state_gas"; "stack_pop"; "stack_push"; "stack_push_word"; "stack_push_bool";
"charge_with_memory"; "require_not_static"; "op_add"; "op_mul"; "op_sub"; "op_div"; "op_sdiv"; "op_mod";
"op_smod"; "op_addmod"; "op_mulmod"; "op_exp"; "op_signextend"; "op_lt"; "op_gt"; "op_slt"; "op_sgt"; "op_eq";
"op_iszero"; "op_and"; "op_or"; "op_xor"; "op_not"; "op_byte"; "op_shl"; "op_shr"; "op_sar"; "op_clz";
"op_keccak"; "op_jump"; "op_jumpi"; "op_pc"; "op_gas"; "op_jumpdest"; "op_mstore"; "op_mstore8"; "op_mload";
"op_msize"; "op_mcopy"; "op_pop"; "op_push"; "op_dup"; "op_swap"; "decode_single"; "op_dupn"; "op_swapn";
"op_exchange"; "op_log"; "op_sload"; "op_sstore"; "op_tload"; "op_tstore"; "op_address"; "op_balance";
"op_origin"; "op_caller"; "op_callvalue"; "op_calldataload"; "op_calldatasize"; "copy_from_buffer";
"op_calldatacopy"; "op_codesize"; "op_codecopy"; "op_gasprice"; "op_extcodesize"; "op_extcodecopy";
"op_returndatasize"; "op_returndatacopy"; "op_extcodehash"; "op_selfbalance"; "op_basefee"; "op_blobhash";
"op_blobbasefee"; "op_blockhash"; "op_coinbase"; "op_timestamp"; "op_number"; "op_gaslimit"; "op_chainid";
"op_prevrandao"; "op_slotnum"; "op_return"; "op_revert"; "op_selfdestruct"; "set_delegation";
"prepare_dispatch"; "op_dispatch"; "frame_prologue"; "frame_start"; "finish_child"; "run_frames";
"start_child"; "depth0_prepare"; "process_message"; "create_finish"; "process_create_message";
"generic_create"; "op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall";
"op_staticcall"; "process_message_call"; "pre_p256verify"; "pre_alt_bn128_add"; "pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check"; "pre_bls_g1_add"; "pre_bls_g1_msm"; "pre_bls_g2_add"; "pre_bls_g2_msm";
"pre_bls_pairing"; "pre_bls_map_fp_to_g1"; "pre_bls_map_fp2_to_g2"; "pre_kzg_point_evaluation"; "pre_identity";
"pre_sha256"; "pre_ecrecover"; "pre_ripemd160"; "pre_blake2f"; "pre_modexp"; "run_precompile";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "process_transaction";
"process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3";
"attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition evm_quiet_fn(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))evm_risky).
Example evm_quiet_table:forallb(fun d=>negb(evm_quiet_fn(fst d)) || evm_free evm_quiet_fn(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma quiet_callee {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->evm_quiet_fn f=true ->
evm_free evm_quiet_fn b=true.
Proof.
intros C(vs & _ & L & _)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof evm_quiet_table as All;rewrite forallb_forall in All.
pose proof(All _(Qz958.guest_table_in f _ T))as Ok;cbn [fst snd] in Ok;rewrite A in Ok;exact Ok.
Qed.
Theorem evm_free_sound {F}(x:prog 64*state 64 F):code(snd x)=guest_table ->evm_free evm_quiet_fn(fst x)=true ->
forall r t,evaluate x=(r,t) ->forall v,r<>Some(Exception evm_tag v).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs K r t E w ->.
assert(Desc:forall q u,child_run p st q u ->evm_free evm_quiet_fn q=true ->forall x v,evaluate(q,u)<>(Some(Exception evm_tag x),v)).
{ intros q u Step Kq x v Ev;exact(IH(q,u)(child_decreases _ _ _ _ Step)(path_code _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))Kq _ _ Ev x eq_refl). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [evm_free] in K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
- destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as -> _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as -> _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E)|exact(Desc _ _ Step K2 _ _ E)].
- destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:v<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;try discriminate E;
try solve[exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ _ E)];
injection E;intros;subst;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B).
+ exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ _ E).
- apply Bool.andb_true_iff in K as(Kf & Kh).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(quiet_callee st f l b ls sh Cs Entry Kf)as Kb.
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
destruct o as[[dst h]|].
+ destruct h as[[label[binding body]]|].
* destruct(bool_decide(tag=label))eqn:Tag.
-- apply bool_decide_spec in Tag;subst label.
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)Kh _ _ E).
-- injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
* injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
+ injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
- apply Bool.andb_true_iff in K as(Kf & Kq).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(quiet_callee st f l b ls rsh Cs Entry Kf)as Kb.
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val|tag exn|]|];try discriminate E.
+ destruct(_ && _)%bool eqn:Shp;[|discriminate E];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as -> _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Kq _ _ Tail).
+ injection E as Et _;subst tag;exact(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)Kb _ _ B).
- destruct(FLOOKUP(eshapes st)eid),(eval st e);try discriminate E;destruct(_ && _)%bool;[|discriminate E].
injection E as Eq _;subst eid;rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in K;discriminate K.
Qed.
End Qz959.

Module Qz95a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz787 Qz37b Qz782 Qz786 Qz489 Qz483 Qz1d0 Qz1dd Qz30f Qzf Qz257 Qz37d Qz12c Qz3c6 Qz375 Qz959.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem root_tag_action_from_exit {F} root(start:state 64 F)site f args ev rec:
code start=guest_table ->leaves_active f=true ->
(forall s body ls rt r t,reached root start site s ->
Qz1d0.entry_call s f args body ls rt ->
singleton_root s ev rec ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
holds(word_points_to(rec+n2w 16)%w(panSem.Word(n2w 0)))(memory t)) ->
preserves_invocation root start(fun s=>root_credit s ev rec word_root_cap)site f args.
Proof.
intros Code Allowed Frame s body ls rt r t At Credit Enter Run Flow.
apply single_root_credit in Credit.
pose proof(path_code _ _ Code _ _ At)as SiteCode.
pose proof(Frame s body ls rt r t At Enter Credit Run Flow)as Tag.
assert(Keep:forall key,
List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Closure.
exact(run_keeps_key _ _ Closure(body,set_locals ls(dec_clock s)) SiteCode
(allowed_callee _ _ Closure _ _ _ _ _ _ SiteCode Enter Allowed)r t Run). }
apply single_root_credit;destruct Credit as(Ev & Cur & _).
unfold singleton_root;rewrite(Keep _ (proj1 active_writer_table)),(Keep _ (proj2 active_writer_table)).
exact(conj Ev(conj Cur Tag)).
Qed.

Definition prologue_exit_tags {F}(en:state 64 F)ev rec:Prop:=
forall site f args,prologue_mutates f=true ->calls_here site f args ->
forall s body ls rt r t,reached prologue en site s ->
Qz1d0.entry_call s f args body ls rt ->
singleton_root s ev rec ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
holds(word_points_to(rec+n2w 16)%w(panSem.Word(n2w 0)))(memory t).

Theorem prologue_actions_from_exit_tags {F}(en:state 64 F)ev rec:
code en=guest_table ->prologue_exit_tags en ev rec ->
prologue_actions en ev rec word_root_cap.
Proof.
intros Code Tags site f args Mut Here.
apply(root_tag_action_from_exit prologue en site f args ev rec Code);
[|exact(Tags site f args Mut Here)].
unfold prologue_mutates,prologue_writers in Mut;apply existsb_exists in Mut as(name & Seen & Same).
apply bool_decide_spec in Same;subst f.
destruct Seen as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

Lemma quiet_call_finishes_as_return {F}(s t:state 64 F) f args body ls rt r:
code s=guest_table ->evm_quiet_fn f=true ->
Qz1d0.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
exists ret,r=Some(panSem.Return ret).
Proof.
intros Code Quiet Enter Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
- exists ret;reflexivity.
- subst tag;exfalso.
pose proof(quiet_callee s f args body ls rt Code Enter Quiet)as Checked.
exact(evm_free_sound (body,set_locals ls(dec_clock s)) Code Checked _ _ Run payload eq_refl).
Qed.
End Qz95a.

Module Qz95b.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics Parameters.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz78a Qz4f8.
Import Qz951 Qz952.

Theorem reached_frame_start_mapped_root {F}(s t:state 64 F) ev rec ret:
mapped s ->empty_word s ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
(forall entry z r,reached (function_body guestFn_frame_start) s prologue entry ->
state_frame entry=state_frame s ->prologue_exit r ->evaluate(prologue,entry)=(r,z) ->singleton_root z ev rec) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros M Em Gap Cells Pro Run;destruct(reached_frame_start_path _ _ _ (proj1 M) Run) as(en & z & before & last & Entry & C & At & Path & Tail & End).
apply(singleton_root_frame last t _ _ End), (startup_tail_root before last _ _ ret);[|exact Tail].
destruct Path as[(value & Body & Eq)|(exn & handler & Body & Err & Eq & Hcode & Catch)].
- exact(singleton_root_frame z before _ _ Eq (Pro en z (Some(panSem.Return value)) At Entry Logic.I Body)).
- pose proof(Pro en z (Some(Exception(strlit "EvmErr")exn)) At Entry eq_refl Body) as Credit.
destruct(caught_handler_body handler before exn Hcode Err Catch) as(err & ls & u & rv & _ & Local & Hand & Res).
set(st:=set_locals ls(dec_clock handler)) in Hand;assert(Hst:state_frame st=state_frame z) by exact Eq.
assert(Men:mapped en) by(split;[exact C|change(memaddrs(state_frame en)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Entry;exact(proj2 M)]).
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Body Men).
assert(Mst:mapped st) by(split;[exact Hcode|change(memaddrs(state_frame st)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Hst;exact(proj2 Mz)]).
assert(Een:empty_word en) by(change(empty_word(state_frame en));rewrite Entry;exact Em).
assert(Ez:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") Een Body).
assert(Est:empty_word st) by(change(empty_word(state_frame st));rewrite Hst;exact Ez).
apply(singleton_root_frame u before _ _ (f_equal (@memory_globals F) Res)).
exact(mapped_handler_root st u ev rec err rv Mst Est (singleton_root_frame z st _ _ (f_equal (@memory_globals F) Hst) Credit) Gap Cells Local Hand).
Qed.

Import Qz95a Qz1e3 Qz136.

Local Lemma start_call_has_clock {F}(x y:state 64 F):
evaluate(Qz312.start_call,x)=(None,y) ->clock x<>0.
Proof.
intros Run Zero;rewrite evaluate_eqn in Run;cbn[Qz312.start_call evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[body[ls sh]]|]in Run;[|discriminate Run].
rewrite Zero in Run;discriminate Run.
Qed.




Import Qz7d9.

Lemma reached_subrun_clock {F} root (start:state 64 F) p s r t outcome last:
reached root start p s ->evaluate(root,start)=(r,t) ->
evaluate(p,s)=(outcome,last) ->clock t<=clock last.
Proof.
intros Path Root Run.
assert(Bound:clock(snd(evaluate(root,start)))<=clock(snd(evaluate(p,s)))).
{ clear Root Run;induction Path;[reflexivity|].
exact(N.le_trans _ _ _ IHPath(child_exit_clock _ _ _ _ H)). }
rewrite Root,Run in Bound;exact Bound.
Qed.

Theorem reached_launch_with_returning_prologue input ctxt s0 k x y(s:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call(set_clock k s0)process_launch_tail x ->
evaluate(Qz312.start_call,x)=(None,y) ->memory_globals s=memory_globals y ->
(exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec) ->
(forall en fin outcome ev rec,
reached Qz15.entry_call (set_clock k s0) prologue en ->
state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->
prologue_exit outcome ->clock y<=clock fin ->singleton_root fin ev rec) ->
root_structure s.
Proof.
intros D At Call End Prep Tags;set(start:=set_clock k s0)in *.
assert(Code:code start=guest_table)by(change(code s0=guest_table);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped x).
{ split;[exact(path_code _ _ Code _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(declaration_domain _ _ _ D)]. }
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call process_launch_tail x
(strlit "evm_empty")D At(or_introl eq_refl))as Em.
destruct Prep as(ev & rec & Root & Gap & Cells & Record & Floor).
pose proof(start_call_has_clock x y Call)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)
as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & ->).
assert(Declaration:FLOOKUP guest_table(strlit "frame_start")=
Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 M)Declaration L)as ->.
assert(En:Qz1d0.entry_call x(strlit "frame_start")[](function_body guestFn_frame_start)ls sh).
{ exists [];exact(conj eq_refl(conj L Tick)). }
assert(Act:reached Qz15.entry_call start (function_body guestFn_frame_start)(set_locals ls(dec_clock x))).
{ refine(reached_child _ _ Qz312.start_call x _ _ _
(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
exists ev,rec;apply(singleton_root_frame z s ev rec End).
apply(reached_frame_start_mapped_root (set_locals ls(dec_clock x)) z ev rec ret M Em Gap Cells);
[|exact Body].
intros entry fin r Inside Frame Outcome Run.
assert(Fx:state_frame entry=state_frame x)by exact Frame.
pose proof(reached_trans _ _ _ _ _ _ Act Inside)as Real.
assert(Time:clock z<=clock fin).
{ exact(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Body Run). }
exact(Tags entry fin r ev rec Real Fx Root Record Floor Gap Run Outcome Time).
Qed.
End Qz95b.

Module Qz95c.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz33e Qz30c Qz310 Qz2c4 Qz1dd Qz30f Qz1d0 Qz33f Qz312 Qzf Qz15 Qza1.

Open Scope N_scope.

Theorem timed_driver_startup_cutoff {F}(start en:state 64 F):code start=guest_table ->
reached Qz15.entry_call start driver_body en ->
exists x y,clock en<clock x /\clock en+1<=clock y /\reached Qz15.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
memory_globals en=memory_globals y.
Proof.
intros Code R;destruct driver_origins_checked as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start en driver_body Code eq_refl eq_refl R eq_refl) as(p & u & At & Edge & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
assert(Tick:clock u<>0) by(destruct Enter as(vs & A & L & T);exact T).
unfold driver_named in N;apply bool_decide_spec in N;subst f.
assert(I:invokes_driver p=true).
{ destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> _];reflexivity. }
destruct(reached_incoming _ _ _ D1 P1 Qz15.entry_call start u p Code eq_refl eq_refl At I) as(q & v & Prev & Link & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply driver_tail_exact in T;subst q.
assert(S:u=v).
{ unfold driver_tail in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(reached_incoming _ _ _ D2 P2 Qz15.entry_call start v driver_tail Code eq_refl eq_refl Prev eq_refl) as(q & x & Init & Before & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as Earlier.
apply start_tail_exact in T;subst q;unfold process_launch_tail in Before;inversion Before;subst.
exists x,v;split;[change(clock v-1<clock x);lia|].
split;[change(clock v-1+1<=clock v);lia|].
split;[exact Init|split;[assumption|reflexivity]].
Qed.
End Qz95c.

Module Qz95d.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz95b Qz5dd Qz782 Qz34e Qz312 Qz200 Qz33f Qz15 Qz1d0 Qzf Qzd Qz136 Qz787 Qz2d0 Qz4f8 Qz33e Qz95a Qza0 Qz375 Qz37b Qz95c.

Open Scope N_scope.







Theorem timed_launch_with_returning_prologue input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
(forall x,lower<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec) ->
(forall x en fin outcome ev rec,
lower<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
reached Qz15.entry_call start prologue en ->state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
evaluate(prologue,en)=(outcome,fin) ->prologue_exit outcome ->lower<=clock fin ->
singleton_root fin ev rec) ->
forall s,lower<=clock s+1 ->reached Qz15.entry_call start driver_body s ->root_structure s.
Proof.
intros D start Prepared Prologue s Cutoff At.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(timed_driver_startup_cutoff start s Code At)as(x & y & Before & After & Origin & Call & Same).
assert(Low:lower<=clock x)by lia.
exact(reached_launch_with_returning_prologue input ctxt s0 k x y s D Origin Call Same
(Prepared x Low Origin)
(fun en fin outcome ev rec P E R Fm S G Run End Time=>
Prologue x en fin outcome ev rec Low Origin P E R Fm S G Run End ltac:(lia))).
Qed.
End Qz95d.

Module Qz95e.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz33e Qz136 Qz7ca Qz375 Qza0 Qz1d0 Qz312 Qz37b Qz782 Qz15 Qz95d Qz787.

Open Scope N_scope.

Definition timed_root_structure {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
forall s,lower<=clock s+1 ->reached Qz15.entry_call start driver_body s ->root_structure s.

Definition returning_prologue_roots {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
forall launch en fin outcome ev rec,
lower<=clock launch ->reached Qz15.entry_call start process_launch_tail launch ->
reached Qz15.entry_call start prologue en ->state_frame en=state_frame launch ->
singleton_root launch ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->prologue_exit outcome ->
lower<=clock fin ->singleton_root fin ev rec.
End Qz95e.

Module Qz95f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz73c Qz736 Qz733 Qz71c Qz717 Qz719 Qz71a.
Import Qz744 Qz745 Qz73f Qz746 Qz26 Qz6c1 Qz11d Qz11c.
Import Qz6f Qzb Qz1e3 Qz102 Qz747 Qz269 Qz209 Qzf6 Qz263 Qz45f.
Import Qz748 Qz75d Qz75b Qz757 Qz52e.
Import Qz12c Qz70 Qz193 Qz194 Qz191 Qz752 Qz762 Qz760 Qz530 Qzc4 Qzb0 Qz75c.
Import words.

Import Qz771 Qz197 Qzeb Qz6f Qz772 Qz104 Qz105.
Import Qz207 Qz773 Qz774 Qz775 Qz769 Qz275 Qz364 Qz6df Qz6e8 Qz6f0 Qz6f7 Qz36b Qz36a Qz6e7 Qz352 Qz37a Qz776.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz73c Qz736 Qz733 Qz71c Qz717 Qz719 Qz71a.
Import Qz744 Qz745 Qz73f Qz746 Qz26 Qz6c1 Qz11d Qz11c.
Import Qz6f Qzb Qz1e3 Qz102 Qz747 Qz269 Qz209 Qzf6 Qz263 Qz45f.
Import Qz748 Qz75d Qz75b Qz757 Qz52e.
Import Qz12c Qz70 Qz193 Qz194 Qz191 Qz752 Qz762 Qz760 Qz530 Qzc4 Qzb0 Qz75c.
Import words.

Import Qz771 Qz197 Qzeb Qz6f Qz772 Qz104 Qz105.
Import Qz207 Qz773 Qz774 Qz775 Qz769 Qz275 Qz364 Qz6df Qz6e8 Qz6f0 Qz6f7 Qz36b Qz36a Qz6e7 Qz352 Qz37a Qz776.
Import Parameters.

Import Qz3df Qz77d Qz77a Qz77b Qz779 Qz3f2 Qz77c Qz778 Qz3e1 Qz746 Qz384 Qz1dd Qz747.
Import Qz77e Qz749 Qz74a.
Import Qz751.
Import Qz77f Qz773 Qz46b Qz468.
Import Qz7cd.
Import Qz87e Qz757.
Import Qz885.
Import Qz8c0.
Import Qz8c4 Qz8ca Qz102.
Import Qz8d4 Qz8b6.
Import Qz8e2 Qz8e0.

Import Qz932.
Import Qz89b Qz8e8 Qz943 Qz946 Qz8e9 Qz92b Qz94d Qz925 Qz926 Qz8e7.
Import Qz94f Qz782.
Import Qz479 Qz87a Qz7ca.
Import Qz339 Qz7ad Qz950 Qz33b Qz777 Qz6df Qz6f7 Qz775 Qz275 Qz6e8 Qz774.
Definition output_pair_checks {F}(start:state 64 F):=forall tag s,
(tag=system_pair \/tag=transaction_pair) ->reached Qz15.entry_call start(scratch_restore tag)s ->
unpaired_releases_from Qz15.entry_call start(clock s+1) ->saved_pair_words Qz15.entry_call start(clock s+1) ->
pair_words_check tag s=true.


Import Qz45f Qz95e.
End Qz95f.

Module Qz960.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4d4 Qz11 Qz4a4.
Definition stack_in_bounds {F}(s:state 64 F) ev:=
cell_nat s ev 16<=cell_nat s ev 232 /\cell_nat s ev 232<=1024.
Lemma discarded_push_throws {F}(s t:state 64 F) args ev err:mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->
evaluate(discard "stack_push" args,s)=(Some(Exception(strlit "EvmErr")err),t) ->
cell_nat s ev 16=1024 /\err=ValWord(n2w 3) /\memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Bound E;unfold stack_in_bounds,cell_nat in Bound|-*.
destruct(gas_cell s ev 16) as[sp] eqn:Sp;destruct(gas_cell s ev 232) as[cap] eqn:Cap.
rewrite evaluate_eqn in E;cbn [discard evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[p[ls rt]]|] eqn:L;[|discriminate E].
assert(Fn:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_stack_push,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(function_body guestFn_stack_push,_)) as[[r|]z] eqn:B;[destruct r|];try discriminate E.
- destruct(negb _) in E;discriminate E.
- injection E as -> -> <-.
exact(caught_stack_push (set_locals ls(dec_clock s)) z ev sp cap err M Frame Ev Sp Cap (proj1 Bound)(proj2 Bound) B).
Qed.
End Qz960.

Module Qz961.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4d4 Qz11 Qz4a4.
Import Qz960 Qz1e8 Qz2c0 Qz99 Qzc4.
Definition free_result_slot {F}(s:state 64 F) ev:=stack_in_bounds s ev /\cell_nat s ev 16<1024.
Theorem returned_pop_frees_slot {F}(s t:state 64 F) ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
cell_nat t ev 16+1=cell_nat s ev 16 /\free_result_slot t ev.
Proof.
intros Ev (Size & Cap) Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & last & Read & Rest & End).
change(eval s(gas_load(strlit "ev")16)=Some v) in Read;destruct(scalar_load_word _ _ _ Read) as(sp & ->).
destruct(after_raise_guard _ _ _ _ _ _ _ Rest) as(Test & _).
assert(Pos:sp<>n2w 0).
{ intro Z;rewrite Z in Test;cbn [eval set_var set_locals locals] in Test;rewrite FLOOKUP_UPDATE in Test;discriminate Test. }
pose proof(read_cell_word _ _ _ _ (gas_address_eval s _ ev 16 Ev) Read) as Cell.
destruct(stack_pop_frame s t ev sp ret Ev Read Run) as(_ & New & Other).
assert(Unchanged:cell_nat t ev 232=cell_nat s ev 232).
{ unfold cell_nat,gas_cell;rewrite Other;[reflexivity|intro Eq;apply(proj1(Qzb4.offset_equal ev 232 16 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate Eq]. }
assert(S:cell_nat s ev 16=w2n sp) by(unfold cell_nat,gas_cell;rewrite Cell;reflexivity).
assert(Positive:0<w2n sp) by(destruct(N.eq_dec (w2n sp) 0) as[Z|NZ];[exfalso;apply Pos;rewrite <-(n2w_w2n sp),Z;reflexivity|lia]).
assert(H:cell_nat t ev 16=w2n sp-1).
{ unfold cell_nat;rewrite New;change(w2n(sp-n2w 1)%w=w2n sp-1);rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);reflexivity. }
unfold free_result_slot,stack_in_bounds;lia.
Qed.
End Qz961.

Module Qz962.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4d4 Qz11 Qz4a4.
Import Qz960 Qz2c0 Qz99 Qzc4.
Import Qz961 Qzb0 Qz250 Qz490.
Import Qz1ff Qz1e5 Qz1e4 Qzd5 Qz1e8.
Definition operand_binding_price (f:mlstring):option N:=
if bool_decide(f=strlit "stack_pop") then Some 1 else
if bool_decide(f=strlit "to_address_masked") then Some 0 else None.
Lemma operand_binding_height {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
stack_in_bounds s ev ->binding_reaches s t key f args ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\stack_in_bounds t ev /\cell_nat t ev 16+cost=cell_nat s ev 16 /\cell_nat t ev 232=cell_nat s ev 232.
Proof.
intros Check M Fm Ev Bounds (vs & b & ls & sh & rv & z & Args & Look & Run & ->).
assert(Room:w2n ev+280<=dimword 64) by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
unfold operand_binding_price in Check;destruct(bool_decide(f=strlit "stack_pop")) eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as <-.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
set(en:=set_locals ls(dec_clock s)) in *.
destruct(returned_pop_frees_slot en z ev rv Ev Bounds Run) as(H & Valid & _).
destruct(gas_cell en ev 16) as[sp] eqn:S.
assert(R:eval en(frame_slot 16)=Some(ValWord sp)) by(apply(frame_slot_read en ev 16 sp Ev);[apply(scalar_frame_access en ev 16 M Fm);lia|exact S]).
destruct(stack_pop_frame en z ev sp rv Ev R Run) as(G & _ & Other).
assert(Cap:cell_nat z ev 232=cell_nat en ev 232).
{ unfold cell_nat,gas_cell;rewrite Other;[reflexivity|intro Eq;apply(proj1(Qzb4.offset_equal ev 232 16 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate Eq]. }
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|exact(conj Valid (conj H Cap))].
- destruct(bool_decide(f=strlit "to_address_masked")) eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as <-|discriminate Check].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev rv (proj1 M) Ev ltac:(lia) Run) as(G & Mem).
assert(Same:forall off,off=16 \/off=232 ->cell_nat z ev off=cell_nat s ev off).
{ intros off D;unfold cell_nat,gas_cell;rewrite Mem;[reflexivity|left;destruct D as[->| ->];rewrite frame_address by lia;lia]. }
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
change(stack_in_bounds z ev /\cell_nat z ev 16+0=cell_nat s ev 16 /\cell_nat z ev 232=cell_nat s ev 232).
unfold stack_in_bounds in *;rewrite !Same by auto;lia.
Qed.
End Qz962.

Module Qz963.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4d4 Qz11 Qz4a4.
Import Qz960 Qz1e8 Qz2c0 Qz99 Qzc4.
Import Qz961 Qzb0 Qz250 Qz490.
Import Qz962 Qz1e5.
Fixpoint scan_message_operands (fuel:nat)(p:prog 64):prog 64*N:=
match fuel,p with
|S k,DecCall _ _ f _ rest=>match operand_binding_price f with
|Some cost=>let '(tail,n):=scan_message_operands k rest in (tail,cost+n)
|None=>(p,0) end
|_,_=>(p,0) end.
Theorem scan_message_operands_sound {F} fuel p root(start s t:state 64 F) ev ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\stack_in_bounds u ev /\cell_nat u ev 16+n=cell_nat s ev 16 /\cell_nat u ev 232=cell_nat s ev 232.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Stack Site E.
Ltac unchanged_scan S st last:=injection S as <- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;lia]]]]].
- unchanged_scan Scan s t.
- destruct p;try solve[unchanged_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name) in *;set(rest:=q) in * end.
cbn [scan_message_operands] in Scan;destruct(operand_binding_price f) as[cost|] eqn:Price;[|unchanged_scan Scan s t].
destruct(scan_message_operands k rest) as[q consumed] eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call) as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u) in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es) by(exists vs,b,ls,rt,val,z;auto) end.
destruct(operand_binding_height s mid _ f _ ev cost Price M Fm Ev Stack Bind) as(Em & Valid & H & Cap).
assert(Mid:mapped mid) by exact(mapped_preserved _ _ _ _ Call M).
destruct(IH rest mid last q consumed Next Mid Fm Em Valid At Body) as(u & finish & Path & R & Mem & Eu & Vu & Count & Same).
exists u,finish;split;[exact Path|split;[exact R|split;[rewrite End;exact Mem|split;[exact Eu|split;[exact Vu|split;lia]]]]].
Qed.
Definition message_operands op:=scan_message_operands 8 (function_body(opcode_decl op)).
End Qz963.

Module Qz964.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz136 Qz9c.
Local Opaque guestAst guest_table evaluate.
Definition saved_cells (ev rec:word64)(a:word64):Prop:=
a=(rec+n2w 48)%w \/a=(rec+n2w 56)%w \/a=(ev+n2w 208)%w \/a=(ev+n2w 224)%w.
Lemma saved_outside_handler ev rec a: w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
saved_cells ev rec a ->handler_outside ev rec a.
Proof.
intros Sep Room Cells;split.
- intros j J Eq;assert(B:j<=192 /\ j<>208 /\ j<>224) by(destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct Cells as [->|[->|[->| ->]]];apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- intro Eq;destruct Cells as [->|[->|[->| ->]]];apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz964.

Module Qz965.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz136 Qz9c.
Local Opaque guestAst guest_table evaluate.
Import Qz476 Qz479 Qz964.

Definition record_band (ev rec p:word 64):=p=rec \/(w2n ev+280<=w2n p /\w2n p+104<=dimword 64).
Definition record_chain_band ev rec root (stack:list(word 64)):=record_band ev rec root /\forall p,List.In p stack ->record_band ev rec p.
Lemma band_slot_outside ev rec p off:w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->
record_band ev rec p ->off<104 ->off<>32 ->handler_outside ev rec (p+n2w off)%w.
Proof.
intros Gap Room Band Bound NotDone;destruct Band as [->|(Old & Fit)];split.
all:try (intros i In;assert(I:i<=192) by(destruct In as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia)).
all:intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz965.

Module Qz966.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz33d Qz12c Qzc4 Qz1e Qz136 Qz18e Qz471 Qz476 Qz352 Qz36b Qz36a Qz496 Qz2d9 Qz499 Qz12b.
Open Scope N_scope.

Definition saved_address root stack (a:word 64):=
a=(root+n2w 16)%w \/exists rec off,List.In rec stack /\List.In off [8;16;48;56] /\a=(rec+n2w off)%w.



Import Qz965 Qz2e6.
End Qz966.

Module Qz967.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz99 Qzc4 Qz12c Qz12a Qz1c6 Qzc7 Qz12b Qz11 Qzd9 Qz9d Qz9c Qz1e Qz175.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Lemma empty_union_memory {F}(s t:state 64 F) src rv:
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply return_zero_state in Run;subst last;reflexivity.
Qed.
End Qz967.

Module Qz968.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz30f Qz12b Qz33d Qz2da Qza1 Qza0 Qz257 Qz37d Qz759 Qz785 Qz489 Qz483 Qz4a1 Qz49f Qz49e.
Open Scope N_scope.
Definition repayment_call f:=bool_decide(f=strlit "htab_union_into" \/ f=strlit "log_append").
Definition repayment_leaf(p:prog 64):=match p with
|Store a e=>slot_write [96] a e|_=>read_only(fun _=>false)p end.
Example repayment_syntax:invariant_check repayment_leaf repayment_call after_repayment=true /\
keeps_key(strlit "ev")leaves_active after_repayment=true /\
evm_safe_callee 18(strlit "htab_union_into")=true /\evm_safe_callee 18(strlit "log_append")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz968.

Module Qz969.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition account_initializers:=match function_body guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example account_initializers_shape:function_body guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]account_initializers /\
stores_at_offsets(strlit "a")48 account_initializers=true.
Proof. split;reflexivity. Qed.
Theorem new_account_preserves_older {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_acct_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Fit Run;rewrite(proj1 account_initializers_shape) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite(proj1 Map),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 56) tmp (proj1 Map) eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Mb:mapped b) by exact(mapped_preserved _ _ _ _ Allocate Map).
intros a Low;change(memory last a=memory s a).
rewrite(stores_at_offsets_preserve_below _ _ _ (proj2 account_initializers_shape) b last hp _ Mb ltac:(apply bind_same)
ltac:(change(w2n hp<=2952790016) in Fit;change(w2n hp+48<18446744073709551616);lia) Next a Low).
exact(f_equal(fun m=>m a)Mem).
Qed.
Theorem empty_account_preserves_older {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Fit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & last & Args & Look & Construct & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "acct_new")=Some([(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)],(function_body guestFn_acct_new,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn Look) as ->.
pose proof(new_account_preserves_older (set_locals ls(dec_clock s)) z hp val Map Hp Fit Construct) as Keep.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;destruct(eval _ _) in Tail;[|discriminate Tail];destruct(_<=?_) in Tail;[injection Tail as _ <-|discriminate Tail];exact Keep.
Qed.
End Qz969.

Module Qz96a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz382 Qz432.
Import Qz1d4 Qz558 Qz551 Qz1b0 Qz191 Qz556 Qz192 Qz9c Qzb4 Qz8e Qz1d0.
Definition get_comparison:=match find_binding(strlit "eq")(function_body guestFn_htab_get) with Some p=>p|_=>panLang.Skip end.
Lemma hit_pair_return {F}(s t:state 64 F) e ret:
evaluate(panLang.Return(panLang.RStruct[Const(n2w 1);e]),s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];destruct(eval s e) as[v|];[|discriminate];cbn;intros E;destruct(_<=?_) in E;[injection E as <- _;eauto|discriminate E].
Qed.
Theorem resident_get_comparison {F}(s t:state 64 F) stored key ret:
mapped s ->has_word s(strlit "key")key ->has_word s(strlit "klen")(n2w 20) ->
eval s existing_key_address=Some(ValWord stored) ->~different_keys s stored key 20 ->
evaluate(get_comparison,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
intros Map Key Len Addr Same Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Compare & Tail & ->).
change(extra.OPT_MMAP(eval s)[existing_key_address;loc "key";loc "klen"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "key")=Some(ValWord key)) in Key;change(eval s(loc "klen")=Some(ValWord(n2w 20))) in Len.
rewrite Addr,Key,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Compare with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(NZ:result<>ValWord(n2w 0)).
{ intro E;subst result;apply Same;exact(rejected_access_key en z stored key 20 Map eq_refl eq_refl eq_refl (or_introl eq_refl) Compare). }
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail.
cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail;destruct(decide(strlit "eq"=strlit "eq")) in Tail;[|contradiction].
destruct result as[[val]| |];cbn [ValWord asm.word_cmp] in Tail;try discriminate Tail.
destruct(bool_decide(val=n2w 0)) eqn:Z in Tail;[exfalso;apply NZ;apply bool_decide_spec in Z;subst val;reflexivity|].

rewrite(evaluate_eqn panLang.Skip) in Tail;cbn [evaluate_body] in Tail.
exact(hit_pair_return _ _ _ _ Tail).
Qed.
End Qz96a.

Module Qz96b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz382 Qz432.
Import Qz558 Qz551 Qz1b0 Qz191 Qz556 Qz192 Qz9c Qzb4 Qz8e Qz1d0.
Import Qza0 Qz96a Qz5a1 Qz57f Qz198 Qz1bd Qz1ad Qz199 Qz99 Qz1c1 Qz554.
Definition sender_leaf_key (keys stride leaf:word 64):=(keys+(leaf*stride+n2w 0))%w.
Definition resident_sender_index {F}(s:state 64 F) tab key (accept:word 64->word 64->Prop):=exists keys stride nodes root live tag,
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 root /\
ordered_nodes s nodes(n2w 160)live tag /\live root /\
forall leaf,live leaf ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=n2w 160)root leaf ->
leaf<>n2w 0 /\~different_keys s (sender_leaf_key keys stride leaf)key 20 /\accept nodes leaf.
Definition resident_sender_table {F}(s:state 64 F) tab key:=resident_sender_index s tab key(fun _ _=>True).
Theorem resident_sender_lookup {F}(s t:state 64 F) tab key ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->resident_sender_table s tab key ->
evaluate(function_body guestFn_htab_get,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
intros Map T Key (keys & stride & nodes & root & live & tag & Len & Str & Keys & Ns & Root & Ordered & Top & Member) Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & A & L & Find & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T,Key in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Find with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(lookup_routed_result en z tab(n2w 20) nodes root live tag key result eq_refl eq_refl Len Ns Root Ordered Top Find) as(leaf & -> & Live & Walk).
destruct(Member leaf Live Walk) as(NZ & Same & _).
pose proof(leaf_preserves_frame en z _ (proj1 Map) Find) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Leaf:has_word b(strlit "leaf")leaf) by apply bind_same.
assert(G:eval b zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite Leaf;cbn [ValWord asm.word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail;
lazymatch type of Tail with context[evaluate(If ?cond ?yes ?no,b)]=>rewrite(if_zero cond yes no b G) in Tail end;
rewrite(evaluate_eqn panLang.Skip) in Tail;cbn [evaluate_body] in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(len & v & Read & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(str & v1 & ReadS & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as(ks & v2 & ReadK & End & ->).
assert(Tb:has_word b(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Lb:leaf_table_slot b tab 0(n2w 20)) by(change(leaf_table_slot(state_frame z)tab 0(n2w 20));rewrite Frame;exact Len).
change(eval b(table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ Tb (proj1 Lb)(proj2 Lb)) in Read;injection Read as <-.
lazymatch type of ReadS with eval ?st _=_=>set(b1:=st) in * end.
assert(T1:has_word b1(strlit "t")tab) by(apply bind_other;[discriminate|exact Tb]).
assert(Sb:leaf_table_slot b1 tab 8 stride) by(change(leaf_table_slot(state_frame z)tab 8 stride);rewrite Frame;exact Str).
change(eval b1(table_arg 8)=Some str) in ReadS;rewrite(header_read_at _ _ _ _ T1 (proj1 Sb)(proj2 Sb)) in ReadS;injection ReadS as <-.
lazymatch type of ReadK with eval ?st _=_=>set(b2:=st) in * end.
assert(T2:has_word b2(strlit "t")tab) by(apply bind_other;[discriminate|exact T1]).
assert(Kb:leaf_table_slot b2 tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Keys).
change(eval b2(table_arg 32)=Some ks) in ReadK;rewrite(header_read_at _ _ _ _ T2 (proj1 Kb)(proj2 Kb)) in ReadK;injection ReadK as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(ready:=st) in * end.
apply(resident_get_comparison ready v2 (sender_leaf_key keys stride leaf) key ret).
- exact(mapped_preserved _ en _ _ Find Map).
- unfold ready,b2,b1,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold ready,b2,b1,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold existing_key_address,ready,b2,b1,b;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros Diff;apply Same;apply(different_keys_frame s ready _ _ _ Frame Diff).
- exact End.
Qed.
End Qz96b.

Module Qz96c.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f.
Import Qz54d Qz1c1 Qz198.

Import Qz550.
Import Qz1c2 Qz1b2 Qz1b0 Qz1b3 Qz81 Qz192 Qz75 Qza0 Qz8e.
Import Qz594 Qz593 Qz1c3.
Import Qz537 Qz599.
Import Qz59b Qz558 Qz556 Qz551.
Theorem resident_set_updates_leaf {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
~different_keys s a b size ->evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
exists fuel w fin, evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M B A Len Width Equal E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;exfalso;apply Equal;exact(rejected_access_key entry z a b size M eq_refl eq_refl eq_refl Width Call).
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
exists(clock cont),w,fin;auto.
Qed.
End Qz96c.

Module Qz96d.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz556 Qz96b Qz96c Qz594.
Import Qz22.
Lemma resident_update_globals {F}(s t:state 64 F) ret:evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & Put & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
exact(proj2(store_keeps_bindings _ _ _ _ Put)).
Qed.
Import Qz820 Qz593.
Theorem resident_sender_set_exact {F}(s t:state 64 F) tab key value ret accept:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key accept ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\exists nodes leaf,accept nodes leaf /\memory t(node_field_word nodes leaf(n2w 8))=value /\forall a,a<>node_field_word nodes leaf(n2w 8) ->memory t a=memory s a.
Proof.
intros M T K V (keys & stride & nodes & root & live & tag & Len & Str & Ks & Ns & Root & Tree & Top & Member) Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w 20)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(Member leaf Valid Path) as(NZ & Same & Protected).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(sender_leaf_key keys stride leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(K0:has_word st0(strlit "key")key) by(unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Len0:has_word st0(strlit "klen")(n2w 20)) by(unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(resident_set_updates_leaf st0 last (sender_leaf_key keys stride leaf) key 20 ret (mapped_preserved _ entry _ _ Call M) K0 Adr Len0 (or_introl eq_refl)
ltac:(intro Diff;apply Same;exact(different_keys_frame s st0 _ _ _ F0 Diff)) End) as(fuel & w & fin & Update & Fr).
lazymatch type of Update with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(unfold pre,st0,lookup_end,before,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Np:leaf_table_slot pre tab 40 nodes) by(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns).
assert(Lp:has_word pre(strlit "leaf")leaf) by(change(has_word(set_var(strlit "eq")(ValWord w)st0)(strlit "leaf")leaf);apply bind_other;[discriminate|exact L]).
assert(Vp:eval pre(Var Local(strlit "value"))=Some(Val value)) by(unfold pre,st0,lookup_end,before;cbn [eval set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(return_after_store _ _ _ _ _ _ Update)as(written & Put & Exit).
assert(Addr:eval pre existing_value_address=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ unfold existing_value_address;cbn[eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ Tp(proj1 Np)(proj2 Np)),Lp;reflexivity. }
destruct(stored_scalar _ _ _ _ _ _ Addr Vp Put)as(_ & Lane & Unchanged).
pose proof(resident_update_globals pre fin ret Update)as GG.
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;[injection Exit as _ <-|discriminate Exit].
split;[change(globals(state_frame last)=globals(state_frame s));rewrite Fr;exact(eq_trans GG(f_equal (@globals 64 F) F0))|].
exists nodes,leaf;split;[exact Protected|split;[change(memory(state_frame last)(node_field_word nodes leaf(n2w 8))=value);rewrite Fr;exact Lane|intros x Sep]];change(memory(state_frame last)x=memory(state_frame s)x);rewrite Fr.
exact(eq_trans(Unchanged x Sep)(f_equal(fun st=>memory st x) F0)).
Qed.

Theorem resident_sender_set_idempotent {F}(s t:state 64 F) tab key value ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key (fun nodes leaf=>memory s(node_field_word nodes leaf(n2w 8))=value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ forall a,memory t a=memory s a.
Proof.
intros M T K V Index Run.
destruct(resident_sender_set_exact s t tab key value ret _ M T K V Index Run)
as(G & nodes & leaf & Old & New & Other).
split;[exact G|intro a;destruct(classical_dec(a=node_field_word nodes leaf(n2w 8)))as[->|Apart];[exact(eq_trans New(eq_sym Old))|exact(Other a Apart)]].
Qed.
End Qz96d.

Module Qz96e.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz556 Qz96b Qz96c Qz594.
Import Qz22.
Import Qz96d.


Theorem resident_sender_set {F}(s t:state 64 F) tab key value ret accept:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key accept ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\exists nodes leaf,accept nodes leaf /\forall a,a<>node_field_word nodes leaf(n2w 8) ->memory t a=memory s a.
Proof.
intros M T K V Index Run.
destruct(resident_sender_set_exact s t tab key value ret accept M T K V Index Run)
as(G & nodes & leaf & Member & _ & Keep).
split;[exact G|exists nodes,leaf;exact(conj Member Keep)].
Qed.
End Qz96e.

Module Qz96f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb Qza0 Qz1e Qz7fc Qz7fe Qz3c6 Qz967 Qz96b Qz96e Qz195 Qz209 Qzb0 Qz30f.
Open Scope N_scope.
Local Abbreviation union :=(function_body guestFn_htab_union_into).
Local Abbreviation setter :=(function_body guestFn_htab_set).

Definition framed_union_setters {F}(s:state 64 F) dst (P:footprint):=forall u key val,
reached union s setter u ->has_word u(strlit "t")dst ->has_word u(strlit "key")key ->has_word u(strlit "value")val ->
resident_sender_index u dst key (fun nodes leaf=>forall a,P a ->a<>node_field_word nodes leaf(n2w 8)) \/
forall z rv,evaluate(setter,u)=(Some(panSem.Return rv),z) ->
exists W,disjoint_cells P W /\writes_within W (memory u)(memory z).

Theorem union_setters_frame {F}(s t:state 64 F) dst rv (P:footprint):
mapped s ->has_word s(strlit "dst")dst ->framed_union_setters s dst P ->
evaluate(union,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M D Setters Run a A.
set(J:=fun st:state 64 F=>holds(word_points_to a (memory s a))(memory st)).
refine(union_iteration_return s J (proj1 M) _ t rv Run eq_refl).
intros u z value Hit Body Before.
destruct(union_setter_arguments s u dst (proj1 M) D Hit)as(caller & key & val & _ & T & K & V & _).
assert(Mu:mapped u)by(split;[exact(path_code _ _ (proj1 M) _ _ Hit)|rewrite(reached_domain _ _ _ _ Hit);exact(proj2 M)]).
destruct(Setters u key val Hit T K V)as[Resident|Other].
- destruct(resident_sender_set u z dst key (panSem.Word val) value _ Mu T K V Resident Body)as(_ & nodes & leaf & Sep & Frame).
change(memory z a=memory s a);rewrite Frame by exact(Sep a A);exact Before.
- destruct(Other z value Body)as(W & Sep & Write).
apply(heap_frame (word_points_to a (memory s a)) W (memory u)(memory z) Write);[|exact Before].
intros x Eq;change(x=a)in Eq;subst;apply Sep,A.
Qed.
End Qz96f.

Module Qz970.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem spare_list_slot {F}(s t:state 64 F) l data n cap esz rv:
has_word s(strlit "l")l ->has_word s(strlit "esz")esz ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word n ->gas_cell s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(data+n*esz)%w /\gas_cell t l 8=panSem.Word(n+n2w 1)%w /\
forall a,a<>(l+n2w 8)%w ->memory t a=memory s a.
Proof.
intros List Size Data N Cap Room Run.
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
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Ne,Ce in SeqRun;cbn [ValWord word_cmp]in SeqRun;rewrite Low in SeqRun;cbn iota in SeqRun.
rewrite(evaluate_eqn panLang.Skip)in SeqRun;cbn[evaluate_body]in SeqRun.
destruct(return_after_store _ _ _ _ _ _ SeqRun)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval entry _ l (n2w 8) Le) (increment_eval entry _ n (n2w 1) Ne) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word data).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply offset_equal in Eq;try reflexivity;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;repeat split;assumption.
Qed.
Import Qzb0 Qz8a Qzc7.
Theorem append_with_spare_slot {F}(s t:state 64 F) ev log l data n cap rv:
code s=guest_table ->has_word s(strlit "e")ev ->has_word s(strlit "log")log ->
gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 8=panSem.Word n ->gas_cell s l 16=panSem.Word cap ->w2n n<w2n cap ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
forall a,a<>(l+n2w 8)%w ->a<>(data+n*n2w 8)%w ->memory t a=memory s a.
Proof.
intros C E Lg List Data Count Capacity Space Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(spare_list_slot en z l data n cap (n2w 8) slot eq_refl eq_refl Data Count Capacity Space Call)as(-> & New & Keep) end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
lazymatch type of Put with evaluate(_,?entry)=_=>assert(S:has_word entry(strlit "slot")(data+n*n2w 8)%w)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:has_word entry(strlit "log")log)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg) end.
destruct(stored_word _ u (Var Local(strlit "slot")) (Var Local(strlit "log")) _ _ S L Put)as(_ & _ & Frame).
intros a H J;change(memory u a=memory s a);rewrite Frame by exact J;exact(Keep a H).
Qed.
Definition log_push_entry {F}(s:state 64 F)(l:word 64):=
set_locals((FEMPTY |+ (strlit "l",ValWord l)) |+ (strlit "esz",ValWord(n2w 8)))(dec_clock s).
Definition returning_log_slot {F}(s:state 64 F) l (P:word 64->Prop):=forall z rv,
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
exists ptr,rv=ValWord ptr /\forall a,P a ->a<>ptr /\memory z a=memory s a.
Lemma log_append_after_slot {F}(s t:state 64 F) ev log l rv P:
code s=guest_table ->has_word s(strlit "e")ev ->has_word s(strlit "log")log ->
gas_cell s ev 88=panSem.Word l ->returning_log_slot s l P ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros C E Lg List Push Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Push z slot Call)as(ptr & -> & Keep)end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
lazymatch type of Put with evaluate(_,?entry)=_=>assert(S:has_word entry(strlit "slot")ptr)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:has_word entry(strlit "log")log)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg) end.
destruct(stored_word _ u (Var Local(strlit "slot")) (Var Local(strlit "log")) _ _ S L Put)as(_ & _ & Frame).
intros a A;destruct(Keep a A)as(J & H);change(memory u a=memory s a);rewrite Frame by exact J;exact H.
Qed.
End Qz970.

Module Qz971.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz30f Qz1d6 Qz1e Qz2ef Qzb Qz12c Qz96f Qz967 Qz970 Qz968 Qz12b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union:=(function_body guestFn_htab_union_into).
Local Abbreviation append_log:=(function_body guestFn_log_append).




Lemma two_word_entry {F}(s:state 64 F) f x y body args b ls rt:x<>y ->
FLOOKUP guest_table f=Some([(x,One);(y,One)],(body,One)) ->code s=guest_table ->
Qz1d0.entry_call s f args b ls rt ->b=body /\exists a v,
has_word(set_locals ls(dec_clock s))x a /\has_word(set_locals ls(dec_clock s))y v.
Proof.
intros Diff Fn C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C,Fn in Look.
destruct(_ && _)%bool eqn:Good;[|discriminate Look];injection Look as <- <- <-.
apply andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
repeat match goal with H:snd (_,One)=shape_of ?v |- _=>destruct(shaped_one v(eq_sym H))as(? & ->);clear H end.
split;[reflexivity|exists x1,x0];unfold has_word;cbn[locals set_locals];change(FLOOKUP((FEMPTY |+ (x,ValWord x1)) |+ (y,ValWord x0))x=Some(ValWord x1) /\ FLOOKUP((FEMPTY |+ (x,ValWord x1)) |+ (y,ValWord x0))y=Some(ValWord x0)).
rewrite !FLOOKUP_UPDATE;split;repeat destruct(decide _);congruence.
Qed.
End Qz971.

Module Qz972.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qza1 Qzb Qz1e Qz12c Qz12b Qz190 Qz36b Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Definition clear_return_data:prog 64:=match function_body guestFn_set_retdata with
|Seq(If _ a _) _=>a|_=>panLang.Skip end.
Definition clear_cell i (e:exp 64):=panLang.Store(gas_addr(strlit "ev")i)e.
Example clear_return_shape:clear_return_data=
Seq(clear_cell 144 (Var Global(strlit "evm_empty")))
(Seq(clear_cell 152 (panLang.Const(n2w 0)))
(Seq(clear_cell 216 (panLang.Const(n2w 0))) (panLang.Return(panLang.Const(n2w 0))))).
Proof. reflexivity. Qed.
Theorem clear_return_footprint {F}(s t:state 64 F) ev empty ret:
has_word s(strlit "n")(n2w 0) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros N Ev Empty Run.
lazymatch type of Run with evaluate(?prog,s)=_=>let code:=eval cbn [function_body guestFn_set_retdata body] in prog in change(evaluate(code,s)=(Some(panSem.Return ret),t)) in Run end.
destruct(guarded_returns s t _ clear_return_data _ ret eq_refl Run) as(w & Test & Path).
rewrite(zero_guard_local _ _ _ _ N Test) in Path.
change(evaluate(clear_return_data,s)=(Some(panSem.Return ret),t)) in Path.
rewrite clear_return_shape in Path;unfold clear_cell in Path.
destruct(return_after_store _ _ _ _ _ _ Path) as(u & U & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(v & V & Last).
destruct(return_after_store _ _ _ _ _ _ Last) as(z & Z & End).
assert(T:t=empty_locals z) by(rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-;reflexivity).
subst t.
destruct(store_keeps_bindings _ _ _ _ U) as(_ & Gu).
destruct(store_keeps_bindings _ _ _ _ V) as(_ & Gv).
destruct(store_keeps_bindings _ _ _ _ Z) as(_ & Gz).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Gu;exact Ev).
assert(Ev':FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev)) by(rewrite Gv;exact Eu).
destruct(stored_word s u _ (Var Global(strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 144 Ev) Empty U) as(_ & _ & A).
destruct(stored_word u v _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 152 Eu) eq_refl V) as(_ & _ & B).
destruct(stored_word v z _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 216 Ev') eq_refl Z) as(_ & _ & C).
split;[change(globals z=globals s);congruence|intros a Outside;change(memory z a=memory s a);rewrite C,B,A by(apply Outside;cbn;auto);reflexivity].
Qed.
Import extra.
Import alist.
Import Qz1c4 Qz1e2.
Definition clear_at_call:=discard "set_retdata"[Var Local(strlit "empty");panLang.Const(n2w 0)].
Theorem clear_at_call_frame {F}(s t:state 64 F) ev empty:
code s=guest_table ->has_word s(strlit "empty")empty ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(clear_at_call,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros Code Local Ev Empty E.
destruct(source_work_total statement_steps clear_at_call s) as(k & W).
destruct(discard_returned_grade s t _ _ k E W) as(vs & p & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Local in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct (_ && _)%bool eqn:Valid in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(clear_return_footprint entry z ev empty rv) end;try assumption.
unfold has_word;cbn [set_locals locals];vm_compute;reflexivity.
Qed.
End Qz972.

Module Qz973.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz180.
Import Qz4bf Qz4be Qz4c0 Qz4c1 Qz357.
Import Qz4c5 Qz1e8 Qz48a Qz4bd Qz48b Qz36b Qz164 Qz273 Qz1e0 Qza2 Qz166 Qz190.
Import Qz4c7 Qz4c8.
Import Qz4c9.
Import Qz4cc.
Import Qz12a Qz2d9 Qz4a2 Qz972 Qz22.
Lemma zero_message_set_retdata {F}(s t:state 64 F) ev empty:
code s=guest_table ->eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(message_set_retdata,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros C Len Ev Empty Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & out & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s(child_gas_load 120))as[ptr|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(clear_return_footprint entry z ev empty out)end;try assumption.
unfold has_word;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
End Qz973.

Module Qz974.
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
Import Qzd Qzf Qz1e3 Qz1d0 Qz49d Qz95.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz49e Qz49f Qz4a1 Qz2d9 Qz2d7 Qz18f Qz49c Qz12c.
Import Qz4a2 Qz4a3.
Import asm.
Import Qz4a4 Qz499 Qzb Qz8e Qz129 Qz472.
Lemma raise_before_suffix {F} p q(s t:state 64 F)exn:
code s=guest_table ->@avoids_evm_error F q ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:B;[exact E|exfalso;exact(Safe _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E)].
Qed.
End Qz974.

Module Qz975.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
Import Qz472 Qz477 Qz314 Qz313 Qz256 Qz255 Qz1de Qz1d0 Qzc7.
Import Qz33d Qz2d7.
Lemma decl_raised_site {F} root(start s t:state 64 F) key sh e q exn:
reached root start (Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists val last,eval s e=Some val /\reached root start q (set_var key val s) /\
evaluate(q,set_var key val s)=(Some(Exception(strlit "EvmErr")exn),last).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|] eqn:V;[|discriminate E].
destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(q,_)) as[r u] eqn:R;injection E as -> _;exists v,u;split;[reflexivity|split;[eapply reached_child;[exact At|apply dec_run;assumption]|exact R]].
Qed.
Lemma raised_after_assign {F} vk k e q (s t:state 64 F) exn:
evaluate(Seq(Assign vk k e)q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists u,evaluate(Assign vk k e,s)=(None,u) /\evaluate(q,u)=(Some(Exception(strlit "EvmErr")exn),t) /\
(vk=Global ->locals u=locals s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign vk k e,s)) as[[r|]u] eqn:R.
- rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;congruence.
- exists u;split;[reflexivity|split;[exact E|intro G;subst vk]].
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;injection R as <-;reflexivity.
Qed.
Theorem exceptional_message_dispatch {F}(s t:state 64 F) rec kind exn:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell s rec 16=panSem.Word kind ->kind<>n2w 2 ->
evaluate(finish_body,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists d z,reached finish_body s finish_dispatch d /\has_word d(strlit "kind")kind /\evaluate(finish_dispatch,d)=(Some(Exception(strlit "EvmErr")exn),z).
Proof.
intros Cur Kind NC E;pose proof(reached_root finish_body s) as At.
Ltac open_field At E value read :=
let z:=fresh "last" in let Site:=fresh "site" in let T:=fresh "tail" in
destruct(decl_raised_site _ _ _ _ _ _ _ _ _ At E) as(value & z & read & Site & T);clear E At;rename T into E;rename Site into At.
open_field At E r R;change(FLOOKUP(globals s)(strlit "cur_cont")=Some r) in R;rewrite Cur in R;injection R as <-.
open_field At E child C;open_field At E parent P;open_field At E k K.
lazymatch type of K with eval ?st _=Some _=>assert(Re:has_word st(strlit "rec")rec) by(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(record_value st rec 16 kind k Re Kind K) as -> end.
do 7(let x:=fresh "field" in let B:=fresh "read" in open_field At E x B).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
assert(Ke:has_word entry(strlit "kind")kind) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Skip:evaluate(creation_finish_prefix,entry)=(None,entry)).
{ assert(G:eval entry(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite Ke;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity. }
rewrite evaluate_eqn;cbn [evaluate_body creation_finish_prefix drop_declarations function_body guestFn_finish_child body];rewrite G;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of E with evaluate(Seq ?first ?q,entry)=_=>change first with creation_finish_prefix in E;pose proof(reached_child _ _ _ _ _ _ At (seq_right_run creation_finish_prefix q _ _ Skip)) as A1 end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Skip in E.
destruct(raised_after_assign _ _ _ _ _ _ _ E) as(u & Ev & Tail & Lu).
pose proof(reached_child _ _ _ _ _ _ A1 (seq_right_run _ _ _ _ Ev)) as A2.
destruct(raised_after_assign _ _ _ _ _ _ _ Tail) as(d & Prev & Dispatch & Ld).
lazymatch type of Dispatch with evaluate(_,d)=(_,?z)=>exists d,z end;split;[exact(reached_child _ _ _ _ _ _ A2 (seq_right_run _ _ _ _ Prev))|split;[unfold has_word;rewrite(Ld eq_refl),(Lu eq_refl);exact Ke|exact Dispatch]].
Qed.
End Qz975.

Module Qz976.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4d4 Qz11 Qz4a4.
Import Qz1db Qz209 Qz960 Qz974 Qz975.
Definition message_flag_argument n:exp 64:=panLang.RStruct[panLang.Const(n2w n);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
End Qz976.

Module Qz977.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzb Qz136 Qz8e Qz788 Qz2cf Qz2cb Qz2cd Qz1e Qzed Qz382 Qzb0 Qz8a Qz12c Qzf Qz509.
Open Scope N_scope.
Fixpoint pointer_suffix n(p:prog 64):prog 64:=match n with O=>p|S k=>match p with
|Seq _ b|DecCall _ _ _ _ b=>pointer_suffix k b|_=>Skip end end.
Fixpoint pointer_bindings n(p:prog 64):bool:=match n with O=>true|S k=>match p with
|Seq a b=>frame_statement a && framed(strlit "e")a &&framed(strlit "msg")a &&pointer_bindings k b
|DecCall name _ _ _ b=>negb(bool_decide(strlit "e"=name)) &&negb(bool_decide(strlit "msg"=name)) &&pointer_bindings k b
|_=>false end end.
Definition pointer_result {F} p:=forall(s t:state 64 F) child msg ret,mapped s ->
scratch_order(w2n child)(globals s) ->has_word s(strlit "e")child ->has_word s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t child 112=panSem.Word msg.
Local Opaque evaluate guest_table constructor_routines.
Lemma pointer_prefix {F} n p:pointer_bindings n p=true ->arena_check constructor_routines p=true ->
@pointer_result F (pointer_suffix n p) ->@pointer_result F p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit & E) & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:First;[injection Run as -> ->;exfalso;exact(frame_statement_exit p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret (mapped_preserved _ _ _ _ First M));try assumption.
+ exact(credit_check_sound _ (order_unrelated _) _ (constructor_routines_order _) _ L _ _ _ M Ord First Logic.I).
+ unfold has_word;rewrite(framed_sound _ _ E _ _ _ First Logic.I);exact Base.
+ unfold has_word;rewrite(framed_sound _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as((E & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & Look & Call & Rest & ->).
rewrite(proj1 M) in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret (mapped_preserved _ _ _ _ Call M));try assumption end.
+ exact(constructor_routines_order _ _ L _ _ _ _ Look (dec_clock st) z val M Ord Call).
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ E);exact Base.
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ Msg);exact Arg.
Qed.
Theorem constructor_returns_message {F}:@pointer_result F frame_constructor_tail.
Proof.
apply(pointer_prefix 15 frame_constructor_tail eq_refl constructor_order_checked).
change(@pointer_result F after_bitmap);intros s t child msg ret M (fp & sp & Fp & Sp & Ord) E Msg Room Run.
exact(frame_tail_message_pointer s t fp child msg ret M (ex_intro _ sp (conj Fp(conj Sp Ord))) E Msg Room Run).
Qed.
End Qz977.

Module Qz978.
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
Import Qzf Qzd Qzb Qz2cc Qz2c6 Qzb4 Qz9d Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition log_stores:=match log_header with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma log_header_trace {F}(s:state 64 F) l data cap:
has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "cap")cap ->
store_trace s l (ValWord l) [(0,data);(8,n2w 0);(16,cap)] log_stores.
Proof.
unfold has_word;intros Hl Hp Hcap;cbv [log_stores log_header function_body guestFn_lst_new_scratch body store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Theorem new_frame_log_list {F}(s t:state 64 F) fp sp rv:
code s=guest_table ->has_word s(strlit "esz")(n2w 8) ->has_word s(strlit "cap")(n2w 4) ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->evaluate(function_body guestFn_lst_new_scratch,s)=(Some(panSem.Return rv),t) ->
exists l data,rv=ValWord l /\w2n fp<=w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n sp /\
FLOOKUP(globals t)frame_key=Some(ValWord fp) /\FLOOKUP(globals t)scratch_key=Some(ValWord data) /\
gas_cell t l 0=panSem.Word data /\gas_cell t l 8=panSem.Word(n2w 0) /\gas_cell t l 16=panSem.Word(n2w 4).
Proof.
intros Code Size Cap Fp Sp Ord Run.
destruct(scratch_scope (strlit "l")(Const(n2w 24)) log_header s t fp sp rv Code Fp Sp Ord eq_refl Run)
as(u & fin & l & bytes & [= <-] & L & M & Cu & Gu & Low & End & Mt & Gt & Tail).
assert(Fu:FLOOKUP(globals u)frame_key=Some(ValWord fp))by(rewrite Gu,FLOOKUP_UPDATE;exact Fp).
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord l))by(rewrite Gu,FLOOKUP_UPDATE;reflexivity).
set(mul:=Panop Mul [Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64).
destruct(scratch_scope (strlit "p") mul log_stores u fin fp l rv Cu Fu Su Low eq_refl Tail)
as(v & z & data & sz & S & Lv & Mv & Cv & Gv & Floor & Fit & Mz & Gfin & Stores).
assert(Bytes:eval u mul=Some(ValWord(n2w 32))).
{ unfold mul;cbn[eval extra.OPT_MMAP];rewrite L,!FLOOKUP_UPDATE,Size,Cap;reflexivity. }
rewrite Bytes in S;injection S as <-.
assert(B:has_word v(strlit "l")l /\has_word v(strlit "p")data /\has_word v(strlit "cap")(n2w 4)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct B as(Vl & Vd & Vc).
destruct(store_trace_sound v v z _ _ _ _ rv eq_refl (log_header_trace v l data _ Vl Vd Vc) Stores)as(-> & Gz & Mem).
exists l,data;split;[reflexivity|split;[exact Floor|split;[exact Fit|split;[exact End|]]]].
rewrite Gt,Gfin,Gz,Gv,!FLOOKUP_UPDATE;split;[exact Fu|split;[reflexivity|]].
unfold gas_cell;rewrite Mt,Mz;repeat split; (rewrite Mem,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor]).
Qed.
End Qz978.

Module Qz979.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzd Qzf Qzb Qzb0 Qz99 Qz2c6 Qz2cb Qz2cc Qz1e Qzc0 Qza1 Qza2 Qz76 Qz101 Qzc4 Qz136 Qz9d Qz1d9 Qz25c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2cd.
Definition saved_suffix {F} (limit:N) (p:prog 64):=forall (s t:state 64 F) fp floor e a ret,
mapped s -> scratch_below s fp floor -> has_word s (strlit "e") e -> w2n e+280<=dimword 64 ->
w2n floor<=w2n a<w2n e+limit -> evaluate(p,s)=(Some(panSem.Return ret),t) -> scratch_below t fp floor /\ memory t a=memory s a.
Lemma saved_suffix_store {F limit} off rhs p : limit<=w2n off<280 -> @saved_suffix F limit p ->
@saved_suffix F limit (Seq (Store (Qzb.increment (strlit "e") off) rhs) p).
Proof.
intros Off Safe s t fp floor e a ret M A E Room Band Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & G).
assert (Au:scratch_below u fp floor) by (unfold scratch_below;rewrite G;exact A).
assert (Eu:has_word u (strlit "e") e) by (unfold has_word;rewrite L;exact E).
destruct (Safe u t fp floor e a ret (mapped_preserved _ _ _ _ Put M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|rewrite Eq].
apply (store_above s u (Qzb.increment (strlit "e") off) rhs (e+off)%w (w2n e+limit) M (increment_eval _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma saved_suffix_return {F limit} : @saved_suffix F limit (panLang.Return (Var Local (strlit "e"))).
Proof. intros s t fp floor e a ret M A E Room Band Run;apply return_local_state in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma saved_suffix_bind {F limit} k f args tail : k<>strlit "e" -> @child_callee_safe F f args -> @saved_suffix F limit tail ->
@saved_suffix F limit (DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp floor e a ret M A E Room Band Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct (Call s u vs pc ls sh fp floor a v M A (proj1 Band) V L B) as (Au & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (entry:=st) in Tail end.
assert (Eu:has_word entry (strlit "e") e) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact E).
destruct (Safe entry last fp floor e a ret (mapped_preserved _ _ _ _ B M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|exact (eq_trans Eq Mem)].
Qed.
Lemma saved_suffix_count {F limit} k args tail : k<>strlit "e" -> @saved_suffix F limit tail ->
@saved_suffix F limit (Seq (Call (Some(Some(Local,k),None)) (strlit "htab_count") args) tail).
Proof.
intros Diff Safe s t fp floor e a ret M A E Room Band Run.
set (p:=Call (Some(Some(Local,k),None)) (strlit "htab_count") args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(p,s)) as [[ex|] u] eqn:Call.
{ injection Run as -> ->;exfalso;exact (frame_statement_exit p eq_refl _ _ _ Call). }
assert (Eq:memory_globals u=memory_globals s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [vs|] in Call;try discriminate Call;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L in Call;try discriminate Call.
destruct (clock s=?0) in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct (evaluate(b,_)) as [[res|] z] eqn:Body in Call;[destruct res|];try discriminate Call.
destruct (negb _) in Call;try discriminate Call;destruct (is_valid_value _ _ _ _) in Call;try discriminate Call;injection Call as <-.
rewrite (proj1 M) in L;exact (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) Body). }
pose proof (f_equal snd Eq) as G;change (globals u=globals s) in G.
assert (Au:scratch_below u fp floor) by (unfold scratch_below;rewrite G;exact A).
pose proof (assigned_call_keeps (strlit "e") k (strlit "htab_count") args ltac:(congruence) s e E) as Keep;unfold Qz75.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct (Safe u t fp floor e a ret (mapped_preserved _ _ _ _ Call M) Au Keep Room Band Run) as (At & Last).
split;[exact At|exact (eq_trans Last (f_equal (fun d=>fst d a) Eq))].
Qed.

Definition after_logged_frame:=match after_bitmap with DecCall _ _ _ _ (Seq _ p)=>p|_=>panLang.Skip end.
Theorem log_header_survives_suffix {F}:@saved_suffix F 96 after_logged_frame.
Proof.
do 2(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "del") _ _ _ ltac:(discriminate) (@child_table_safe F)).
do 3(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_call_safe F _)).
apply saved_suffix_store;[split;vm_compute;congruence|].
apply saved_suffix_count;[discriminate|].
do 4(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply saved_suffix_return.
Qed.
End Qz979.

Module Qz97a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz12c Qz2cb Qzb0 Qz2cd Qz978 Qz979 Qz9c Qz9d Qz2c6 Qzc4 Qz1e Qzb4 Qz136 Qz96.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition fresh_frame_logs {F}(s:state 64 F)(e:word 64):=exists l data,
(exists fp,scratch_below s fp data) /\w2n data+32<=w2n l /\w2n l+24<=w2n e /\gas_cell s e 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\
gas_cell s l 8=panSem.Word(n2w 0) /\gas_cell s l 16=panSem.Word(n2w 4).
Theorem after_bitmap_logs {F}(s t:state 64 F) fp e rv:
mapped s ->scratch_below s fp e ->has_word s(strlit "e")e ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->fresh_frame_logs t e.
Proof.
intros M (sp & Fp & Sp & Ord & Ceiling) Ev Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & ret & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(new_frame_log_list en z fp sp ret (proj1 M) eq_refl eq_refl Fp Sp Ord Call)
as(l & data & -> & Floor & Buf & Header & Fz & Sz & D & N & Cap)end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Store & Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:has_word entry(strlit "e")e /\has_word entry(strlit "logs")l)by
(unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base & Logs).
destruct(stored_word entry u _ (Var Local(strlit "logs")) _ _ (increment_eval entry _ e (n2w 88) Base) Logs Store)as(_ & Pub & Other).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & Gl).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor (N.le_refl _))))).
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(log_header_survives_suffix u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->gas_cell last l i=gas_cell z l i).
{ intros i I;unfold gas_cell;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- rewrite frame_slot_offset by lia;lia. }
exists l,data;split.
- exists fp;exact(proj1(log_header_survives_suffix u last fp data e (e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite frame_slot_offset by lia;lia) Tail)).
- split;[exact Buf|split;[lia|]].
change(gas_cell last e 88=panSem.Word l /\gas_cell last l 0=panSem.Word data /\
gas_cell last l 8=panSem.Word(n2w 0) /\gas_cell last l 16=panSem.Word(n2w 4)).
split;[unfold gas_cell;rewrite Fr;[exact Pub|rewrite frame_slot_offset by lia;lia]|].
rewrite !Fields by lia;auto.
Qed.
End Qz97a.

Module Qz97b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzb Qz136 Qz8e Qz788 Qz2cf Qz2cb Qz2cd Qz1e Qzed Qz382 Qzb0 Qz8a Qz12c Qzf Qz509.
Open Scope N_scope.
Import Qz977 Qza0 Qz97a.
Section ConstructorPost.
Context {F:Type} (observe:state 64 F->word 64->Prop).
Definition constructor_post p:=forall(s t:state 64 F) child msg ret,mapped s ->
scratch_order(w2n child)(globals s) ->has_word s(strlit "e")child ->has_word s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->observe (state_frame t) child.
Local Opaque evaluate guest_table constructor_routines.
Lemma constructor_prefix_post n p:pointer_bindings n p=true ->arena_check constructor_routines p=true ->
constructor_post (pointer_suffix n p) ->constructor_post p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit & E) & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:First;[injection Run as -> ->;exfalso;exact(frame_statement_exit p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret (mapped_preserved _ _ _ _ First M));try assumption.
+ exact(credit_check_sound _ (order_unrelated _) _ (constructor_routines_order _) _ L _ _ _ M Ord First Logic.I).
+ unfold has_word;rewrite(framed_sound _ _ E _ _ _ First Logic.I);exact Base.
+ unfold has_word;rewrite(framed_sound _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn [pointer_bindings] in B;repeat rewrite andb_true_iff in B;destruct B as((E & Msg) & Next).
cbn [arena_check] in A;apply andb_true_iff in A as(L & R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & Look & Call & Rest & ->).
rewrite(proj1 M) in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret (mapped_preserved _ _ _ _ Call M));try assumption end.
+ exact(constructor_routines_order _ _ L _ _ _ _ Look (dec_clock st) z val M Ord Call).
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ E);exact Base.
+ unfold has_word;cbn [set_var set_locals locals];rewrite(slot_update_unequal _ _ _ _ Msg);exact Arg.
Qed.
End ConstructorPost.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e Qz2d1 Qz2ce Qz1e Qz2c6 Qz2bb Qz25c.
Import Qz4f8 Qz2d2 Qz788 Qz2d0.
Import Qz977 Qzed Qzb0 Qz8a.
Theorem frame_new_observation {F} (observe:state 64 F->word 64->Prop) (s t:state 64 F) msg ret:constructor_post observe after_bitmap ->mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order (w2n child) (globals t) /\ handler_frame_cells child /\observe (state_frame t) child.
Proof.
intros Post Map Msg Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & m & u & last & _ & _ & Mark & Next & ->).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Mark Map).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next) as(vs' & pc' & ls' & rt' & m' & v & last' & _ & _ & Mark' & Next' & ->).
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Mark' Mu).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next') as(args & b & locals' & sh & child & z & last'' & Args & Look & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code v) in Look;rewrite(proj1 Mv),scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(mapped_preserved _ _ _ _ Alloc Mv) as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a) in Alloc end.
destruct(scratch_sized_return (n2w 280) alloc_entry _ _ (proj1 Mv) eq_refl Alloc) as(p & low & _ & Fl & Above & _ & -> & _ & G).
set(child:=scratch_base(n2w 280)p) in *.
assert(Order:scratch_order (w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a) in Rest end.
assert(Base:has_word en (strlit "e") child) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:handler_frame_cells child).
{ apply constructor_cells.
+ exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) en last'' child ret Mz Base Rest).
+ exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(returns_binding_sound _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(constructor_tail_order (w2n child) en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(constructor_prefix_post observe 15 frame_constructor_tail eq_refl constructor_order_checked Post en last'' child msg ret Mz Order Base K (proj1 Cells) Rest).
Qed.
Theorem frame_new_publishes_logs {F}(s t:state 64 F) msg ret:
mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order(w2n child)(globals t) /\handler_frame_cells child /\fresh_frame_logs t child.
Proof.
apply(frame_new_observation fresh_frame_logs).
intros en z child m rv M (fp & sp & Fp & Sp & Ord) Base _ Room Run.
exact(after_bitmap_logs en z fp child rv M (ex_intro _ sp (conj Fp(conj Sp Ord))) Base Room Run).
Qed.
End Qz97b.

Module Qz97c.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e Qz2d1 Qz2ce Qz1e Qz2c6 Qz2bb Qz25c.
Import Qz2d2 Qzd9.
Theorem frame_open_tail_above_cursor {F} (s t:state 64 F) floor child parent kind msg ret :
code s=guest_table -> child_arena s floor -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n floor) /\
(forall a,w2n floor<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (right;lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.
End Qz97c.

Module Qz97d.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e Qz2d1 Qz2ce Qz1e Qz2c6 Qz2bb Qz25c.
Import Qz4f8 Qz2d2 Qz788 Qz2d0.
Import Qz977 Qzed Qzb0 Qz8a.
Import Qz97b Qz97c Qz869 Qz97a Qz2cd.
Theorem frame_open_places_fresh_log_buffer {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\
fresh_frame_logs t child /\
(forall header buffer,gas_cell t child 88=panSem.Word header ->gas_cell t header 0=panSem.Word buffer ->
w2n rec+104<=w2n buffer).
Proof.
intros Map Ev Cont K Msg E.
destruct(frame_open_record_order s t ret (proj1 Map) E) as(_ & saved & CurSaved & EndOrder).
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_publishes_logs entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & l & data & (fp & sp & Fp & Sp & Ord) & Buf & Head & Pub & D & N & Cap).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n data) /\ (forall a,w2n data<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_above_cursor v z data child parent kind msg ret Cv (ex_intro _ fp (ex_intro _ sp (conj Fp(conj Sp Ord)))) (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Gap) & Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved)) in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as <-.
exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
assert(Fields:gas_cell z child 88=panSem.Word l /\ gas_cell z l 0=panSem.Word data /\
gas_cell z l 8=panSem.Word(n2w 0) /\ gas_cell z l 16=panSem.Word(n2w 4)).
{ pose proof(proj1 Cells)as Room;unfold gas_cell in *.
rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto. }
split.
- exists l,data;split.
+ destruct EndOrder as(lo & cursor & L & S & O).
exists lo,cursor;split;[exact L|split;[exact S|lia]].
+ exact(conj Buf(conj Head Fields)).
- change(forall header buffer,gas_cell z child 88=panSem.Word header ->
gas_cell z header 0=panSem.Word buffer ->w2n ptr+104<=w2n buffer).
destruct Fields as(H & B & _);intros header buffer PubHeader PubBuffer.
rewrite H in PubHeader;injection PubHeader as <-.
rewrite B in PubBuffer;injection PubBuffer as <-;exact Gap.
Qed.

Theorem frame_open_publishes_logs {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\
handler_frame_cells child /\fresh_frame_logs t child.
Proof.
intros M Parent Cont Kind Msg Run.
destruct(frame_open_places_fresh_log_buffer s t parent kind msg ret M Parent Cont Kind Msg Run)
as(child & rec & Value & Active & Current & Gap & Cells & Logs & _).
exists child,rec;exact(conj Value(conj Active(conj Current(conj Gap(conj Cells Logs))))).
Qed.
End Qz97d.

Module Qz97e.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz33f Qz781 Qz479.
Import Qz787 Qz951 Qz78a.
Import Qz9c Qz18e Qz12b Qz4f8 Qz97d Qz3c6 Qz97a Qz2d0 Qz377 Qz967.
Definition empty_collection (child:word 64)(field:N)(handle:word 64)(count:N):heap_assertion:=
separating_conjunction (word_points_to (child+n2w field)%w (panSem.Word handle))
(word_points_to (handle+n2w count)%w (panSem.Word(n2w 0))).
End Qz97e.

Module Qz97f.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c.

Import Qz190 Qz352 Qz35c Qz9c.
Import Qz493 Qz495 Qz1d0 Qz1e3.
Import Qz136 Qz96 Qzd9 Qz3c6 Qz97e Qz496.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->outside_refund parent a.
Proof. intros P Low i [<-|[<-|[<-|[<-|[]]]]] Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
disjoint_cells(cells(empty_collection child field handle count))(fun a=>~outside_refund parent a).
Proof.
intros Fd H Kid P a [A|A] Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz97f.
