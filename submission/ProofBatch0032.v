From Candidate Require Import ProofBatch0004 ProofBatch0000 ProofBatch0007 ProofBatch0006 ProofBatch0020 ProofBatch0002 ProofBatch0011 ProofBatch0003 ProofBatch0014 ProofBatch0027 ProofBatch0025 ProofBatch0013 ProofBatch0001 ProofBatch0021 ProofBatch0012 ProofBatch0028 ProofBatch0010 ProofBatch0008 ProofBatch0031 ProofBatch0029 ProofBatch0023 ProofBatch0022 ProofBatch0016 ProofBatch0026 ProofBatch0024 ProofBatch0005.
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

Module Qz400.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz39e Qz394 Qz398 Qz3f3.
Import Qz3fe Qz3a1 Qz39b.
Theorem measured_extension_payload {F} (s t:state 64 F) clen cf:
code s=guest_table ->has_word s(strlit "k")(n2w 2) ->has_word s(strlit "clen")clen ->
eval s(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord cf) ->
evaluate(measure_compact_tail,s)=(None,t) ->
has_word t payload_key(n2w(string_width clen cf)) /\memory_globals t=memory_globals s.
Proof.
intros C K Len First Run.
split;[|exact(measure_tail_readonly s t None C Run)].
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & last & A & L & Call & Store & ->).
cbn [extra.OPT_MMAP] in A;rewrite First in A;change(eval s (Var Local(strlit "clen"))=Some(ValWord clen)) in Len;
rewrite Len in A;injection A as <-.
change(lookup_code(code s)(strlit "rlp_bytes_encoded_len")[ValWord cf;ValWord clen]=Some(pc,(ls,sh))) in L.
rewrite C in L;pose proof(bytes_measure_readonly _ _ _ _ L (set_locals ls(dec_clock s)) z _ C Call) as Data.
pose proof(f_equal fst Data) as Mem;change(memory z=memory s) in Mem.
pose proof(evaluate_invariants _ _ _ _ Call) as (Dom & _ & Endian & _).
destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ measured_lookup_1 L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Binds:has_word entry(strlit "first_byte")cf /\has_word entry(strlit "n")clen).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
pose proof(exact_bytes_measure entry z clen cf val C (proj2 Binds)(proj1 Binds) Call) as ->.
destruct(seq_done _ _ _ _ Store) as (assigned & Assign & Arm).
destruct(assignment_state _ _ _ _ Assign) as (v & Ev & ->).
cbn [eval set_var set_locals locals] in Ev;rewrite FLOOKUP_UPDATE in Ev;injection Ev as <-.
lazymatch type of Arm with evaluate(_,?st)=_=>set(cur:=st) in Arm end.
assert(Keys:has_word cur(strlit "k")(n2w 2) /\has_word cur payload_key(n2w(string_width clen cf))).
{ unfold cur,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (Kind & Payload).
rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Kind in Arm;change(evaluate(panLang.Skip,cur)=(None,last)) in Arm.
rewrite evaluate_eqn in Arm;injection Arm as <-;apply leave_word;[discriminate|exact Payload].
Qed.
End Qz400.

Module Qz401.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz39e Qz394 Qz398 Qz3f3.
Import Qz3fe Qz39b.
Import Qz3a1 Qz39f Qz3ff Qz400.
Definition observed_first (n raw:word64):word64:=if (n2w 0<+n)%w then raw else n2w 0.
Lemma observed_width n raw:string_width n(observed_first n raw)=string_width n raw.
Proof.
unfold observed_first;destruct((n2w 0<+n)%w) eqn:Pos;[reflexivity|].
unfold string_width,bare_octet;destruct(bool_decide(n=n2w 1)) eqn:IsOne;[apply bool_decide_spec in IsOne;subst;discriminate|reflexivity].
Qed.
Theorem compact_pair_observations {F} (s t:state 64 F) dst n:
mapped s ->has_word s(strlit "cbuf")dst ->has_word s(strlit "nlen")n ->
w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(compact_length_pair,s)=(None,t) ->
exists mid clen raw,evaluate(compact_encode_call,s)=(None,mid) /\evaluate(measure_compact_tail,mid)=(None,t) /\
has_word mid(strlit "clen")clen /\w2n clen<=heapEnd+2 /\eval mid(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord raw) /\
unchanged_around_bytes s mid(w2n dst)(w2n n/2+2) /\ first_at mid dst clen(observed_first clen raw).
Proof.
intros M Buf Len Fit Space E;destruct(seq_done _ _ _ _ E) as (mid & Compact & Tail).
destruct(compact_sets_length _ _ _ M Compact) as (clen & Cl & Bound).
assert(B:has_word mid(strlit "cbuf")dst) by(unfold has_word;rewrite(framed_sound(strlit "cbuf") compact_encode_call eq_refl _ _ _ Compact Logic.I);exact Buf).
pose proof Tail as Tmp;destruct(normal_bind _ _ _ _ _ _ _ Tmp) as (vs & pc & ls & rt & val & z & fin & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval mid(LoadByte(Var Local(strlit "cbuf")))) as [v|] eqn:Read;[|discriminate].
cbn [eval] in Read;rewrite B in Read;cbn [ValWord] in Read;destruct(mem_load_byte _ _ _ _) as [b|] eqn:Byte;[|discriminate];injection Read as <-.
exists mid,clen,(w2w b);split;[exact Compact|split;[exact Tail|split;[exact Cl|split;[exact Bound|split]]]].
- cbn [eval];rewrite B;cbn [ValWord];rewrite Byte;reflexivity.
- split;[exact(compact_call_range s mid dst n (proj1 M) Buf Len Fit Space Compact)|].
unfold first_at,observed_first;destruct((n2w 0<+clen)%w);[cbn [eval ValWord];rewrite Byte|];reflexivity.
Qed.
End Qz401.

Module Qz402.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz3fe Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Theorem prepared_compact_measure {F} (s t:state 64 F) hp node kind:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")kind ->evaluate(extend_prepare,s)=(None,t) ->
exists (enc last:state 64 F) clen raw, mapped enc /\has_word enc(strlit "node")node /\has_word enc(strlit "k")kind /\
has_word enc(strlit "clen")clen /\eval enc(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord raw) /\
evaluate(measure_compact_tail,enc)=(None,last) /\
(forall a,outside_compact_heap hp a ->memory enc a=memory s a) /\be enc=be s /\
has_word t(strlit "cbuf")hp /\has_word t(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
first_at t hp clen(observed_first clen raw) /\forall val,has_word last payload_key val ->has_word t payload_key val.
Proof.
intros Map Hp Fit Node Kind Run;pose proof(proj1 Map) as Code.
destruct(normal_decl _ _ _ _ _ _ Run) as (n & u & Read & R1 & ->).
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
{ refine(f_equal fst (read_only_sound _ Qz56.no_reads_sound mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark) CodeA).
assert(Bm:has_word mid(strlit "cbuf")hp).
{ unfold has_word;rewrite(framed_sound(strlit "cbuf") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:has_word mid(strlit "nlen")nw).
{ unfold has_word;rewrite(framed_sound(strlit "nlen") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(framed_sound(strlit "nlen") reserve_compact eq_refl _ _ _ Alloc I);exact Nlen. }
assert(Am:mapped allocated) by(exact(mapped_preserved _ entry allocated _ Alloc Map)).
assert(Mm:mapped mid) by(exact(mapped_preserved _ flag_entry mid _ Mark Am)).
destruct(compact_pair_observations mid last hp nw Mm Bm Nm Nfit ltac:(pose proof(w2n_lt heap_limit);lia) Pair) as
(encoded & clen & raw & Compact & Measure & Cl & Bound & Byte & Range & Obs).
assert(Me:mapped encoded) by(exact(mapped_preserved _ _ _ _ Compact Mm)).
assert(Keep:forall key w, key<>strlit "isl" ->key<>strlit "nlen" ->framed key reserve_compact=true ->framed key mark=true ->framed key compact_encode_call=true ->has_word s key w ->has_word encoded key w).
{ intros key w I N A B C H;unfold has_word;rewrite(framed_sound key _ C _ _ _ Compact Logic.I),(framed_sound key _ B _ _ _ Mark Logic.I).
unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite(framed_sound key _ A _ _ _ Alloc Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Benc:has_word encoded(strlit "cbuf")hp) by(unfold has_word;rewrite(framed_sound(strlit "cbuf") compact_encode_call eq_refl _ _ _ Compact Logic.I);exact Bm).
pose proof(evaluate_invariants _ _ _ _ Alloc) as (_ & _ & BE1 & _);pose proof(evaluate_invariants _ _ _ _ Mark) as (_ & _ & BE2 & _);
pose proof(evaluate_invariants _ _ _ _ Compact) as (_ & _ & BE3 & _);change(be allocated=be s) in BE1;change(be mid=be allocated) in BE2.
pose proof(evaluate_invariants _ _ _ _ Measure) as (Dlast & _ & BElast & _).
pose proof(f_equal fst(measure_tail_readonly encoded last None (proj1 Me) Measure)) as Data;change(memory last=memory encoded) in Data.
exists encoded,last,clen,raw;split;[exact Me|split;[exact(Keep (strlit "node") node ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl eq_refl Node)|split;[exact(Keep (strlit "k") kind ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl eq_refl Kind)|]]].
split;[exact Cl|split;[exact Byte|split;[exact Measure|split]]].
- intros a Outside;rewrite Range;[rewrite Mem;exact(f_equal(fun m=>m a)Same)|unfold outside_compact_heap in Outside;lia].
- split;[congruence|split].
+ do 2 (apply leave_word;[discriminate|]);unfold has_word;rewrite(framed_sound(strlit "cbuf") measure_compact_tail eq_refl _ _ _ Measure Logic.I);exact Benc.
+ split;[do 2 (apply leave_word;[discriminate|]);unfold has_word;rewrite(framed_sound(strlit "clen") measure_compact_tail eq_refl _ _ _ Measure Logic.I);exact Cl|split;[exact Bound|split]].
* apply(first_at_frame encoded last _ _ _ Dlast BElast);[rewrite Data;reflexivity|exact Obs].
* intros val H;do 2(apply leave_word;[discriminate|]);exact H.
Qed.
End Qz402.

Module Qz403.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz39e Qz394 Qz398 Qz3f3.
Import Qz3fe.
Import Qz3a1 Qz39f Qz3ff Qz400.
Import Qz395 Qz39c Qz39b Qz39a.
Theorem begin_compact_path {F} (s t:state 64 F) fr node kind ret:
has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->eval s begin_tag=Some(ValWord kind) ->
(kind=n2w 1 \/kind=n2w 2) ->evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists entry mid last:state 64 F,evaluate(extend_prepare,entry)=(None,mid) /\evaluate(begin_stores,mid)=(Some(panSem.Return ret),last) /\
memory t=memory last /\memory entry=memory s /\globals entry=globals s /\memaddrs entry=memaddrs s /\be entry=be s /\code entry=code s /\
has_word entry(strlit "node")node /\has_word entry(strlit "k")kind /\has_word mid(strlit "fr")fr /\globals t=globals last.
Proof.
intros Fr Node Tag Which E;destruct(returned_decl _ _ _ _ _ _ _ E) as (tag & u & Read & A & ->).
change(eval s begin_tag=Some tag) in Read;rewrite Tag in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A) as (x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C) as (zz & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(K:has_word entry(strlit "k")kind) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).

lazymatch type of Run with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after p _ _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) Run) as (mid & Prepare & Stores) end.
assert(Frame:has_word entry(strlit "fr")fr) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr).
assert(Fm:has_word mid(strlit "fr")fr) by(unfold has_word;lazymatch type of Prepare with evaluate(?p,_)=_=>rewrite(framed_sound(strlit "fr") p eq_refl _ _ _ Prepare I);exact Frame end).
rewrite evaluate_eqn in Prepare;cbn [evaluate_body eval] in Prepare;rewrite K in Prepare.
assert(Prep:evaluate(extend_prepare,entry)=(None,mid)) by(destruct Which as [->| ->];exact Prepare).
exists entry,mid,last;split;[exact Prep|split;[exact Stores|]];repeat split;try reflexivity;try assumption;
unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node.
Qed.
End Qz403.

Module Qz404.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz3fe Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Theorem prepared_extension_width {F} (s t:state 64 F) hp node:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 2) ->evaluate(extend_prepare,s)=(None,t) ->
exists clen cf,has_word t(strlit "cbuf")hp /\has_word t(strlit "clen")clen /\
w2n clen<=heapEnd+2 /\first_at t hp clen cf /\has_word t payload_key(n2w(string_width clen cf)).
Proof.
intros M Hp Fit Node K Run;destruct(prepared_compact_measure s t hp node _ M Hp Fit Node K Run) as
(enc & last & clen & raw & Me & Ne & Ke & Cl & Byte & Tail & Keep & BE & Buf & Len & Bound & First & Payload).
exists clen,(observed_first clen raw);split;[exact Buf|split;[exact Len|split;[exact Bound|split;[exact First|]]]].
apply Payload;rewrite observed_width;exact(proj1(measured_extension_payload enc last clen raw (proj1 Me) Ke Cl Byte Tail)).
Qed.
Theorem prepared_leaf_width {F} (s t:state 64 F) hp node value vlen vf:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->eval s(leaf_field 48)=Some(ValWord value) ->
eval s(leaf_field 56)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall a,In a [(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->outside_compact_heap hp a) ->
evaluate(extend_prepare,s)=(None,t) ->
exists clen cf,has_word t(strlit "cbuf")hp /\has_word t(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
first_at t hp clen cf /\has_word t payload_key(n2w(string_width clen cf+string_width vlen vf)).
Proof.
intros M Hp Fit Node K V L Vf Sep Run;destruct(prepared_compact_measure s t hp node _ M Hp Fit Node K Run) as
(enc & last & clen & raw & Me & Ne & Ke & Cl & Byte & Tail & Keep & BE & Buf & Len & Bound & First & Payload).
assert(D:memaddrs enc=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,In i [48;56] ->eval enc(leaf_field i)=eval s(leaf_field i)).
{ intros i H;apply(leaf_field_frame s enc node i Node Ne D);apply Keep,Sep;left;destruct H as [<-|[<-|[]]];cbn;auto. }
assert(Fir:first_at enc value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Positive;[|unfold first_at in *;rewrite Positive in *;exact Vf].
apply(first_at_frame s enc _ _ _ D BE);[apply Keep,Sep;right;auto|exact Vf]. }
exists clen,(observed_first clen raw);split;[exact Buf|split;[exact Len|split;[exact Bound|split;[exact First|]]]].
apply Payload;rewrite observed_width;exact(proj1(measured_leaf_payload enc last node clen raw value vlen vf (proj1 Me) Ke Ne Cl Byte (eq_trans(Field 48 ltac:(cbn;auto)) V)(eq_trans(Field 56 ltac:(cbn;auto)) L) Fir Tail)).
Qed.
End Qz404.

Module Qz405.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qzde Qz9d.
Import Qz395 Qz50 Qz68.
Theorem measured_frame_stores {F} (s t:state 64 F) fr compact clen payload ret:
has_word s(strlit "fr")fr ->has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->has_word s payload_key payload ->
evaluate(begin_stores,s)=(Some(panSem.Return ret),t) ->
memory t(fr+n2w 24)%w=panSem.Word compact /\memory t(fr+n2w 32)%w=panSem.Word clen /\memory t(fr+n2w 40)%w=panSem.Word payload /\
forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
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
assert(L:has_word u(strlit "clen")clen) by(unfold has_word;rewrite Lu;exact Len).
assert(P:has_word v payload_key payload) by(unfold has_word;rewrite Lv;exact Pay).
destruct(stored_word s u _ (Var Local(strlit "cbuf")) _ compact (increment_eval s _ fr (n2w 24) Fr) Buf A) as (_ & CA & OtherA).
destruct(stored_word u v _ (Var Local(strlit "clen")) _ clen (increment_eval u _ fr (n2w 32) Fu) L B) as (_ & CB & OtherB).
destruct(stored_word v z _ (Var Local(strlit "payload")) _ payload (increment_eval v _ fr (n2w 40) Fv) P C) as (_ & Cell & OtherC).
change(memory (empty_locals z)) with(memory z).
assert(D:forall i j,i<64 ->j<64 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J Ne Same;apply Ne;eapply offset_equal;[change(dimword 64) with 18446744073709551616;lia|change(dimword 64) with 18446744073709551616;lia|exact Same]. }
split;[rewrite OtherC,OtherB by(apply D;lia);exact CA|split;[rewrite OtherC by(apply D;lia);exact CB|split;[exact Cell|]]].
intros a D1 D2 D3;rewrite OtherC,OtherB,OtherA by assumption;reflexivity.
Qed.
End Qz405.

Module Qz406.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz3fe Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405 Qz395.
Definition initial_value_width {F} (s:state 64 F) (kind node hp:word64)(extra:N):=
(kind=n2w 2 /\extra=0) \/(kind=n2w 1 /\exists value vlen vf,
eval s(leaf_field 48)=Some(ValWord value) /\eval s(leaf_field 56)=Some(ValWord vlen) /\first_at s value vlen vf /\
(forall a,In a [(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->outside_compact_heap hp a) /\extra=string_width vlen vf).
Theorem initialize_measured_node {F} (s t:state 64 F) fr node hp kind extra ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->eval s begin_tag=Some(ValWord kind) ->
initial_value_width s kind node hp extra ->
(forall i,In i[24;32;40] ->byte_align hp<>(fr+n2w i)%w) ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists clen cf,memory t(fr+n2w 24)%w=panSem.Word hp /\memory t(fr+n2w 32)%w=panSem.Word clen /\
memory t(fr+n2w 40)%w=panSem.Word(n2w(string_width clen cf+extra)) /\w2n clen<=heapEnd+2 /\first_at t hp clen cf /\
forall a,outside_compact_heap hp a ->(forall i,In i[24;32;40] ->a<>(fr+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr Node Tag Src Sep Run.
assert(Which:kind=n2w 1 \/kind=n2w 2) by(destruct Src as [[? _]|[? _]];auto).
destruct(begin_compact_path s t fr node kind ret Fr Node Tag Which Run) as (entry & mid & last & Prepare & Stores & Out & Mem & G & D & BE & C & N & K & Fm & Gout).
assert(Me:mapped entry) by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(rewrite G;exact Hp).
assert(W:exists clen cf,has_word mid(strlit "cbuf")hp /\has_word mid(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
first_at mid hp clen cf /\has_word mid payload_key(n2w(string_width clen cf+extra))).
{ destruct Src as [[-> ->]|[-> (value & vl & vf & Ptr & Len & First & Away & ->)]].
- destruct(prepared_extension_width entry mid hp node Me He Fit N K Prepare) as (cl & fb & A & B & H & Fi & P).
exists cl,fb;rewrite N.add_0_r;auto 6.
- assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node _ Node N D);rewrite Mem;reflexivity).
assert(Fir:first_at entry value vl vf) by(apply(first_at_frame s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
exact(prepared_leaf_width entry mid hp node value vl vf Me He Fit N K (eq_trans(Field 48)Ptr)(eq_trans(Field 56)Len) Fir Away Prepare). }
destruct W as (clen & cf & Buf & Cl & Bound & First & Payload).
destruct(measured_frame_stores mid last fr hp clen _ ret Fm Buf Cl Payload Stores) as (StoreBuf & StoreLen & StorePay & Other).
exists clen,cf;rewrite Out;split;[exact StoreBuf|split;[exact StoreLen|split;[exact StorePay|split;[exact Bound|split]]]].
- pose proof(evaluate_invariants _ _ _ _ Run) as (Dt & _ & Bt & _);pose proof(evaluate_invariants _ _ _ _ Prepare) as (Dm & _ & Bm & _).
apply(first_at_frame mid t _ _ _ ltac:(congruence) ltac:(congruence));[rewrite Out;apply Other;apply Sep;cbn;auto|exact First].
- intros a Away Sites;rewrite Other by(apply Sites;cbn;auto);rewrite(prepared_key_footprint entry mid hp (proj1 Me) He Fit Prepare a Away),Mem;reflexivity.
Qed.
End Qz406.

Module Qz407.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz3fe Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qzc3 Qz9f ProtectedGlobal.
Definition after_compact_reservation:=match extend_prepare with Dec _ _ _ (Seq _ p)=>p|_=>panLang.Skip end.
Example after_reserve_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)after_compact_reservation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma compact_reservation_frontier {F} (s t:state 64 F) hp fp sp n:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "nlen")n ->
evaluate(reserve_compact,s)=(None,t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n heap_limit.
Proof.
intros C P Ord Nn E;destruct(assignment_call _ _ _ _ _ E) as (vs & b & ls & rt & val & z & Args & L & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
change(lookup_code(code s)(strlit "alloc")[ValWord(compact_size_word n)]=Some(b,(ls,rt))) in L.
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ C P Ord L Run) as (-> & Room & Ptrs & Ordered & _).
set(next:=Qz4f.heap_next hp(compact_size_word n)) in *;exists next;split;[exact(proj1 Ptrs)|].
destruct Ord as (_ & _ & _ & _ & _ & Ah & _);destruct Ordered as (_ & High & _ & _ & _ & An & _).
apply aligned_iff in Ah,An;change(w2n hp mod 8=0) in Ah;change(w2n next mod 8=0) in An.
rewrite compact_size_nat in Room;change(w2n heap_limit) with scratchStart;lia.
Qed.
Theorem prepared_heap_frontier {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->evaluate(extend_prepare,s)=(None,t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n heap_limit.
Proof.
intros M P Ord Run;destruct(normal_decl _ _ _ _ _ _ Run) as (n & u & Read & R1 & ->).
destruct(scalar_load_word _ _ _ Read) as (nw & ->).
destruct(seq_done _ _ _ _ R1) as (allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Nlen:has_word entry(strlit "nlen")nw) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(compact_reservation_frontier entry allocated hp fp sp nw (proj1 M) P Ord Nlen Alloc) as (next & G & Bounds).
exists next;split;[|exact Bounds].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord next)).
rewrite(full_globals_sound _ _ (preserves_key_sound _ 16) after_compact_reservation after_reserve_heap allocated u None
(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)) R2);exact G.
Qed.
End Qz407.

Module Qz408.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz3fe Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qzc3 Qz9f ProtectedGlobal.
Import Qz403 Qz406 Qz407 Qz395.
Example begin_stores_keep_hp:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")0)begin_stores=true.
Proof. reflexivity. Qed.
Theorem initialized_compact_frontier {F} (s t:state 64 F) fr node hp fp sp kind ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
eval s begin_tag=Some(ValWord kind) ->(kind=n2w 1 \/kind=n2w 2) ->evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n heap_limit.
Proof.
intros M P Ord Fr Node Tag Which Run;destruct(begin_compact_path s t fr node kind ret Fr Node Tag Which Run) as
(entry & mid & last & Prep & Stores & Out & Mem & G & D & BE & C & Ne & K & Fm & Go).
assert(Me:mapped entry) by(split;[rewrite C;apply M|rewrite D;apply M]).
destruct(prepared_heap_frontier entry mid hp fp sp Me ltac:(unfold arena_pointers;rewrite G;exact P) Ord Prep) as (next & Next & Bounds).
exists next;split;[rewrite Go;rewrite(full_globals_sound _ _ (preserves_key_sound _ 0) begin_stores begin_stores_keep_hp mid last _ (eq_trans(evaluate_code_invariant _ _ _ _ Prep)(proj1 Me)) Stores);exact Next|exact Bounds].
Qed.
End Qz408.

Module Qz409.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Theorem allocated_leaf_packet {F} (s t:state 64 F) node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->first_at s value vlen vf ->
eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=string_width clen cf+string_width vlen vf ->
evaluate(fill_buffer,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Hl Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E bytes.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & ->).
assert(Add:eval s fill_bytes=Some(ValWord(n2w bytes))).
{ unfold fill_bytes;cbn [eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(header_width payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload) at 2;rewrite word_add_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Add in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Map),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
pose proof(evaluate_invariants _ _ _ _ Alloc) as (D & _ & BE & _).
pose proof(mapped_preserved _ _ _ _ Alloc Map) as Mz.
apply(heap_alloc_return _ _ (n2w bytes) _) in Alloc;[|exact(proj1 Map)|reflexivity].
destruct Alloc as (base & Gp & Space & Limit & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Gp;rewrite Hp in Gp;injection Gp as <-.
specialize(Space Fit);assert(Small:bytes<dimword 64) by(unfold bytes;pose proof(header_width_bounds payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\has_word entry(strlit "buf")hp /\
has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload /\
has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as (Ne & Ke & Buf & He & Pa & Co & Le).
assert(Fir:forall ptr n f,first_at s ptr n f ->first_at entry ptr n f).
{ intros;apply(first_at_frame s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(B:w2n hp+bytes<=w2n heap_limit) by lia.
assert(Room:w2n hp+header_width payload+string_width clen cf+128<dimword 64).
{ change(w2n heap_limit) with 2952790016 in B;change(dimword 64) with 18446744073709551616;unfold bytes in B;lia. }
destruct(leaf_buffer_effect entry fin node hp payload compact clen cf value vlen vf ret Mz Ne Ke Buf He Pa Co Le
(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48) Ptr) (eq_trans(Field 56) Size) Sep CS VS Room Run)
as (-> & Cache & Count & Away).
assert(Eq:header_width payload+string_width clen cf+string_width vlen vf=bytes) by(unfold bytes;lia).
rewrite Eq in Count;split;[reflexivity|split;[exact Cache|split;[exact Count|split;[exact B|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away.
- exact(f_equal(fun m=>m a)Mem).
- intro Same;subst a;rewrite frame_slot_offset in High by(pose proof(w2n_lt hp);lia);lia.
- intro Same;subst a;rewrite frame_slot_offset in High by(pose proof(w2n_lt hp);lia);lia.
- right;unfold bytes in B;lia.
Qed.
End Qz409.

Module Qz40a.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz409 Qz3a7 Qz394 Qz2ef Qz3ef Qz82.
Theorem measured_leaf_packet {F} (s t:state 64 F) node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->
has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->first_at s value vlen vf ->
eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=string_width clen cf+string_width vlen vf ->
evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map) in L.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (w & [= <-] & Arg & ->).
assert(Pure:@preserves_data F(function_body guestFn_rlp_list_header_len)).
{ apply(arithmetic_body_sound (arithmetic_function 4) (arithmetic_functions_sound 4));vm_compute;reflexivity. }
pose proof(Pure (set_locals ls(dec_clock s)) z _ (proj1 Map) Measure) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl.
change(memory z=memory s) in Mem;change(globals z=globals s) in Gl.
pose proof(exact_list_length (set_locals ls(dec_clock s)) z payload rv (proj1 Map) Arg Measure) as ->.
pose proof(mapped_preserved _ _ _ _ Measure Map) as Mz;pose proof(evaluate_invariants _ _ _ _ Measure) as (D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\
has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload /\
has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as (Ne & Ke & He & Pa & Co & Le).
assert(Fir:forall ptr n f,first_at s ptr n f ->first_at entry ptr n f).
{ intros;apply(first_at_frame s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(globals entry) with(globals z);rewrite Gl;exact Hp).
destruct(allocated_leaf_packet entry fin node hp payload compact clen cf value vlen vf ret Mz H Fit Ne Ke He Pa Co Le
(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48) Ptr) (eq_trans(Field 56) Size) Sep Before CS VS PS Sum Run)
as (Zero & Cache & Count & Bound & Away).
split;[exact Zero|split;[exact Cache|split;[exact Count|split;[exact Bound|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away by exact High;exact(f_equal(fun m=>m a) Mem).
Qed.
End Qz40a.

Module Qz40b.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz409 Qz3a7 Qz394 Qz2ef Qz3ef Qz82.
Import Qz40a Qz39a Qz396 Qz398 Qz2d2.
Lemma actual_frame_value {F} (s:state 64 F) key base slot w v:
has_word s key base ->memory s(base+n2w slot)%w=panSem.Word w ->
eval s(panLang.Load One(increment key(n2w slot)))=Some v ->v=ValWord w.
Proof.
intros P M Read;destruct(scalar_load_word _ _ _ Read) as (got & ->).
rewrite(finish_field_word _ _ _ _ _ _ P M Read);reflexivity.
Qed.
Lemma skip_leaf_measure {F} (s t:state 64 F) tag p:tag=2 \/tag=3 ->has_word s(strlit "k")(n2w 1) ->
evaluate(when_tag tag p,s)=(None,t) ->t=s.
Proof.
intros Tag K Run;rewrite evaluate_eqn in Run;cbn [when_tag evaluate_body eval] in Run;rewrite K in Run.
destruct Tag as [->| ->];change(evaluate(panLang.Skip,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.
Theorem finish_leaf_frame {F} (s t:state 64 F) fr node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->
memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->
memory s(fr+n2w 32)%w=panSem.Word clen ->
first_at s compact clen cf ->first_at s value vlen vf ->
eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=string_width clen cf+string_width vlen vf ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 1)) by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A) as (pay & v & Rp & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (buf & w & Rc & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as (len & last & Rl & E & ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 40 payload pay);[|exact Payload|exact Rp] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 24 compact buf);[|exact Compact|exact Rc] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 32 clen len);[|exact Length|exact Rl] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
change(evaluate(Seq(when_tag 2 extension_sizes)(Seq(when_tag 3 branch_sizes)prepend_header),entry)=(Some(panSem.Return ret),last)) in E.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 2 extension_sizes) eq_refl a b (Some(panSem.Return v)) R) E) as (mid & Ext & Later).
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\has_word entry(strlit "payload")payload /\
has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as (Ne & K & Pa & Co & Cl).
pose proof(skip_leaf_measure _ _ _ _ (or_introl eq_refl) K Ext) as ->.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 3 branch_sizes) eq_refl a b (Some(panSem.Return v)) R) Later) as (mid & Branch & Header).
pose proof(skip_leaf_measure _ _ _ _ (or_intror eq_refl) K Branch) as ->.
assert(Fi:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node i Node Ne);reflexivity).
exact(measured_leaf_packet entry last node hp payload compact clen cf value vlen vf ret Map Hp Fit Ne K Pa Co Cl CF VF
(eq_trans(Fi 48) Ptr) (eq_trans(Fi 56) Size) Sep Before CS VS PS Sum Header).
Qed.
End Qz40b.

Module Qz40c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Definition fill_finish_call:=match fill_pop_arm with Seq p _=>p|_=>panLang.Skip end.
Example scratch_after_finish:call_global_check (strlit "scratch_ptr")(preserves_key (strlit "scratch_ptr") 16) fill_finish_call=true.
Proof. vm_compute;reflexivity. Qed.
Lemma packed_links_after_pop m m' low q rest:
packed_rlp_links m low(q::rest) ->(forall p,In p (q::rest) ->m' p=m p) ->
m' q=panSem.Word(parent_of rest) /\packed_rlp_links m' low rest.
Proof.
intros(Base & NZ & Link & Tail) Same;split;[rewrite Same by(left;reflexivity);exact Link|].
assert(Keep:forall chain bound,packed_rlp_links m bound chain ->(forall p,In p chain ->m' p=m p) ->
packed_rlp_links m' bound chain).
{ induction chain as [|h tl IH];intros bound H Stable;[exact H|];destruct H as (Lo & Valid & Parent & Rem).
split;[exact Lo|split;[exact Valid|split;[rewrite Stable by(left;reflexivity);exact Parent|]]].
apply(IH _ Rem);intros;apply Stable;right;assumption. }
assert(Saved:packed_rlp_links m' (w2n q+48) rest) by(apply(Keep _ _ Tail);intros;apply Same;right;assumption).
eapply(packed_link_frame m' m' rest (w2n q+48) low ltac:(lia) Saved);auto.
Qed.
Lemma packed_pop_result {F} (s t:state 64 F) sp q rest:
code s=guest_table ->packed_walk s sp (q::rest) ->
(forall mid,evaluate(fill_finish_call,s)=(None,mid) ->forall p, In p(q::rest) ->memory mid p=memory s p) ->
evaluate(fill_pop_arm,s)=(None,t) -> packed_walk t sp rest /\push_or_pop sp sp (q::rest) rest.
Proof.
intros C (Sp & Low & Top & Links) Protect Run;destruct(seq_done _ _ _ _ Run) as (mid & Finish & Pop).
change(evaluate(fill_finish_call,s)=(None,mid)) in Finish.
pose proof(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 16) fill_finish_call scratch_after_finish s mid _ C Finish) as Scratch.
destruct(packed_links_after_pop _ _ _ _ _ Links (Protect _ Finish)) as (Parent & Saved).
assert(Tm:has_word mid top_key q) by(unfold has_word;rewrite(framed_sound top_key fill_finish_call eq_refl _ _ _ Finish Logic.I);exact Top).
destruct(assignment_state _ _ _ _ Pop) as (value & Read & ->).
assert(V:value=ValWord(parent_of rest)).
{ change(eval mid (panLang.Load One (Op asm.Add [Var Local(strlit "top");panLang.Const(n2w 0)]))=Some value) in Read.
apply(frame_load_value mid q 0 (parent_of rest) value Tm);[rewrite(proj1 WORD_ADD_0);exact Parent|exact Read]. }
subst value;split;[split;[rewrite <-Sp;exact Scratch|split;[exact Low|split;[unfold top_key,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Saved]]]|right;exists q;split;[reflexivity|lia]].
Qed.
End Qz40c.

Module Qz40d.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz409 Qz3a7 Qz394 Qz2ef Qz3ef Qz82.
Import Qz40a Qz39a Qz396 Qz398 Qz2d2.
Import Qz40b Qz40c Qz3a5 Qz3a9 Qz7e Qz35c.
Lemma member_above_scratch m low frames:packed_rlp_links m low frames ->
forall a,In a frames ->low<=w2n a.
Proof.
revert low;induction frames as [|p rest IH];intros low Links a Member;[contradiction|].
destruct Links as (Base & _ & _ & Tail);destruct Member as [<-|InTail];[exact Base|specialize(IH _ Tail a InTail);lia].
Qed.
Definition finish_leaf_data {F} (s:state 64 F) fr node:=exists hp payload compact clen cf value vlen vf,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=w2n heap_limit /\memory s node=panSem.Word(n2w 1) /\
memory s(fr+n2w 40)%w=panSem.Word payload /\memory s(fr+n2w 24)%w=panSem.Word compact /\memory s(fr+n2w 32)%w=panSem.Word clen /\
first_at s compact clen cf /\first_at s value vlen vf /\memory s(node+n2w 48)%w=panSem.Word value /\
memory s(node+n2w 56)%w=panSem.Word vlen /\ memaddrs s(node+n2w 48)%w /\memaddrs s(node+n2w 56)%w /\
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) /\w2n node+24<=w2n hp /\
w2n clen+9<dimword 64 /\w2n vlen+9<dimword 64 /\w2n payload+9<dimword 64 /\w2n payload=string_width clen cf+string_width vlen vf.
Theorem leaf_finish_links {F} (s t:state 64 F) sp fr rest node:mapped s ->
packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->finish_leaf_data s fr node ->
evaluate(fill_finish_call,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map (_ & Low & Top & Links) Nd (hp & payload & compact & clen & cf & value & vlen & vf & Hp & Fit & Tag & Pay & Comp & Cl &
CF & VF & Ptr & Len & Pm & Lm & Sep & Before & CS & VS & PS & Sum) Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
unfold lookup_code in L;rewrite(proj1 Map),finish_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "fr")fr /\has_word entry(strlit "node")node) by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval entry _ _ _ (proj2 Keys)).
cbn [ValWord mem_load mem_load_f];change(memaddrs entry) with(memaddrs s);change(memory entry) with(memory s);
destruct(classical_dec _) as [Yes|No];[rewrite Cell;reflexivity|contradiction]. }
destruct(finish_leaf_frame entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit (proj2 Keys) (proj1 Keys)
Tag Pay Comp Cl CF VF (Field 48 value Ptr Pm) (Field 56 vlen Len Lm) Sep Before CS VS PS Sum Run)
as (_ & _ & _ & _ & Away).
intros p InP;apply Away;pose proof(member_above_scratch _ _ _ Links p InP);change(w2n heap_limit) with scratchStart;lia.
Qed.
End Qz40d.

Module Qz40e.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz3fe Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405 Qz395.
Import Qz406 Qz408 Qz40d.
Lemma width_room len first:string_width len first<=w2n len+9.
Proof. unfold string_width;destruct(bare_octet len first);pose proof(header_width_bounds len);lia. Qed.
Theorem begin_installs_leaf_data {F} (s t:state 64 F) fr node hp fp sp value vlen vf ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->eval s begin_tag=Some(ValWord(n2w 1)) ->
memory s node=panSem.Word(n2w 1) ->w2n node+64<=w2n hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
memory s(node+n2w 48)%w=panSem.Word value ->memory s(node+n2w 56)%w=panSem.Word vlen ->
memaddrs s(node+n2w 48)%w ->memaddrs s(node+n2w 56)%w ->first_at s value vlen vf ->
((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) ->w2n vlen<=heapEnd ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->finish_leaf_data t fr node.
Proof.
intros M P Ord Fr Node Tag Kind Before Low High Ptr Len Pd Ld First ValueBelow Vsize Run.
destruct(initialized_compact_frontier s t fr node hp fp sp _ ret M P Ord Fr Node Tag (or_introl eq_refl) Run) as (next & Next & Adv & Fit).
assert(Base:w2n hp<=w2n heap_limit) by lia.
assert(R:w2n fr+48<=dimword 64) by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp) by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n heap_limit ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i [<-|[<-|[<-|[]]]] Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;change(w2n heap_limit) with scratchStart in Lo;lia. }
assert(Addr:forall i,i<=56 ->w2n(node+n2w i)%w=w2n node+i).
{ intros;apply frame_slot_offset;pose proof(w2n_lt hp);lia. }
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(leaf_field i)=Some(ValWord w)).
{ intros i w V D;unfold leaf_field;cbn [eval];rewrite(increment_eval s _ _ _ Node);cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite V;reflexivity|contradiction]. }
assert(Leaves:forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->w2n a+8<=w2n hp).
{ intros a [[<-|[<-|[]]]|[Pos ->]];[rewrite Addr by lia;lia|rewrite Addr by lia;lia|apply ValueBelow;exact Pos]. }
assert(Src:initial_value_width s(n2w 1)node hp (string_width vlen vf)).
{ right;split;[reflexivity|exists value,vlen,vf;split;[apply Field;assumption|split;[apply Field;assumption|split;[exact First|split;[intros a Live;left;exact(Leaves _ Live)|reflexivity]]]]]. }
destruct(initialize_measured_node s t fr node hp (n2w 1) _ ret M (proj1 P) Base Fr Node Tag Src (Apart (byte_align hp) ltac:(lia)) Run)
as (clen & cf & Buf & Cl & Pay & Clsize & CF & Keep).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a) by(intros a Below;apply Keep;[left;exact Below|apply Apart;lia]).
pose proof(evaluate_invariants _ _ _ _ Run) as (D & _ & BE & _).
assert(VF:first_at t value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s t _ _ _ D BE);[apply Old,ValueBelow;reflexivity|exact First]. }
set(count:=string_width clen cf+string_width vlen vf).
assert(Small:count+9<dimword 64).
{ unfold count;pose proof(width_room clen cf);pose proof(width_room vlen vf);change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64) with 18446744073709551616;lia. }
assert(Count:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
exists next,(n2w count),hp,clen,cf,value,vlen,vf;split;[exact Next|split;[exact Fit|split;[rewrite Old by lia;exact Kind|]]].
split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact VF|]]]]].
split;[rewrite Old by(rewrite Addr by lia;lia);exact Ptr|split;[rewrite Old by(rewrite Addr by lia;lia);exact Len|]].
split;[rewrite D;exact Pd|split;[rewrite D;exact Ld|split]].
- intros a [Fields|[[Pos ->]|V]];[specialize(Leaves a(or_introl Fields));lia|lia|specialize(Leaves a(or_intror V));lia].
- rewrite Count;change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64) with 18446744073709551616 in *;unfold count in *;repeat split;lia.
Qed.
End Qz40e.

Module Qz40f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz40c Qz3a8 Qz63.
Example scan_preserves_pointer key:In key [strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->
call_global_check key (preserves_key key 4) scan_choices=true.
Proof. intros [<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Theorem packed_scan {F} (s t:state 64 F) sp q rest:
code s=guest_table ->packed_walk s sp (q::rest) ->evaluate(scan_choices,s)=(None,t) ->
packed_walk t sp (q::rest).
Proof.
intros C (Sp & Low & Top & Links) E.
pose proof(packed_rlp_space _ _ _ Links) as Bound.
destruct Links as (Base & NZ & Link & Tail).
pose proof(packed_rlp_space _ _ _ Tail) as Room.
assert(End:w2n q+48<=dimword 64) by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
assert(Index:w2n(q+n2w 16)%w=w2n q+16) by(apply frame_slot_offset;lia).
split;[rewrite <-Sp;apply(full_globals_sound _ _ (preserves_key_sound _ 4) _ (scan_preserves_pointer _ ltac:(cbn;auto)) _ _ _ C E)|].
split;[exact Low|split;[unfold has_word;rewrite(framed_sound top_key scan_choices eq_refl _ _ _ E Logic.I);exact Top|]].
split;[exact Base|split;[exact NZ|split]].
- rewrite(scan_frame_cell s t q q C Top);[exact Link|intro Eq;apply(f_equal w2n) in Eq;lia|exact E].
- apply(packed_link_frame (memory s)(memory t) rest (w2n q+48) (w2n q+48) (N.le_refl _) Tail).
intros a Above;apply(scan_frame_cell s t q a C Top);[intro Eq;subst a;lia|exact E].
Qed.

Theorem packed_scan_decision {F} (s u t:state 64 F) hp fp sp q rest:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
packed_walk s sp(q::rest) ->has_word s(strlit "child")(n2w 0) ->
evaluate(scan_choices,s)=(None,u) ->
(forall mid,evaluate(fill_finish_call,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p) ->
evaluate(If fill_decision fill_push_arm fill_pop_arm,u)=(None,t) ->
exists next after,packed_walk t next after /\push_or_pop sp next (q::rest) after.
Proof.
intros C (Hp & Fp & Sp) (_ & Fit & Low & Order & High & _) Stack Init Scan Protect Choice.
pose proof(packed_scan s u sp q rest C Stack Scan) as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) as Cu.
destruct(if_normal_side _ _ _ _ _ Choice) as [Push|Pop].
- destruct(surviving_scalar s u scan_choices _ _ eq_refl Init Scan) as (node & Child).
assert(Keep:forall key,In key [strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(full_globals_sound _ _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer key K) s u None C Scan). }
destruct Packed as (Su & _ & Top & Links).
destruct(packed_child_push u t sp fp hp node (q::rest) Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low;lia) Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp) Fit Low Push)
as (new & Above & Drop & _ & New & _).
exists new,(new::q::rest);split;[exact New|left;exists new;auto].
- exists sp,rest;exact(packed_pop_result u t sp q rest Cu Packed Protect Pop).
Qed.
End Qz40f.

Module Qz410.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz40f Qz40c Qz3a8 Qz63.
Definition walk_choice:=If fill_decision fill_push_arm fill_pop_arm.
Definition preserved_finish_links {F} root (start:state 64 F):=
forall u sp q rest,reached root start walk_choice u ->packed_walk u sp(q::rest) ->
forall mid,evaluate(fill_finish_call,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p.
Lemma packed_leave {F} (s t:state 64 F) key sp frames:key<>top_key ->
packed_walk t sp frames ->packed_walk (leave_local s t key) sp frames.
Proof. intros N (G & L & T & M);split;[exact G|split;[exact L|split;[apply leave_word;assumption|exact M]]]. Qed.

Theorem packed_walk_iteration {F} root (start s t:state 64 F) sp q rest:
reached root start rlp_walk s ->code s=guest_table ->guest_arenas s ->packed_walk s sp (q::rest) ->
preserved_finish_links root start ->evaluate(rlp_walk,s)=(None,t) ->
exists next after,packed_walk t next after /\push_or_pop sp next (q::rest) after.
Proof.
intros Here C (hp & fp & ptr & (Hp & Fp & Sp) & Ordered) Packed Protect Run.
destruct Packed as (G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(normal_decl _ _ _ _ _ _ Run) as (nd & a & Read & A & ->).
destruct(scalar_load_word _ _ _ Read) as (node & ->).
destruct(normal_decl _ _ _ _ _ _ A) as (kind & b & Tag & B & ->).
destruct(scalar_load_word _ _ _ Tag) as (k & ->).
destruct(normal_decl _ _ _ _ _ _ B) as (child & c & [= <-] & D & ->).
destruct(normal_decl _ _ _ _ _ _ D) as (found & last & [= <-] & E & ->).
destruct(seq_done _ _ _ _ E) as (mid & Scan & Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(K:has_word entry top_key q /\has_word entry(strlit "child")(n2w 0)).
{ unfold entry,top_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:packed_walk entry sp(q::rest)) by(exact(conj G(conj Low(conj(proj1 K) Links)))).
assert(Site:reached root start walk_choice mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ Here
(dec_run (strlit "nd") One _ p s _ Read eq_refl)) as H1 end.
lazymatch type of B with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H1
(dec_run (strlit "k") One _ p _ _ Tag eq_refl)) as H2 end.
lazymatch type of D with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H2
(dec_run (strlit "child") One (panLang.Const(n2w 0)) p _ (ValWord(n2w 0)) eq_refl eq_refl)) as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(packed_scan entry mid sp q rest C Initial Scan) as Mid.
destruct(packed_scan_decision entry mid last hp fp sp q rest C (conj Hp(conj Fp G)) Ordered Initial
(proj2 K) Scan (Protect mid sp q rest Site Mid) Choice) as (next & after & Final & Move).
exists next,after;split;[repeat (apply packed_leave;[discriminate|]);exact Final|exact Move].
Qed.
End Qz410.

Module Qz411.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz7b Qz40b Qz93 Qz336 Qz40e Qz410 Qz40f Qz40c Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz3a2 Qz3a6 Qz406.
Definition leaf_input {F} (s:state 64 F) (hp node:word64):=exists value vlen vf,
memory s node=panSem.Word(n2w 1) /\w2n node+64<=w2n hp /\
memory s(node+n2w 48)%w=panSem.Word value /\memory s(node+n2w 56)%w=panSem.Word vlen /\
memaddrs s(node+n2w 48)%w /\memaddrs s(node+n2w 56)%w /\first_at s value vlen vf /\
((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) /\w2n vlen<=heapEnd.
Lemma leaf_input_frame {F} (s t:state 64 F) hp node:
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
leaf_input s hp node ->leaf_input t hp node.
Proof.
intros D BE Same (v & n & f & Kind & Before & V & L & VD & LD & First & Sep & Bound).
assert(Field:forall i,i<=56 ->memory t(node+n2w i)%w=memory s(node+n2w i)%w).
{ intros;apply Same;rewrite frame_slot_offset;[lia|pose proof(w2n_lt hp);lia]. }
exists v,n,f;rewrite Same by lia;rewrite(Field 48 ltac:(lia)),(Field 56 ltac:(lia)),D.
split;[exact Kind|split;[exact Before|split;[exact V|split;[exact L|split;[exact VD|split;[exact LD|split;[|auto]]]]]]].
destruct((n2w 0<+n)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s t _ _ _ D BE);[apply Same,Sep;reflexivity|exact First].
Qed.
End Qz411.

Module Qz412.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Definition absorb_lane rhs:prog 64:=Seq(panLang.Store(Op Add[local_arg "stp";local_arg "i"])(Op Xor rhs))
(Assign Local(strlit "i")(increment(strlit "i")(n2w 8))).
Definition lane_operands (p:prog 64):=match p with Seq(panLang.Store _(Op Xor rhs))_=>rhs|_=>[] end.
Example absorb_writes_checked:aligned_step=absorb_lane(lane_operands aligned_step) /\unaligned_step=absorb_lane(lane_operands unaligned_step).
Proof. split;reflexivity. Qed.
Lemma absorb_lane_effect {F} rhs (s t:state 64 F) base i:
has_word s(strlit "stp")base ->has_word s(strlit "i")i ->
evaluate(absorb_lane rhs,s)=(None,t) ->has_word t(strlit "stp")base /\
has_word t(strlit "i")(i+n2w 8)%w /\forall a,a<>(base+i)%w ->memory t a=memory s a.
Proof.
intros B I E;destruct(seq_done _ _ _ _ E) as (u & W & Next).
destruct(stored_value _ _ _ _ W) as (v & V);destruct(op_returns_word _ _ _ _ V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (indexed_pointer s "stp" base i B I) V W) as (_ & _ & Clean).
pose proof(proj1(store_keeps_bindings _ _ _ _ W)) as Lu.
assert(Iu:has_word u(strlit "i")i) by (unfold has_word;rewrite Lu;exact I).
destruct(assignment_state _ _ _ _ Next) as (x & A & ->);rewrite(increment_eval _ _ _ _ Iu) in A;injection A as <-.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lu;auto.
Qed.
Lemma absorb_loop_frame {F} rhs fuel:forall i (s t:state 64 F) base,
(i+fuel=17)%nat ->has_word s(strlit "stp")base ->has_word s(strlit "i")(n2w(8*N.of_nat i)) ->
evaluate(While absorb_guard(absorb_lane rhs),s)=(None,t) ->
has_word t(strlit "stp")base /\writes_within(keccak_lanes base)(memory s)(memory t).
Proof.
induction fuel as [|fuel IH];intros i s t base Count B I E.
- assert(i=17%nat) by lia;subst i;rewrite evaluate_eqn in E;cbn [evaluate_body absorb_guard eval local_arg] in E;rewrite I in E.
change((@None(result 64),s)=(None,t)) in E;injection E as <-;split;[exact B|intros a _;reflexivity].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s absorb_guard) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[|injection E as <-;split;[exact B|intros a _;reflexivity]].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(absorb_lane rhs,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_code_sound (absorb_lane rhs) eq_refl (dec_clock s) u _ Body) as Flow;destruct r;contradiction || discriminate E. }
destruct(absorb_lane_effect rhs (dec_clock s) u base _ B I Body) as (Bu & Iu & Clean).
rewrite word_add_n2w in Iu;replace(8*N.of_nat i+8) with (8*N.of_nat(S i)) in Iu by (rewrite Nat2N.inj_succ;lia).
destruct(IH (S i) u t base ltac:(lia) Bu Iu E) as (Bt & Later).
split;[exact Bt|intros a Out;rewrite(Later a Out);apply Clean;intro Eq;apply Out].
exists(8*N.of_nat i);split;[unfold keccak_lane_offsets;apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia]|exact Eq].
Qed.

Import Qz365 Qz8f.
Theorem absorb_block_frame {F} (s t:state 64 F) base ret:
code s=guest_table ->has_word s(strlit "stp")base ->evaluate(absorb,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame D Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
set(branch:=If absorb_test (While absorb_guard aligned_step)(While absorb_guard unaligned_step)).
change(evaluate(Seq branch absorb_end,entry)=(Some(panSem.Return ret),last)) in Body.
destruct(seq_return_after branch absorb_end entry last ret (fun a b rv R=>ordinary_or_raise_sound branch eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(P:has_word entry(strlit "stp")base) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:has_word u(strlit "stp")base /\writes_within(keccak_lanes base)(memory entry)(memory u)).
{ unfold branch in Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;destruct(eval entry absorb_test) as [[[w]| |]|];try discriminate Loop.
destruct(negb _) in Loop;[rewrite(proj1 absorb_writes_checked) in Loop|rewrite(proj2 absorb_writes_checked) in Loop];
exact(absorb_loop_frame _ 17 0 entry u base eq_refl P I Loop). }
destruct A as (Pu & W).
destruct(call_then_return _ _ _ _ _ _ Tail) as (args & pc & ls & sh & val & mid & Args & L & Perm & End).
cbn [extra.OPT_MMAP eval] in Args;rewrite Pu in Args;injection Args as <-.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop) C).
assert(Fn:FLOOKUP guest_table(strlit "keccak_f1600")=Some([(strlit "stp",One)],(function_body guestFn_keccak_f1600,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
eapply(permutation_frame (set_locals (FEMPTY |++ [(strlit "stp",ValWord base)])(dec_clock u)) mid base val);[unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Perm|exact D|].
exact(heap_frame frame _ _ _ W D Own).
Qed.
End Qz412.

Module Qz413.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Lemma sponge_call_frame {F} (s t:state 64 F) e1 e2 base:
code s=guest_table ->eval s e1=Some(ValWord base) ->
evaluate(discard "keccak_absorb_block"[e1;e2],s)=(None,t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame Sep Own;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in A;rewrite B in A;destruct(eval s e2) as [blk|];[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak_absorb_block")=Some([(strlit "stp",One);(strlit "blk",One)],(absorb,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>refine(absorb_block_frame st mid base rv C _ Run frame Sep Own) end.
Unshelve. unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma sponge_guard {F} (s:state 64 F) n i:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n+136<dimword 64 ->
eval s (fst(fst hash_parts))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower (local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0))).
cbn [eval];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w;cbn [word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n (i+136)),(N.leb_spec (i+136)n);try lia;reflexivity.
Qed.

Theorem complete_sponge_blocks {F} (s t:state 64 F) base n i:
code s=guest_table ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "stp")base ->i<=n ->n+136<dimword 64 ->evaluate(full_block_loop,s)=(None,t) ->
exists blocks,let end_:=i+136*blocks in
has_word t(strlit "i")(n2w end_) /\end_<=n /\n-end_<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(n-i) as remaining eqn:Rank;revert s t i Rank.
induction remaining as [remaining IH] using (well_founded_induction N.lt_wf_0).
intros s t i -> C Nw I B Le Fit E;unfold full_block_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(sponge_guard s n i Nw I Le Fit) in E;destruct(N.leb_spec(i+136)n) as [More|Done].
2:{ injection E as <-;exists 0;cbn zeta;replace(i+136*0) with i by lia;split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_or_raise_sound hash_step eq_refl _ _ _ Body) as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";hash_ptr])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u)) in Body.
destruct(seq_done _ _ _ _ Body) as (v & Call & Next).
pose proof(discard_call_locals _ _ _ _ Call) as Lv.
assert(Iv:has_word v(strlit "i")(n2w i)) by (unfold has_word;rewrite Lv;exact I).
destruct(assignment_state _ _ _ _ Next) as (w & V & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136))) v) in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:has_word next(strlit "i")(n2w(i+136))) by (unfold next,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(IH (n-(i+136)) ltac:(lia) next t (i+136) eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Body) C)
ltac:(unfold has_word;rewrite Names by discriminate;exact Nw) Inext
ltac:(unfold has_word;rewrite Names by discriminate;exact B) More Fit E) as (k & Id & Bound & Small & Later & Keep).
exists(1+k);cbn zeta;replace(i+136*(1+k)) with (i+136+136*k) by lia.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(sponge_call_frame (dec_clock s) v (local_arg "stp") hash_ptr base C B Call frame D Own).
Qed.
End Qz413.

Module Qz414.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413 Qzfd Qz9d Qz170 Qz1c5.
Definition overlaps_bytes (base size:N):footprint:=fun a=>w2n a<base+size /\ base<w2n a+8.
Lemma frame_byte_range {F} (s t:state 64 F) base size:
unchanged_around_bytes s t base size ->forall frame,
disjoint_cells(cells frame)(overlaps_bytes base size) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros W frame;apply heap_frame;intros a Outside;apply W;unfold overlaps_bytes in Outside;lia.
Qed.
Lemma copy_call_range {F} (s t:state 64 F) dst src len base n :
code s=guest_table ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 ->w2n base+n<=dimword 64 ->
evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->unchanged_around_bytes s t (w2n base) n.
Proof.
intros C D N Fit Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D,N in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>refine(copied_range st mid base n rv _ _ Fit Room R) end.
all:unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Fixpoint digest_store_check (p:prog 64):bool:=match p with
|panLang.Store a (panLang.Load One _)=>match fixed_offset(strlit "out")a with Some k=>k<=?24|_=>false end
|Seq a b=>digest_store_check a && digest_store_check b
|_=>false end.
Lemma digest_store_sound {F} p:digest_store_check p=true ->forall(s t:state 64 F) out,
has_word s(strlit "out")out -> w2n out+32<=dimword 64 ->evaluate(p,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t (w2n out) 32.
Proof.
induction p;cbn [digest_store_check];intro Ch;try discriminate Ch;intros s t out D Fit E.
- destruct e0;try discriminate Ch;destruct s0;try discriminate Ch.
destruct(fixed_offset _ _) as [off|] eqn:A;[|discriminate Ch];apply N.leb_le in Ch.
destruct(stored_value _ _ _ _ E) as (v & V);destruct(scalar_load_word _ _ _ V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (fixed_address _ _ _ _ _ A D) V E) as (_ & _ & Keep).
split;[exact(proj1(store_keeps_bindings _ _ _ _ E))|intros a Outside;apply Keep;intro Eq;subst a;rewrite frame_slot_offset in Outside by lia;lia].
- apply andb_true_iff in Ch as (Left & Right);destruct(seq_done _ _ _ _ E) as (u & Part & Tail).
destruct(IHp1 Left _ _ _ D Fit Part) as (Lu & A).
destruct(IHp2 Right _ _ out ltac:(unfold has_word;rewrite Lu;exact D) Fit Tail) as (Lt & B).
split;[congruence|intros a Outside;rewrite(B a Outside);exact(A a Outside)].
Qed.
Definition digest_write:=match hash_tail with Seq _ (Seq _ (Seq _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition digest_aligned:=match digest_write with If _ a _=>a|_=>panLang.Skip end.
Example digest_store_sites:digest_store_check digest_aligned=true.
Proof. vm_compute;reflexivity. Qed.
Theorem digest_write_frame {F} (s t:state 64 F) out:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(digest_write,s)=(None,t) ->forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n out)32) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C D Room E;apply frame_byte_range.
change(evaluate(If (match digest_write with If g _ _=>g|_=>panLang.Const(n2w 0) end) digest_aligned
(discard "memcpy"[local_arg "out";local_arg "stp";panLang.Const(n2w 32)]),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[exact(proj2(digest_store_sound _ digest_store_sites s t out D Room E))|].
apply(copy_call_range _ _ (local_arg "out")(local_arg "stp")(panLang.Const(n2w 32)) out 32 C D eq_refl ltac:(vm_compute;reflexivity) Room E).
Qed.
End Qz414.

Module Qz415.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz38b Qz55.
Import Qz396 Qz397.
Import Qz398 Qz3a7 Qz1c5.
Import Qz395.
Import Qz19 Qz1c Qz2d2 Qz3a8 Qz93.
Import Qz9 Qz1c6 Qz7.
Import Qz94 Qz39a.
Fixpoint ends_in_return (p:prog 64):bool:=match p with panLang.Return _=>true|Seq _ b=>ends_in_return b|_=>false end.
Lemma return_never_normal {F} p:ends_in_return p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intros Q st t E;try discriminate Q.
- destruct(seq_done _ _ _ _ E) as (u & _ & Tail);exact(IHp2 Q u t Tail).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma guarded_returns {F} (s t:state 64 F) g early later val:
ends_in_return early=true ->evaluate(Seq(If g early panLang.Skip)later,s)=(Some(panSem.Return val),t) ->
exists w,eval s g=Some(ValWord w) /\
(if bool_decide(w=n2w 0) then evaluate(later,s) else evaluate(early,s))=(Some(panSem.Return val),t).
Proof.
intros Ends Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;
cbn [evaluate_body] in Run;destruct(eval s g) as [[[w]| |]|] eqn:G;try discriminate Run.
exists w;split;[reflexivity|];destruct(bool_decide(w=n2w 0));cbn [negb] in Run.
- rewrite(evaluate_eqn panLang.Skip) in Run;exact Run.
- destruct(evaluate(early,s)) as [[r|] u] eqn:A;[exact Run|exfalso;exact(return_never_normal _ Ends s u A)].
Qed.
Definition reference_word (tag len:word 64):word 64:=
if bool_decide(tag=n2w 0) then n2w 33 else if (len<+n2w 32)%w then len else n2w 33.
Definition ref_model (child tag len:word 64):word 64:=if bool_decide(child=n2w 0) then n2w 1 else reference_word tag len.
Lemma zero_guard_local {F} (s:state 64 F) key a w:
has_word s key a ->eval s(Cmp Equal(Var Local key)(panLang.Const(n2w 0)))=Some(ValWord w) ->
bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros A;cbn [eval];rewrite A;cbn [ValWord word_cmp];destruct(bool_decide(a=n2w 0));intros [= <-];reflexivity.
Qed.
Lemma zero_guard_field {F} (s:state 64 F) key base off a w:
has_word s key base ->memory s(base+n2w off)%w=panSem.Word a ->
eval s(Cmp Equal(panLang.Load One(increment key(n2w off)))(panLang.Const(n2w 0)))=Some(ValWord w) ->
bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros Base Cell G;change(match eval s(panLang.Load One(increment key(n2w off))) with
|Some(Val(Word x))=>Some(ValWord(if word_cmp Equal x(n2w 0) then n2w 1 else n2w 0))|_=>None end=Some(ValWord w)) in G.
destruct(eval s(panLang.Load One(increment key(n2w off)))) as [[[v]| |]|] eqn:Read;try discriminate G.
rewrite(finish_field_word s key base off a v Base Cell Read) in G;cbn [word_cmp] in G;destruct(bool_decide(a=n2w 0));injection G as <-;reflexivity.
Qed.

Ltac reference_prefix C Child Tag Run Rest :=
let w1 := fresh "w1" in let G1 := fresh "G1" in let R1 := fresh "R1" in let w2 := fresh "w2" in let G2 := fresh "G2" in let R2 := fresh "R2" in let Tag0 := fresh "Tag0" in let mid := fresh "mid" in let Guard := fresh "Guard" in
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,?st)=_ =>
destruct(guarded_returns st _ g p q _ eq_refl Run) as (w1 & G1 & R1) end;
rewrite(zero_guard_local _ _ _ _ Child G1) in R1;
unfold ref_model;
lazymatch type of Child with has_word _ _ ?c=>destruct(bool_decide(c=n2w 0)) eqn:IsZero end;
[lazymatch type of R1 with context[evaluate(?p,_)]=>let E:=fresh in
pose proof R1 as E;cbn [negb] in E;lazymatch type of E with evaluate(?a,_)=_=>exact(returns_literal_sound(n2w 1) a eq_refl _ _ _ E) end end|];
cbn [negb] in R1;
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,?st)=_ =>
destruct(guarded_returns st _ g p q _ eq_refl R1) as (w2 & G2 & R2) end;
lazymatch type of Tag with memory ?st ?c=panSem.Word ?tag =>
assert(Tag0:memory st(c+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag);
rewrite(zero_guard_field st _ c 0 tag w2 Child Tag0 G2) in R2;
unfold reference_word;destruct(bool_decide(tag=n2w 0)) eqn:IsHash end;
cbn [negb] in R2;
[lazymatch type of R2 with evaluate(?p,_)=_=>exact(returns_literal_sound(n2w 33) p eq_refl _ _ _ R2) end|];
lazymatch type of R2 with evaluate(Seq ?p ?q,?st)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end;
apply mpt_fail_guard in Guard;[subst mid|exact C].
Theorem measured_reference_model {F} (s t:state 64 F) child tag len ret:code s=guest_table ->
has_word s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
evaluate(function_body guestFn_node_ref_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(ref_model child tag len).
Proof.
intros Code Child Tag Len Run;cbv [function_body guestFn_node_ref_len body] in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (v & last & Read & Check & _).
destruct(scalar_load_word _ _ _ Read) as (w & ->);pose proof(finish_field_word s _ child 16 len w Child Len Read) as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Check) as (result & G & Out) end.
assert(W:has_word entry(strlit "rl")len) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval] in G;rewrite W in G;cbn [ValWord word_cmp] in G;destruct((len<+n2w 32)%w);injection G as <-.
- change(evaluate(panLang.Return(Var Local(strlit "rl")),entry)=(Some(panSem.Return ret),last)) in Out.
apply returned_expression in Out;change(FLOOKUP(locals entry)(strlit "rl")=Some ret) in Out;rewrite W in Out;now injection Out.
- change(evaluate(panLang.Return(panLang.Const(n2w 33)),entry)=(Some(panSem.Return ret),last)) in Out;apply returned_expression in Out;now injection Out.
Qed.

Theorem written_reference_model {F} (s t:state 64 F) child tag len ret:code s=guest_table ->
has_word s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->ret=ValWord(ref_model child tag len).
Proof.
intros Code Child Tag Len Run;cbv [function_body guestFn_node_write_ref body] in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (ptr & after & _ & Next & _).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Check & _).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ptr:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (w & ->);pose proof(finish_field_word saved _ child 16 len w Ptr Len Read) as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Check) as (result & G & Out) end.
assert(W:has_word entry(strlit "rl")len) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval] in G;rewrite W in G;cbn [ValWord word_cmp] in G;destruct((len<+n2w 32)%w);injection G as <-.
- cbn [bool_decide] in Out || idtac.
lazymatch type of Out with context[evaluate(Seq ?p (panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p (panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last)) in Out;
destruct(returning_sequence p _ _ _ _ eq_refl Out) as (u & Copy & Ret);
pose proof(framed_sound(strlit "rl") p eq_refl _ _ _ Copy I) as Kept end.
apply returned_expression in Ret;change(FLOOKUP(locals u)(strlit "rl")=Some ret) in Ret;rewrite Kept,W in Ret;now injection Ret.
- lazymatch type of Out with context[evaluate(DecCall ?k ?sh ?f ?es ?p,_)] =>
change(evaluate(DecCall k sh f es p,entry)=(Some(panSem.Return ret),last)) in Out end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Out) as (args & pc & ls & sh & h & u1 & u2 & _ & _ & _ & Tail & _).
lazymatch type of Tail with evaluate(?p,_)=_=>exact(returns_literal_sound(n2w 33)p eq_refl _ _ _ Tail) end.
Qed.
End Qz415.

Module Qz416.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413 Qzfd Qz9d Qz170 Qz1c5.
Import Qz414 Qz1bf Qz1c1 Qz1c0 ProtectedGlobal Qz2b5 Qz9c Qz8c Qz51 Qz4a.
Import alignment.
Definition hash_permissions frame (st pad out:word64) :=
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\
disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
disjoint_cells(cells frame)(overlaps_bytes(w2n out)32).
Lemma lane_separation frame st:
w2n st+200<=dimword 64 -> disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->
disjoint_cells(cells frame)(keccak_lanes st).
Proof.
intros Room D a H (off & In & ->);apply(D _ H);unfold keccak_lane_offsets in In;apply in_map_iff in In as (i & <- & Inside).
apply in_seq in Inside;unfold overlaps_bytes;rewrite frame_slot_offset by lia;lia.
Qed.
Definition byte_tag e v:=panLang.StoreByte e v:prog 64.
Lemma tag_frame {F} (s t:state 64 F) e v addr (pad:word64):
eval s e=Some(ValWord addr) ->w2n pad<=w2n addr<w2n pad+136 ->evaluate(byte_tag e v,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
holds frame(memory s) ->holds frame(memory t).
Proof. intros A Bound E;destruct(byte_write_range _ _ _ _ _ _ _ A Bound E) as (L & G & W);split;[exact L|split;[exact G|apply frame_byte_range,W]]. Qed.
Definition tag1_addr:exp 64:=Op Add [hash_pad;local_arg "rem"].
Definition tag2_addr:exp 64:=Op Add [hash_pad;panLang.Const(n2w 135)].
Definition tag2_value:exp 64:=Op Or[LoadByte tag2_addr;panLang.Const(n2w 128)].
Definition last_absorb:=discard "keccak_absorb_block"[local_arg "stp";hash_pad].
Definition finalize_digest:=Seq digest_write(panLang.Return(panLang.Const(n2w 0))).
Theorem padded_tags_frame {F} (s t:state 64 F) st pad out rem ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "rem")(n2w rem) ->
rem<136 ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_tail,s)=(Some(panSem.Return ret),t) ->forall frame,hash_permissions frame st pad out ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Rs Rp Ro E frame (Fs & Fp & Fo) Own.
set(tag1:=byte_tag tag1_addr(panLang.Const(n2w 1)));set(tag2:=byte_tag tag2_addr tag2_value).
change(evaluate(Seq tag1(Seq tag2(Seq last_absorb finalize_digest)),s)=(Some(panSem.Return ret),t)) in E.
destruct(seq_return_after tag1 _ s t ret (fun a b v R=>byte_assign_exit tag1 eq_refl a b _ R) E) as (u & T1 & Rest).
assert(A:eval s tag1_addr=Some(ValWord(pad+n2w rem)%w)).
{ unfold tag1_addr,hash_pad,local_arg;cbn [eval extra.OPT_MMAP];rewrite Pad,Rem;change(Some(ValWord(pad+(n2w rem+n2w 0))%w)=Some(ValWord(pad+n2w rem)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(tag_frame _ _ _ _ _ pad A ltac:(rewrite frame_slot_offset by lia;lia) T1) as (Lu & Gu & Keep1).
destruct(seq_return_after tag2 _ u t ret (fun a b v R=>byte_assign_exit tag2 eq_refl a b _ R) Rest) as (z & T2 & Tail).
assert(Pu:FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad)) by (rewrite Gu;exact Pad).
pose proof(gas_address_eval u _ _ 135 Pu) as Addr.
destruct(tag_frame _ _ _ _ _ pad Addr ltac:(rewrite frame_slot_offset by lia;lia) T2) as (Lz & Gz & Keep2).
destruct(returning_sequence last_absorb finalize_digest z t ret eq_refl Tail) as (v & Abs & End).
assert(Cz:code z=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ T2),(evaluate_code_invariant _ _ _ _ T1);exact C).
assert(Sz:eval z(local_arg "stp")=Some(ValWord st)) by (cbn [eval local_arg];rewrite Lz,Lu;exact St).
pose proof(sponge_call_frame z v (local_arg "stp") hash_pad st Cz Sz Abs frame (lane_separation frame st Rs Fs)
(Keep2 frame Fp (Keep1 frame Fp Own))) as Final.
destruct(returning_sequence digest_write _ v t ret eq_refl End) as (last & W & Ret).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;destruct(_<=?_) in Ret;[injection Ret as _ <-|discriminate Ret].
refine(digest_write_frame v last out (eq_trans(evaluate_code_invariant _ _ _ _ Abs) Cz) _ Ro W frame Fo Final).
unfold has_word;rewrite(discard_call_locals _ _ _ _ Abs),Lz,Lu;exact Out.
Qed.
End Qz416.

Module Qz417.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413 Qzfd Qz9d Qz170 Qz1c5.
Import Qz414 Qz1bf Qz1c1 Qz1c0 ProtectedGlobal Qz2b5 Qz9c Qz8c Qz51 Qz4a.
Import alignment.
Import Qz416 Qz67.
Lemma clear_call_range {F} (s t:state 64 F) dst size (base:word64) :
code s=guest_table ->eval s dst=Some(ValWord base) ->
size+32<dimword 64 ->chunk_end (chunk_end 0 size 32) size 8=size ->
aligned 3 base ->w2n base+size<=dimword 64 ->
evaluate(discard "memzero"[dst;panLang.Const(n2w size)],s)=(None,t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n base) size.
Proof.
intros C D Fit End Al Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite D in Args;injection Args as <-.
destruct(clear_word_call s mid size base pc ls sh rv Fit End C L Al Room R) as (G & W).
split;[exact G|intros a Sep;apply W;unfold outside_allocation;lia].
Qed.
Theorem padded_buffer_frame {F} (s t:state 64 F) st pad out rem ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "rem")(n2w rem) ->
rem<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Seq pad_clear(Seq copy_remainder hash_tail),s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Al Rs Rp Ro E frame P Own.
destruct(returning_sequence pad_clear _ s t ret eq_refl E) as (u & Clear & Rest).
destruct(returning_sequence copy_remainder _ u t ret eq_refl Rest) as (v & Copy & Tail).
destruct(clear_call_range s u hash_pad 136 pad C Pad eq_refl eq_refl Al Rp Clear) as (Gu & Wu).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
pose proof(discard_call_locals _ _ _ _ Copy) as Lv.
assert(Cu:code u=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ Clear);exact C).
assert(Pu:eval u hash_pad=Some(ValWord pad)) by (cbn [hash_pad eval];rewrite Gu;exact Pad).
assert(Ru:eval u(local_arg "rem")=Some(ValWord(n2w rem))) by (cbn [local_arg eval];rewrite Lu;exact Rem).
pose proof(Qz414.copy_call_range u v _ _ _ pad rem Cu Pu Ru ltac:(change(rem+32<18446744073709551616);lia) ltac:(lia) Copy) as Wv.
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 4) copy_remainder eq_refl u v None Cu Copy) as Gv.
apply(padded_tags_frame v t st pad out rem ret);try assumption.
- rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu.
- rewrite Gv,Gu;exact Pad.
- unfold has_word;rewrite Lv,Lu;exact St.
- unfold has_word;rewrite Lv,Lu;exact Out.
- unfold has_word;rewrite Lv,Lu;exact Rem.
- apply(frame_byte_range u v _ _ Wv);[intros a H [A B];apply(proj1(proj2 P) a H);unfold overlaps_bytes;lia|].
exact(frame_byte_range s u _ _ Wu frame (proj1(proj2 P)) Own).
Qed.
End Qz417.

Module Qz418.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413 Qzfd Qz9d Qz170 Qz1c5.
Import Qz414 Qz1bf Qz1c1 Qz1c0 ProtectedGlobal Qz2b5 Qz9c Qz8c Qz51 Qz4a.
Import alignment.
Import Qz416 Qz67.
Import Qz417 Qz5.
Lemma hash_remainder_frame {F} (s t:state 64 F) st pad out n i ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
i<=n ->n<dimword 64 ->n-i<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(remainder_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw I Le Fit Small Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval extra.OPT_MMAP local_arg] in V;rewrite Nw,I in V.
change(Some(ValWord(n2w n-n2w i)%w)=Some value) in V;injection V as <-.
assert(D:(n2w n-n2w i:word64)%w=n2w(n-i)).
{ rewrite <- (n2w_w2n (n2w n-n2w i:word64)%w) at 1.
rewrite word_sub_w2n;[|apply WORD_LS];rewrite !w2n_n2w,!N.mod_small by lia;auto. }
rewrite D in Body;refine(padded_buffer_frame (set_var (strlit "rem")(ValWord(n2w(n-i))) s) last st pad out (n-i) ret C Pad _ _ _ Small Al Rs Rp Ro Body frame P Own).
all:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;first [exact St|exact Out|reflexivity].
Qed.
Lemma indexed_hash_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n+136<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_index_scope,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
set(entry:=set_var (strlit "i")(ValWord(n2w 0)) s) in *.
destruct(seq_return_after full_block_loop remainder_body entry last ret (fun a b v R=>ordinary_or_raise_sound full_block_loop eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(S:has_word entry(strlit "stp")st) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(complete_sponge_blocks entry u st n 0 C Ns Z S ltac:(lia) Fit Loop) as (blocks & Idx & Le & Small & Other & W).
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 6) full_block_loop eq_refl entry u None C Loop) as Gu.
refine(hash_remainder_frame u last st pad out n _ ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop) C) (eq_trans Gu Pad) _ _ _ Idx Le ltac:(lia) Small Al Rs Rp Ro Tail frame P _).
- unfold has_word;rewrite Other by discriminate;exact S.
- unfold has_word;rewrite Other by discriminate;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Other by discriminate;exact Ns.
- exact(W frame (lane_separation frame st Rs (proj1 P)) Own).
Qed.
Theorem keccak256_preserves_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with (Dec (strlit "stp") One (Var Global (strlit "keccak_st")) (Seq keccak_state_clear hash_index_scope)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval] in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s) in *.
destruct(returning_sequence keccak_state_clear _ entry last ret eq_refl Body) as (u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st)) by (unfold entry;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_call_range entry u (local_arg "stp") 200 st C S eq_refl eq_refl As Rs Clear) as (Gu & W).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
refine(indexed_hash_frame u last st pad out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) _ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold has_word;rewrite Lu;exact S.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(frame_byte_range entry u _ _ W frame (proj1 P) Own).
Qed.
End Qz418.

Module Qz419.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz378 Qz4f Qz63 Qz9f Qz197 Qz5 Qz18 Qz1 Qze0 Qz81 Qz3 Qz55 Qz8f Qz1c6 Qze7 Qze3 Qzf7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition marked_buffer key size (tail:prog 64) :=
DecCall(strlit "mark") One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[Const(n2w size)]tail).




Import Qz1c7 Qz9c Qz9d Qza1 Qz4a.
Definition recovery_routine:=function_body guestFn_recover_sender_with_chain_id.
Definition public_key_routine:=function_body guestFn_recover_transaction_public_key.
Definition recovery_after_tag:=match recovery_routine with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition tagged_public_key:=Seq(StoreByte(loc "pk")(Const(n2w 4))) recovery_after_tag.
Definition public_key_hash_tail:=match public_key_routine with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qz419.

Module Qz41a.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6 Qz3 Qz1 Qz5 Qz4f Qz67 Qze0 Qz86.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition allocate_global_bytes key size:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w size)].
Lemma allocate_global_layout {F} (s t:state 64 F) key size hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->size<dimword 64 ->evaluate(allocate_global_bytes key size,s)=(None,t) ->
let next:=heap_next hp(n2w size) in
w2n hp+size<=w2n next /\w2n next<=w2n heap_limit /\aligned 3 next /\
globals t=(globals s |+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp).
Proof.
intros C Hp Hi Fit E;unfold allocate_global_bytes in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in E.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Bytes:has_word entry(strlit "n")(n2w size)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry z _ _ C Bytes B) as (base & At & Room & Lim & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
split;[exact Room|split;[exact Lim|split;[apply aligned_align|]]].
change ((globals z |+ (key,ValWord hp))=((globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size)))) |+ (key,ValWord hp)));rewrite G;reflexivity.
Qed.
Definition init_constants:=match function_body guestFn_keccak_init with Seq _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Definition keccak_scratch_layout {F} (s:state 64 F) (st pad frontier:word 64):=
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=w2n pad /\w2n pad+136<=w2n frontier.
Theorem keccak_init_layout {F} (s t:state 64 F) hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->evaluate(function_body guestFn_keccak_init,s)=(Some(panSem.Return ret),t) ->
let st:=heap_next hp(n2w 192) in let pad:=heap_next st(n2w 200) in let frontier:=heap_next pad(n2w 136) in
keccak_scratch_layout t st pad frontier /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\w2n hp+192<=w2n st.
Proof.
intros C Hp Hi E st pad frontier.
change(evaluate(Seq(allocate_global_bytes(strlit "keccak_rc")192)(Seq(allocate_global_bytes(strlit "keccak_st")200)
(Seq(allocate_global_bytes(strlit "keccak_pad")136)init_constants)),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_rc")192) _ s t ret eq_refl E) as (a & Rc & E1).
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_st")200) _ a t ret eq_refl E1) as (b & State & E2).
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_pad")136) _ b t ret eq_refl E2) as (c & Pad & End).
destruct(allocate_global_layout s a _ 192 hp C Hp Hi eq_refl Rc) as (R1 & Hi1 & Al1 & G1).
assert(Ca:code a=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Rc) C).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord st)) by (rewrite G1,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout a b _ 200 st Ca Ha Hi1 eq_refl State) as (R2 & Hi2 & Al2 & G2).
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ State) Ca).
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord pad)) by (rewrite G2,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b c _ 136 pad Cb Hb Hi2 eq_refl Pad) as (R3 & Hi3 & Al3 & G3).
assert(Cc:code c=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pad) Cb).
assert(G:globals t=globals c).
{ eapply(globals_check_sound (fun _=>false) _ init_constants eq_refl c t _ Cc End).
Unshelve. intros f H;discriminate H. }
unfold keccak_scratch_layout;rewrite G,G3,G2,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End Qz41a.

Module Qz41b.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413 Qzfd Qz9d Qz170 Qz1c5.
Import Qz414 Qz1bf Qz1c1 Qz1c0 ProtectedGlobal Qz2b5 Qz9c Qz8c Qz51 Qz4a.
Import alignment.
Import Qz416 Qz67.
Import Qz417 Qz5.
Import Qz418 Qz419 Qz38f Qz197 Qz389 Qz173 Qz38c Qz38d Qz378 Qz4f Qz9f Qz16a.
Lemma keccak_call_preserves_frame {F} (s t:state 64 F) src len dst st pad out n:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Out,Nw in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(keccak256_preserves_frame entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own) end.
all:unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition address_hash:=discard "keccak256"[Op Add[local_arg "pubkey65";panLang.Const(n2w 1)];panLang.Const(n2w 64);local_arg "h"].
Definition address_copy:=discard "memcpy"[local_arg "out20";Op Add[local_arg "h";panLang.Const(n2w 12)];panLang.Const(n2w 20)].
Definition address_release:=discard "heap_release"[local_arg "mark"].
Definition address_finish:=Seq address_hash(Seq address_copy(Seq address_release(panLang.Return(panLang.Const(n2w 0))))).


Theorem sender_address_preserves_frame {F} (s t:state 64 F) hp out st pad ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out20")out ->w2n hp<=w2n heap_limit ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+20<=dimword 64 ->
evaluate(function_body guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp St Pad Out Hi As Ap Rs Rp Ro E frame P D Own.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w 32)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem1 & Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
lazymatch type of E1 with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Ch:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
assert(H:has_word entry(strlit "h")hp) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Room32:w2n hp+32<=dimword 64) by (specialize(Room Hi);change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room;pose proof(w2n_lt(heap_next hp(n2w 32)));lia).
change(evaluate(address_finish,entry)=(Some(panSem.Return ret),t1)) in E1.
destruct(returning_sequence address_hash _ entry t1 ret eq_refl E1) as (u & Hash & E2).
assert(Sg:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st)) by (change(globals entry) with (globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact St).
assert(Pg:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad)) by (change(globals entry) with (globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact Pad).
assert(Own1:holds frame(memory entry)) by (change(memory entry) with (memory z1);rewrite Mem1;exact Own).
pose proof(keccak_call_preserves_frame entry u (Op Add[local_arg "pubkey65";panLang.Const(n2w 1)]) (panLang.Const(n2w 64)) (local_arg "h") st pad hp 64 Ch Sg Pg H eq_refl eq_refl As Ap Rs Rp Room32 Hash frame P Own1) as Hu.
destruct(returning_sequence address_copy _ u t1 ret eq_refl E2) as (v & Copy & E3).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Ch).
assert(Ou:has_word u(strlit "out20")out) by (unfold has_word;rewrite(discard_call_locals _ _ _ _ Hash);unfold entry,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
pose proof(Qz414.copy_call_range u v (local_arg "out20") (Op Add[local_arg "h";panLang.Const(n2w 12)]) (panLang.Const(n2w 20)) out 20 Cu Ou eq_refl eq_refl Ro Copy) as W.
pose proof(frame_byte_range u v _ _ W frame D Hu) as Hv.
destruct(returning_sequence address_release _ v t1 ret eq_refl E3) as (z & Release & End).
destruct(ordinary_call_exit _ _ _ _ _ Release Logic.I) as (vs & pc & ls & sh & rv & last & Args & L & Run & _ & ->).
assert(Cv:code v=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy) Cu).
assert(Saved:has_word v(strlit "mark")hp) by (unfold has_word;rewrite(discard_call_locals _ _ _ _ Copy),(discard_call_locals _ _ _ _ Hash);unfold entry,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn [extra.OPT_MMAP eval local_arg] in Args;rewrite Saved in Args;injection Args as <-.
unfold lookup_code in L;rewrite Cv,heap_release_entry in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(rel:=a) in * end.
assert(Arg:has_word rel(strlit "m")hp) by (unfold rel,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(release_heap_state rel last hp rv Arg Run) as (_ & Mem).
destruct(encoding_return (set_locals(locals v)last) t1 (panLang.Const(n2w 0)) (n2w 0) ret eq_refl End) as (-> & ->).
change(holds frame(memory last));rewrite Mem;exact Hv.
Qed.

Import Qz41a.
Corollary sender_address_preserves_allocated_frame {F} (s t:state 64 F) hp out st pad frontier ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "out20")out ->
w2n hp<=w2n heap_limit ->w2n out+20<=dimword 64 ->
evaluate(function_body guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp (St & Pad & As & Ap & Left & Right) Out Hi Fit E frame Above Below D Own.
pose proof(w2n_lt frontier) as Bound.
refine(sender_address_preserves_frame s t hp out st pad ret C Hp St Pad Out Hi As Ap ltac:(lia) ltac:(lia) Fit E frame _ D Own).
unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];
specialize(Above a Cell);specialize(Below a Cell);lia.
Qed.
End Qz41b.

Module Qz41c.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz415 Qz414 Qz7.
Import Qz41b Qz416 Qz378.
Definition cached_hash_tail:=match function_body guestFn_node_hash_cached with
|Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem hash_cache_published {F} (s t:state 64 F) node dst st pad n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(leaf_field 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(cached_hash_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst /\memory t(node+n2w 24)%w=panSem.Word dst /\
forall frame,hash_permissions frame st pad dst ->~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Node Dst Len Fit As Ap Rs Rp Ro E.
lazymatch type of E with evaluate(?body,_)=_=>unfold cached_hash_tail in E end.
lazymatch type of E with evaluate(_,?src)=_=>change(evaluate(Seq(discard "keccak256"[leaf_field 8;leaf_field 16;Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),src)=(Some(panSem.Return ret),t)) in E end.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E) as (u & Hash & Tail);
pose proof(framed_sound (strlit "node") p eq_refl s u _ Hash Logic.I) as LN;
pose proof(framed_sound (strlit "h") p eq_refl s u _ Hash Logic.I) as LD end.
destruct(return_after_store _ _ _ _ _ _ Tail) as (v & Store & Done).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite LN;exact Node).
assert(Du:has_word u(strlit "h")dst) by(unfold has_word;rewrite LD;exact Dst).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store) as (_ & W & Away).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store)) as Lv.
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst)) by(cbn [eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done) as [-> ->].
split;[reflexivity|split;[exact W|]].
intros frame Perm Sep Own;apply(holds_local frame(memory u));[intros a Ha;apply Away;intro Eq;subst a;contradiction|].
exact(keccak_call_preserves_frame s u (leaf_field 8)(leaf_field 16)(Var Local(strlit "h")) st pad dst n C St Pad Dst Len Fit As Ap Rs Rp Ro Hash frame Perm Own).
Qed.
End Qz41c.

Module Qz41d.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz414 Qz7.
Import Qz41b Qz416 Qz378.
Import Qz2ef Qz41c Qz415 Qz94 Qz39a.
Theorem cached_hash_frame {F} (s t:state 64 F) node hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
has_word s(strlit "node")node ->eval s(leaf_field 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->
evaluate(function_body guestFn_node_hash_cached,s)=(Some(panSem.Return ret),t) ->
exists hash,ret=ValWord hash /\forall frame,(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) ->
~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Node Len Size Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
destruct(scalar_load_word _ _ _ Read) as (cached & ->).
lazymatch type of Body with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry last g early later ret eq_refl Body) as (w & G & More) end.
assert(K:has_word entry(strlit "cached")cached) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval] in G;rewrite K in G;cbn [ValWord asm.word_cmp] in G;destruct(bool_decide(cached=n2w 0)) eqn:Z;injection G as <-.
- lazymatch type of More with context[evaluate(Seq ?guard (DecCall ?key ?sh ?fn ?args ?tail),_)] =>
change(evaluate(Seq guard (DecCall key sh fn args tail),entry)=(Some(panSem.Return ret),last)) in More;
destruct(seq_return_after guard _ _ _ _ (fun a b v R=>ordinary_or_raise_sound guard eq_refl a b (Some(panSem.Return v)) R) More) as (mid & Test & AllocBody) end.
apply mpt_fail_guard in Test;[subst mid|exact(proj1 Map)].
destruct(returned_bind_state _ _ _ _ _ _ _ _ AllocBody) as (vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt))) in L;rewrite(proj1 Map) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc)) as Dz.
apply(heap_alloc_return _ _ (n2w 32) _) in Alloc;[|exact(proj1 Map)|exact A].
destruct Alloc as (p & Gp & Room & Lim & -> & Mem & Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in Gp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(out:=st) in Tail end.
assert(Keys:has_word out(strlit "node")node /\has_word out(strlit "h")hp).
{ unfold out,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Ost:FLOOKUP(globals out)(strlit "keccak_st")=Some(ValWord st)) by(change(globals out) with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact St).
assert(Opad:FLOOKUP(globals out)(strlit "keccak_pad")=Some(ValWord pad)) by(change(globals out) with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact Pad).
assert(LenOut:eval out(leaf_field 16)=Some(ValWord(n2w n))).
{ rewrite(leaf_field_frame s out node 16 Node (proj1 Keys) Dz);[exact Len|exact(f_equal(fun m=>m(node+n2w 16)%w)Mem)]. }
destruct(hash_cache_published out fin node hp st pad n ret (eq_trans Cz(proj1 Map)) Ost Opad (proj1 Keys)(proj2 Keys)
LenOut Size As Ap Rs Rp ltac:(pose proof(w2n_lt heap_limit);lia) Tail) as (-> & W & Keep).
exists hp;split;[reflexivity|];intros frame Perm Sep Own;apply(Keep frame (Perm ltac:(lia)) Sep).
change(holds frame(memory z));rewrite Mem;exact Own.
- change(evaluate(panLang.Return(Var Local(strlit "cached")),entry)=(Some(panSem.Return ret),last)) in More.
destruct(encoding_return entry last (Var Local(strlit "cached")) cached ret K More) as [-> ->].
exists cached;split;[reflexivity|intros;assumption].
Qed.
End Qz41d.

Module Qz41e.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz415 Qz414 Qz7.
Definition hash_reference_output (src:exp 64):prog 64:=
Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 160)))
(Seq(discard "memcpy"[increment(strlit "dst")(n2w 1);src;panLang.Const(n2w 32)])(panLang.Return(panLang.Const(n2w 33)))).
Theorem digest_reference_footprint {F} (s t:state 64 F) dst src ret:
code s=guest_table ->has_word s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
evaluate(hash_reference_output src,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\unchanged_around_bytes s t (w2n dst) 33.
Proof.
intros C Dst Room Run;unfold hash_reference_output in Run;
destruct(after_byte_store _ _ _ _ _ _ Run) as (u & Lead & Tail).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Tail) as (v & Copy & Ret) end.
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) 1 Dst ltac:(lia) Lead) as (Loc & _ & Frame).
assert(Du:has_word u(strlit "dst")dst) by(unfold has_word;rewrite Loc;exact Dst).
assert(Offset:w2n(dst+n2w 1)%w=w2n dst+1) by(apply frame_slot_offset;lia).
pose proof(Qz414.copy_call_range u v (increment(strlit "dst")(n2w 1)) src (panLang.Const(n2w 32)) (dst+n2w 1)%w 32 (eq_trans(evaluate_code_invariant _ _ _ _ Lead) C)
(increment_eval _ _ _ _ Du) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Offset;lia) Copy) as Bytes.
destruct(encoding_return v t (panLang.Const(n2w 33)) (n2w 33) ret eq_refl Ret) as [-> ->];split;[reflexivity|].
intros a Away;change(memory v a=memory s a);rewrite Bytes by(rewrite Offset;lia);apply Frame;lia.
Qed.
Theorem empty_reference_footprint {F} (s t:state 64 F) dst ret:
has_word s(strlit "child")(n2w 0) ->has_word s(strlit "dst")dst ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 1) /\unchanged_around_bytes s t (w2n dst) 1.
Proof.
intros Child Dst Run;cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q ret eq_refl Run) as (w & G & Out) end.
rewrite(zero_guard_local _ _ _ _ Child G) in Out;cbn [bool_decide negb] in Out.
change(evaluate(Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 128)))(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t)) in Out.
destruct(after_byte_store _ _ _ _ _ _ Out) as (u & Store & Done).
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) 1 Dst ltac:(lia) Store) as (_ & _ & Frame).
destruct(encoding_return u t (panLang.Const(n2w 1)) (n2w 1) ret eq_refl Done) as [-> ->];split;[reflexivity|exact Frame].
Qed.
End Qz41e.

Module Qz41f.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz415 Qz414 Qz7.
Import Qz94 Qz41e Qz39a Qz394 Qz2d2.
Theorem simple_reference_frame {F} (s t:state 64 F) child tag len dst ret:code s=guest_table ->
has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true ->w2n dst+33<=dimword 64 ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(ref_model child tag len) /\unchanged_around_bytes s t (w2n dst)(w2n(ref_model child tag len)).
Proof.
intros C Child Dst Tag Len Small Room Run;split;[exact(written_reference_model s t child tag len ret C Child Tag Len Run)|].
unfold ref_model;destruct(bool_decide(child=n2w 0)) eqn:Z.
- apply bool_decide_spec in Z;subst child;exact(proj2(empty_reference_footprint s t dst ret Child Dst Run)).
- cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl Run) as (w1 & G1 & R1) end.
rewrite(zero_guard_local _ _ _ _ Child G1),Z in R1;cbn [negb] in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl R1) as (w2 & G2 & R2) end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(zero_guard_field s _ child 0 tag w2 Child Tag0 G2) in R2.
unfold reference_word;destruct(bool_decide(tag=n2w 0)) eqn:Hash;cbn [negb] in R2.
+ exact(proj2(digest_reference_footprint s t dst (panLang.Load One(increment(strlit "child")(n2w 24))) ret C Dst Room R2)).
+ destruct Small as [Eq|[Eq|Inline]];[subst child;discriminate Z|subst tag;discriminate Hash|rewrite Inline].
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end.
apply mpt_fail_guard in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ch:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (got & ->);pose proof(finish_field_word saved _ child 16 len got Ch Len Read) as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Choice) as (w & G & Out) end.
assert(Keys:has_word entry(strlit "rl")len /\has_word entry(strlit "dst")dst).
{ unfold entry,saved,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
cbn [eval] in G;rewrite(proj1 Keys) in G;cbn [ValWord asm.word_cmp] in G;rewrite Inline in G;injection G as <-.
lazymatch type of Out with context[evaluate(Seq ?p (panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p (panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last)) in Out;
destruct(returning_sequence p _ _ _ _ eq_refl Out) as (z & Copy & Ret) end.
assert(L:eval entry(Var Local(strlit "rl"))=Some(ValWord(n2w(w2n len)))) by (rewrite n2w_w2n;exact(proj1 Keys)).
apply WORD_LO in Inline;change(w2n len<32) in Inline.
pose proof(Qz414.copy_call_range entry z (Var Local(strlit "dst")) (Var Local(strlit "rp")) (Var Local(strlit "rl")) dst (w2n len)
C (proj2 Keys) L ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy) as Range.
rewrite evaluate_eqn in Ret;cbn [evaluate_body] in Ret;destruct(eval z _) as [rv|];[|discriminate];destruct(_<=?_) in Ret;[injection Ret as _ <-|discriminate].
exact Range.
Qed.
End Qz41f.
