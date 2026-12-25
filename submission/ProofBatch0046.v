From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0007 ProofBatch0010 ProofBatch0004 ProofBatch0036 ProofBatch0042 ProofBatch0041 ProofBatch0001 ProofBatch0038 ProofBatch0027 ProofBatch0029 ProofBatch0021 ProofBatch0014 ProofBatch0006 ProofBatch0013 ProofBatch0025 ProofBatch0011 ProofBatch0023 ProofBatch0012 ProofBatch0043 ProofBatch0024 ProofBatch0028 ProofBatch0005 ProofBatch0032 ProofBatch0037 ProofBatch0022 ProofBatch0039 ProofBatch0034 ProofBatch0040 ProofBatch0020 ProofBatch0015 ProofBatch0009 ProofBatch0016 ProofBatch0017 ProofBatch0019 ProofBatch0026 ProofBatch0044 ProofBatch0045 ProofBatch0033 ProofBatch0008 ProofBatch0031.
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
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.

Module Qz980.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz7c6 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz799 Qz798 Qzd.

Theorem outer_witness_allocation {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz1e.entry_call start outer_offset_site s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
heap_ptr_at s si ->has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate(outer_offset_site,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached Qz1e.entry_call start input_record_allocation u /\evaluate(input_record_allocation,u)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals u=globals s /\has_word u(strlit "p")p /\has_word u(strlit "o_npr")(n2w 16) /\
has_word u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit /\
has_word u(strlit "len")n /\w2n wit<=w2n n.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(returning_sequence outer_check outer_bindings s t ret eq_refl E) as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n]) by(cbn [extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(checked_slice_at_caller s a _ scratch (n2w 16) n 2 p limit C Args ltac:(lia) Check Room) as(wit & F0 & F1 & Bound).
assert(WitBound:w2n wit<=w2n n).
{ destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I)
as(vs & pc & ls & sh & val & z & A & Look & Call & _ & Z).
rewrite Args in A;injection A as <-.
unfold lookup_code in Look;rewrite C,offsets_lookup in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(installed_ssz_offset_range entry z scratch (n2w 16) n 2 1 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(value & Cell & _ & Hi).
pose proof(ssz_offsets_data entry z _ C Call)as Data.
change(memory s(scratch+n2w 8)%w=panSem.Word value)in Cell.
rewrite Z in F1;change(memory z(scratch+n2w 8)%w=panSem.Word wit)in F1.
rewrite(f_equal fst Data:memory z=memory s),Cell in F1;injection F1 as <-;exact Hi. }
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) outer_check eq_refl s a _ C Check) as Data.
assert(G:globals a=globals s) by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sc).
assert(Pa:has_word a(strlit "p")p) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "p") outer_check eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached Qz1e.entry_call start outer_bindings a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ Ra Run) as(v & last & Read & R1 & Run1 & M1).
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word a (Var Global(strlit "ssz_offs")) scratch w Sca Read) as First;rewrite F0 in First;injection First as <-.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 Run1) as(val & last2 & Read2 & R2 & Run2 & M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st) in * end.
destruct(scalar_load_word _ _ _ Read2) as(w & ->).
assert(Addr:eval b(offset_destination 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn [eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(read_cell_word b _ _ _ Addr Read2) as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w) in Second;rewrite F1 in Second;injection Second as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Pe:has_word en(strlit "p")p) by(unfold en,b;apply bind_other;[discriminate|apply bind_other;[discriminate|exact Pa]]).
assert(O:has_word en(strlit "o_npr")(n2w 16)) by(unfold en,b;apply bind_other;[discriminate|apply bind_same]).
exists en,last2,wit;split;[exact R2|];split;[exact Run2|];split;[exact(eq_trans M1 M2)|];split;[exact G|].
split;[exact Pe|];split;[exact O|];split;[apply bind_same|split;[exact Bound|]].
split;[|exact WitBound].
unfold en,b;apply bind_other;[discriminate|apply bind_other;[discriminate|]].
unfold has_word;rewrite(Qz42.framed_sound (strlit "len") outer_check eq_refl _ _ _ Check Logic.I);exact Len.
Qed.
End Qz980.

Module Qz981.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz7c6 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz980.

Theorem outer_allocation_context {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz1e.entry_call start outer_offset_site s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
heap_ptr_at s si ->has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate(outer_offset_site,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached Qz1e.entry_call start input_record_allocation u /\evaluate(input_record_allocation,u)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals u=globals s /\has_word u(strlit "p")p /\has_word u(strlit "o_npr")(n2w 16) /\
has_word u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room Run.
destruct(outer_witness_allocation start s t scratch p n si limit ret M R Sc Hp P Len Low Fit Room Run)
as(u & last & wit & At & Eval & Data & G & Ptr & Npr & Wit & Bound & _).
exists u,last,wit;exact(conj At(conj Eval(conj Data(conj G(conj Ptr(conj Npr(conj Wit Bound))))))).
Qed.
End Qz981.

Module Qz982.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7aa Qz159 Qz76 Qz7a7 Qz334 Qz3ab Qz2ac.
Theorem witness_preserves_input_fields {F}(start s t:state 64 F) si rq hp scratch ret:
mapped start ->reached Qz1e.entry_call start input_witness_fields s ->has_word s(strlit "si")si ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n rq ->
w2n rq+80<=w2n hp ->w2n hp<=w2n heap_limit ->evaluate(input_witness_fields,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp)(globals t) /\
(forall off,off<40 ->memory t(si+n2w off)%w=memory s(si+n2w off)%w) /\
(forall off,off+8<=80 ->memory t(rq+n2w off)%w=memory s(rq+n2w off)%w).
Proof.
intros M At Si H Sc Low Room Span Cap E.
assert(Bound:w2n hp<dimword 64) by apply w2n_lt.
split;[exact(credit_check_sound _ (unrelated_heap_floor (w2n hp)) _ (decoder_heap_sound (w2n hp)) input_witness_fields ltac:(vm_compute;reflexivity)
s t _ (path_mapped _ _ _ _ M At) ltac:(exists hp;split;[exact H|lia]) E Logic.I)|].
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n si+40 \/ w2n si+96<=w2n a) ->memory t a=memory s a).
{ intros a Above Below Sep;apply(witness_fields_frame F start s t si a scratch ret M At);[|lia|exact Above|exact Sep|exact E].
split;[exact Si|];split;[intros key sh Bad;discriminate Bad|];split;[exact Sc|exists hp;auto]. }
split;intros off O;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz982.

Module Qz983.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz173 Qz7a9 Qz7b2 Qz2b5 Qz2e9 Qzfc Qz320 Qz55 Qz159 Qz3ab Qz2ac Qz199 Qz7a4 Qz7a7.
Lemma request_record_site:prefix_target(binding_name "rq") [] request_data=Some allocate_requests.
Proof. reflexivity. Qed.
Theorem request_return_floor {F}(s t:state 64 F) hp ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(request_data,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n hp+80)(globals t).
Proof.
intros M H Cap E;destruct(checked_prefix_path _ _ _ _ request_record_site _ _ _ _ _ (reached_root _ _) E) as(b & last & Path & At & _ & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") 3) (before_mark (binding_name "rq") request_data)
ltac:(vm_compute;reflexivity) s pre _ (proj1 M) Cut) as G.
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals b),G;exact H).
pose proof(decoder_allocation_floor b last _ _ request_record_fields (n2w 80) hp ret eq_refl (path_mapped _ _ _ _ M At) Hb Cap Run) as Floor.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(z & Ez & Out);rewrite E in Ez;injection Ez as <-.
rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
End Qz983.

Module Qz984.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7aa Qz159 Qz76 Qz7a7 Qz334 Qz3ab Qz2ac.
Import Qz982 Qz7ab Qz7a9 Qz983 Qz79b Qze6 Qz51 Qz50 Qz2b5.
Definition outer_request_binding:=match find_binding(strlit "rq")input_fields with Some q=>q|_=>panLang.Skip end.
Definition outer_request_args:list(exp 64):=[Op Add[loc "np";loc "o_rq"];Op Sub[loc "nlen";loc "o_rq"]].
Lemma outer_request_lookup(raw len:word 64)pc ls rt:lookup_code guest_table(strlit "decode_requests")[ValWord raw;ValWord len]=Some(pc,(ls,rt)) ->
pc=request_data /\ls=(FEMPTY |+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(request_data,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem outer_request_fields {F}(start s t:state 64 F) si rq scratch raw len n ret
(table:(word 64->word_lab 64)-> word 64->Prop):
(forall m m' ptr,table m ptr ->(forall off,off+8<=80 ->m'(ptr+n2w off)%w=m(ptr+n2w off)%w) ->table m' ptr) ->
(forall (entry z:state 64 F) v,mapped entry ->heap_ptr_at entry rq ->FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word entry(strlit "p")raw ->has_word entry(strlit "len")len ->evaluate(request_data,entry)=(Some(panSem.Return v),z) ->
v=ValWord rq /\table(memory z)rq) ->
mapped start ->reached Qz1e.entry_call start outer_request_binding s ->has_word s(strlit "si")si ->heap_ptr_at s rq ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n rq ->w2n rq<=w2n heap_limit ->
memory s(si+n2w 16)%w=panSem.Word(n2w n) ->extra.OPT_MMAP(eval s)outer_request_args=Some[ValWord raw;ValWord len] ->
evaluate(outer_request_binding,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n rq+80)(globals t) /\memory t(si+n2w 16)%w=panSem.Word(n2w n) /\memory t(si+n2w 32)%w=panSem.Word rq /\table(memory t)rq.
Proof.
intros Transport Decode M Site Si H Sc Low Room Hi Vh A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
change(extra.OPT_MMAP(eval s)outer_request_args=Some vs) in Args;rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(outer_request_lookup _ _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(Decode entry z val Ms H Sc eq_refl eq_refl Call) as(-> & Table).
destruct(request_return_floor entry z rq _ Ms H Hi Call) as(hp & Hz & Span & Bound).
assert(Addr:w2n(si+n2w 16)%w=w2n si+16) by(apply frame_slot_offset;pose proof(w2n_lt rq);lia).
pose proof(request_decoder_frame entry z scratch rq (si+n2w 16)%w _ Ms H Sc ltac:(lia) ltac:(lia) Hi Call) as Word.
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) request_data eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Run).
lazymatch type of Put with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Sib:has_word b(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
destruct(stored_word b u _ (loc "rq") _ rq (increment_eval _ _ _ (n2w 32) Sib) (bind_same _ _ _) Put) as(_ & Ptr & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached Qz1e.entry_call start input_witness_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(witness_preserves_input_fields start u last si rq hp scratch ret M R ltac:(unfold has_word;rewrite Loc;exact Sib)
ltac:(unfold heap_ptr_at;rewrite Gl;exact Hz) ltac:(rewrite Gl;exact Sz) Low Room Span Bound Run) as((fin & Fg & Fin) & Fields & Rows).
assert(Slot:w2n(si+n2w 32)%w=w2n si+32) by(apply frame_slot_offset;pose proof(w2n_lt rq);lia).
split;[exists fin;split;[exact Fg|lia]|].
split;[change(memory last(si+n2w 16)%w=panSem.Word(n2w n));rewrite Fields by lia;rewrite Other by(intro Eq;apply(f_equal w2n) in Eq;lia);exact(eq_trans Word Vh)|].
split;[change(memory last(si+n2w 32)%w=panSem.Word rq);rewrite Fields by lia;exact Ptr|].
change(table(memory last)rq);apply(Transport _ _ rq Table);intros off B;rewrite Rows by exact B;apply Other.
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz984.

Module Qz985.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7aa Qz159 Qz76 Qz7a7 Qz334 Qz3ab Qz2ac.
Import Qz982 Qz7ab Qz7a9 Qz983 Qz79b Qze6 Qz51 Qz50 Qz2b5.
Import Qz984 Qz815 Qz791 Qz55.
Import lemmas.
Lemma version_count_lookup(bytes:word 64) pc ls rt:lookup_code guest_table(strlit "ssz_fixed_list_count")
[ValWord bytes;ValWord(n2w 32);ValWord(n2w 9223372036854775807)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_ssz_fixed_list_count /\ls=(FEMPTY |+ (strlit "len",ValWord bytes) |+ (strlit "sz",ValWord(n2w 32)) |+ (strlit "lim",ValWord(n2w 9223372036854775807))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem installed_version_count {F}(start s t:state 64 F) si vh rq ret:
mapped start ->reached Qz1e.entry_call start input_fields s ->has_word s(strlit "si")si ->
has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->w2n vh<=w2n rq ->w2n rq<=2^32 ->w2n si+96<dimword 64 ->
evaluate(input_fields,s)=(Some(panSem.Return ret),t) ->
exists n u last,n=(w2n rq-w2n vh)/32 /\n<=2^32/32 /\reached Qz1e.entry_call start outer_request_binding u /\
evaluate(outer_request_binding,u)=(Some(panSem.Return ret),last) /\globals last=globals t /\memory last=memory t /\
memory u(si+n2w 16)%w=panSem.Word(n2w n) /\globals u=globals s /\
forall k,k<>strlit "nvh" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M Site Si Vh Rq Ord Cap Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Rq,Vh in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(version_count_lookup _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(fixed_count_data entry z val (n2w 32) (proj1 Ms) eq_refl ltac:(discriminate) Call) as Clean.
pose proof(fixed_list_count_answer entry z (rq-vh)%w 32 val (proj1 Ms) eq_refl eq_refl ltac:(lia) Call) as Answer.
rewrite word_sub_w2n in Answer by(apply WORD_LS;exact Ord);subst val.
set(n:=(w2n rq-w2n vh)/32) in *.
destruct(return_after_store _ _ _ _ _ _ Body) as(b & P8 & T8);destruct(return_after_store _ _ _ _ _ _ T8) as(c & P16 & T16);
destruct(return_after_store _ _ _ _ _ _ T16) as(u & P24 & Run).
lazymatch type of P8 with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(store_keeps_bindings _ _ _ _ P8) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ P16) as(Lc & Gc);destruct(store_keeps_bindings _ _ _ _ P24) as(Lu & Gu).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Lb;apply bind_other;[discriminate|exact Si]).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc;exact Sib).
assert(Nb:has_word b(strlit "nvh")(n2w n)) by(unfold has_word;rewrite Lb;apply bind_same).
destruct(stored_word b c _ (loc "nvh") _ _ (increment_eval _ _ _ (n2w 16) Sib) Nb P16) as(_ & W & _).
lazymatch type of T16 with evaluate(?p,c)=_=>assert(Rc:reached Qz1e.entry_call start p c) by(eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ P8)]|exact(seq_right_run _ _ _ _ P16)]) end.
assert(Ru:reached Qz1e.entry_call start outer_request_binding u) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ P24)]).
assert(Saved:memory u(si+n2w 16)%w=memory c(si+n2w 16)%w).
{ eapply(store_above c u _ _ _ (w2n si+24) (path_mapped _ _ _ _ M Rc)(increment_eval _ _ _ (n2w 24) Sic));[rewrite frame_slot_offset by lia;lia|exact P24|rewrite frame_slot_offset by lia;lia]. }
exists n,u,last;split;[reflexivity|];split;[unfold n;apply N.Div0.div_le_mono;lia|];split;[exact Ru|];split;[exact Run|].
split;[reflexivity|];split;[reflexivity|];split;[rewrite Saved;exact W|];split;[rewrite Gu,Gc,Gb;exact(f_equal snd Clean)|].
intros k Ne;rewrite Lu,Lc,Lb;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz985.

Module Qz986.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Theorem decoder_request_counts {F}(s t:state 64 F) scratch hp base len ret:mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(request_data,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\bounded_request_table(memory t)hp.
Proof.
intros M H Sc Room Fit P L Cap E;destruct(returning_sequence request_initial_guard request_body s t ret eq_refl E) as(b & Gate & Rest).
destruct(passed_ssz_guard_state s b _ _ (proj1 M) Gate) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as(v & last & Init & Run & ->);injection Init as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
assert(No:@return_spec F (fun _=>False) request_loop) by(apply while_return_spec;intros x y v Run0;exact(ordinary_or_raise_sound (scratch_row request_row_args) eq_refl _ _ _ Run0)).
destruct(seq_return_after request_loop (Seq request_offsets_call allocate_requests) en last ret No Run) as(u & Scan & Rest2).
destruct(scratch_scan_frame request_row_args 5 scratch hp 0 en u Sc ltac:(apply bind_same) ltac:(lia) ltac:(lia) Room Scan) as(_ & Gu).
pose proof(mapped_preserved _ _ _ _ Scan (M:mapped en)) as Mu.
assert(Pe:has_word en(strlit "p")base) by(apply bind_other;[discriminate|exact P]).
assert(Le:has_word en(strlit "len")len) by(apply bind_other;[discriminate|exact L]).
pose proof(nested_stride_sound(strlit "p")request_loop 0 eq_refl en base Pe) as Pu;
pose proof(nested_stride_sound(strlit "len")request_loop 0 eq_refl en len Le) as Lu;rewrite Scan,(proj1 WORD_ADD_0) in Pu,Lu.
destruct(returning_sequence request_offsets_call allocate_requests u last ret eq_refl Rest2) as(z & Check & Alloc).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 4) request_offsets_call eq_refl u z _ (proj1 Mu) Check) as Read.
assert(Hz:heap_ptr_at z hp) by(unfold heap_ptr_at;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite Gu;exact Sc).
pose proof(request_check_validates u z scratch len (proj1 Mu) Su Lu Check) as Valid.
pose proof(proj1(discard_done _ _ _ _ Check)) as Lz.
exact(allocated_request_counts z last scratch hp base len ret (mapped_preserved _ _ _ _ Check Mu) Hz Fit
ltac:(rewrite(f_equal snd Read:globals z=globals u);exact Su) ltac:(unfold has_word;rewrite Lz;exact Pu)
ltac:(unfold has_word;rewrite Lz;exact Lu) Cap ltac:(rewrite(f_equal fst Read:memory z=memory u);exact Valid) Alloc).
Qed.
End Qz986.

Module Qz987.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Theorem reached_payload_offsets {F}(start s t:state 64 F) root scratch len (v:string->word 64) out:
mapped s ->reached root start payload_offset_stage s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "len")len ->(forall k,In k payload_offset_names ->has_word s(strlit k)(v k)) ->w2n scratch+32<dimword 64 ->
evaluate(payload_offset_stage,s)=(Some(panSem.Return out),t) ->
exists u,reached root start payload_checked_tail u /\mapped u /\locals u=locals s /\globals u=globals s /\
w2n(v "o_extra")<=w2n(v "o_txs") /\w2n(v "o_txs")<=w2n(v "o_wd") /\w2n(v "o_wd")<=w2n(v "o_bal") /\w2n(v "o_bal")<=w2n len /\
evaluate(payload_checked_tail,u)=(Some(panSem.Return out),t).
Proof.
intros M Site Sc L Vars Fit E;rewrite installed_offset_writes in E,Site.
destruct(store_payload_offsets_sound payload_offset_names 0 _ s t scratch v out Sc Vars ltac:(change(w2n scratch+0+8*4<dimword 64);lia) E)
as(b & Lb & Gb & (E0 & E1 & E2 & E3 & _) & _ & Path & Run).
destruct(returning_sequence payload_offsets_call payload_checked_tail _ _ _ eq_refl Run) as(u & Call & Tail).
pose proof(evaluate_code_invariant _ _ _ _ E) as C1;pose proof(evaluate_code_invariant _ _ _ _ Run) as C2.
assert(C:code b=guest_table) by(rewrite <-C2,C1;exact(proj1 M)).
pose proof(payload_check_validates b u scratch len _ _ _ _ C ltac:(rewrite Gb;exact Sc) ltac:(unfold has_word;rewrite Lb;exact L) E0 E1 E2 E3 Call) as(A & B & D & Z).
assert(R:reached root start payload_checked_tail u) by(eapply reached_child;[exact(Path root start Site)|exact(seq_right_run _ _ _ _ Call)]).
assert(G:globals u=globals b).
{ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) payload_offsets_call ltac:(vm_compute;reflexivity) b u None C Call) as Data;exact(f_equal snd Data). }
assert(Loc:locals u=locals b) by(destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
assert(Mu:mapped u) by(pose proof(mapped_preserved _ _ _ _ E M) as Mt;unfold mapped in *;destruct(evaluate_invariants _ _ _ _ Tail) as(Dom & _);rewrite <-(evaluate_code_invariant _ _ _ _ Tail),<-Dom;exact Mt).
exists u;repeat first[assumption|split|congruence].
Qed.
End Qz987.

Module Qz988.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Definition payload_bal_suffix:=match after_fixed_count with Seq _ (Seq _ q)=>q|_=>panLang.Skip end.
Lemma installed_balance_suffix:payload_suffix_frame 64 payload_bal_suffix.
Proof. repeat first[apply payload_suffix_store;[lia|apply payload_scalar_op|]|apply payload_suffix_return]. Qed.
Theorem payload_count_stores {F}(s t:state 64 F) pl wd len bal out:has_word s(strlit "pl")pl ->
has_word s(strlit "nwd")wd ->has_word s(strlit "len")len ->has_word s(strlit "o_bal")bal ->w2n pl+136<dimword 64 ->
evaluate(after_fixed_count,s)=(Some(panSem.Return out),t) ->
memory t(pl+n2w 56)%w=panSem.Word wd /\memory t(pl+n2w 72)%w=panSem.Word(len-bal)%w.
Proof.
intros P W L B Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & P48 & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(v & P56 & Bal).
destruct(return_after_store _ _ _ _ _ _ Bal) as(y & P64 & Final).
destruct(return_after_store _ _ _ _ _ _ Final) as(z & P72 & Header).
pose proof(proj1(store_keeps_bindings _ _ _ _ P48)) as U;pose proof(proj1(store_keeps_bindings _ _ _ _ P56)) as V;
pose proof(proj1(store_keeps_bindings _ _ _ _ P64)) as Y;pose proof(proj1(store_keeps_bindings _ _ _ _ P72)) as Z.
assert(Slots:forall st:state 64 F,locals st=locals s ->forall k w,has_word s k w ->has_word st k w) by(intros st K k w;unfold has_word;rewrite K;auto).
destruct(stored_word u v _ (loc "nwd") _ wd (increment_eval _ _ _ _ (Slots u U _ _ P))(Slots u U _ _ W) P56) as(_ & A & _).
assert(D:eval y(Op Sub[loc "len";loc "o_bal"])=Some(ValWord(len-bal)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Y,V,U,L,B;reflexivity).
destruct(stored_word y z _ _ _ _ (increment_eval _ _ _ _ (Slots y ltac:(congruence) _ _ P)) D P72) as(_ & C & _).
pose proof(proj2(proj2(installed_balance_suffix F v t pl wd out (Slots v ltac:(congruence) _ _ P)(Slots v ltac:(congruence) _ _ W) Fit Bal))) as Keep56.
pose proof(proj2(proj2(installed_header_suffix F z t pl wd out (Slots z ltac:(congruence) _ _ P)(Slots z ltac:(congruence) _ _ W) Fit Header))) as Keep72.
split;[rewrite Keep56|rewrite Keep72];auto;left;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz988.

Module Qz989.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz988 Qz18 Qz55 Qz790.
Import lemmas.
Lemma payload_withdrawal_lookup(bytes:word 64) pc ls rt:lookup_code guest_table(strlit "ssz_fixed_list_count")
[ValWord bytes;ValWord(n2w 44);ValWord(n2w 9223372036854775807)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_ssz_fixed_list_count /\ ls=(FEMPTY |+ (strlit "len",ValWord bytes) |+ (strlit "sz",ValWord(n2w 44)) |+ (strlit "lim",ValWord(n2w 9223372036854775807))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem payload_withdrawal_result {F}(s t:state 64 F) pl len bal wd out:
code s=guest_table ->has_word s(strlit "pl")pl ->has_word s(strlit "len")len ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "o_wd")wd ->w2n pl+136<dimword 64 ->
evaluate(payload_nwd_call,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\globals t=globals s /\
memory t(pl+n2w 56)%w=panSem.Word(n2w(w2n(bal-wd)%w/44)) /\memory t(pl+n2w 72)%w=panSem.Word(len-bal)%w /\
forall a,w2n a<w2n pl+48 \/ w2n pl+136<=w2n a ->memory t a=memory s a.
Proof.
intros Code P L B W Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite B,W in Args;injection Args as <-.
rewrite Code in Look;destruct(payload_withdrawal_lookup _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val (n2w 44) Code eq_refl ltac:(discriminate) Call) as Clean;
pose proof(fixed_list_count_answer st z (bal-wd)%w 44 val Code eq_refl eq_refl ltac:(lia) Call) as -> end.
set(cnt:=n2w(w2n(bal-wd)%w/44):word 64).
set(b:=set_var(strlit "nwd")(ValWord cnt)(set_locals(locals s)z)).
change(evaluate(after_fixed_count,b)=(Some(panSem.Return out),last)) in Run.
assert(K:forall k w,k<>strlit "nwd" ->has_word s k w ->has_word b k w) by(intros k w Ne Hw;unfold b;apply bind_other;[congruence|exact Hw]).
assert(Nw:has_word b(strlit "nwd")cnt) by apply bind_same.
destruct(installed_withdrawal_suffix F b last pl cnt out (K (strlit "pl") _ ltac:(discriminate) P) Nw Fit Run) as(Out & Gl & Keep).
destruct(payload_count_stores b last pl cnt len bal out (K (strlit "pl") _ ltac:(discriminate) P) Nw (K (strlit "len") _ ltac:(discriminate) L) (K (strlit "o_bal") _ ltac:(discriminate) B) Fit Run) as(A & C).
split;[exact Out|];split;[exact(eq_trans Gl(f_equal snd Clean))|];split;[exact A|];split;[exact C|].
intros a S;exact(eq_trans(Keep a S)(f_equal(fun obs=>fst obs a)Clean)).
Qed.
End Qz989.

Module Qz98a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz989 Qz837 Qz82c.
Import lemmas.
Theorem returned_payload_hash_inputs {F}(s t:state 64 F) pl hp scratch arr n len bal wd out:
code s=guest_table ->has_word s(strlit "pl")pl ->has_word s(strlit "len")len ->has_word s(strlit "o_bal")bal ->has_word s(strlit "o_wd")wd ->
w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->
payload_count_at(memory s)pl 24 ->memory s(pl+n2w 32)%w=panSem.Word arr ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
n<=2^32 ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n hp ->tx_lengths(memory s)arr n ->
evaluate(payload_nwd_call,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\globals t=globals s /\payload_hash_inputs(memory t)pl hp scratch.
Proof.
intros Code P L B W Ord Cap Low Room (extra & Bound & Word) Ptr Count N Sep Span Sizes E.
assert(Fit:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
destruct(payload_withdrawal_result s t pl len bal wd out Code P L B W Fit E) as(Out & G & WCount & BCount & Keep).
split;[exact Out|];split;[exact G|];split;[exact Low|];split;[exact Room|].
assert(Early:forall off,off<48 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) by(intros off H;apply Keep;left;rewrite frame_slot_offset by lia;lia).
split;[exists extra;rewrite Early by lia;auto|].
split;[exists(w2n(bal-wd)%w/44);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.le_trans with (m:=w2n bal-w2n wd);[apply N.div_le_upper_bound;lia|lia]|exact WCount]|].
split;[exists(w2n(len-bal)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact BCount]|].
exists arr,n;rewrite !Early by lia;split;[exact Ptr|];split;[exact Count|];split;[exact N|];split;[intros Pos;specialize(Sep Pos);lia|];split;[exact Span|].
intros j J;destruct(Sizes j J) as(bytes & Limit & Cell);exists bytes;split;[exact Limit|rewrite Keep;[exact Cell|right]].
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
End Qz98a.

Module Qz98b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz989 Qz837 Qz82c.
Import lemmas.
Import Qz98a Qz794 Qz81 Qze3 Qz159 Qz76 Qz334 Qz7a7 Qz3ab Qz4f Qz18 Qz78f.
Lemma split_payload_floor {F} low:@credit_effect(allocated_through low) F payload_split_binding.
Proof. apply(credit_check_sound _ (unrelated_heap_floor low) _ (decoder_heap_sound low));vm_compute;reflexivity. Qed.
Theorem split_payload_hash_inputs {F}(start s t:state 64 F) pl hp scratch base lo wd bal len out:
mapped start ->mapped s ->reached Qz1e.entry_call start payload_split_binding s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
payload_count_at(memory s)pl 24 ->evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\out=ValWord pl /\payload_hash_inputs(memory t)pl fin scratch.
Proof.
intros Ms M Site H Hi Low Room P Base Lo W B L O1 O2 Cap (extra & Bound & Extra) E.
pose proof(split_payload_floor (w2n hp) s t _ M ltac:(exists hp;split;[exact H|lia]) E I) as(fin & Hp & Final).
destruct(payload_split_result s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia) E)
as(arr & n & b & last & Small & Sizes & Where & (top & Top & Space) & Tx & Local & Mb & Frame & Run & Mem & Gl).
assert(Fit:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
assert(Pl:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr) by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(payload_transaction_fields b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia) Sizes Run)
as(u & Ptr & Count & Lens & Untouched & LocU & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w) by(intros k w Ne;unfold has_word;rewrite LocU,Local by exact Ne;auto).
assert(Early:memory u(pl+n2w 24)%w=panSem.Word(n2w extra)).
{ rewrite Untouched;[rewrite(Frame start Ms Site ltac:(lia));[exact Extra|rewrite frame_slot_offset by lia;lia]| |];
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(evaluate_code_invariant _ _ _ _ End) as C1;pose proof(evaluate_code_invariant _ _ _ _ Run) as C2.
assert(C:code u=guest_table) by(rewrite <-C1,C2;exact(proj1 Mb)).
pose proof(Inherit (strlit "pl") pl ltac:(discriminate) P) as Pu.
pose proof(Inherit (strlit "len") len ltac:(discriminate) L) as Lu.
pose proof(Inherit (strlit "o_bal") bal ltac:(discriminate) B) as Bu.
pose proof(Inherit (strlit "o_wd") wd ltac:(discriminate) W) as Wu.
pose proof(proj1(proj2(payload_withdrawal_result u last pl len bal wd out C Pu Lu Bu Wu Fit End))) as G.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord fin)) in Hp.
rewrite <-Gl,G,Gu,Top in Hp;injection Hp as <-.
destruct(returned_payload_hash_inputs u last pl top scratch arr n len bal wd out C Pu Lu Bu Wu O2 Cap Low ltac:(lia)
ltac:(exists extra;auto) Ptr Count ltac:(lia) Sep (proj1 Space) Lens End) as(Out & _ & Hash).
exists top;split;[unfold heap_ptr_at;rewrite <-Gl,G,Gu;exact Top|];split;[lia|];split;[exact Out|rewrite <-Mem;exact Hash].
Qed.
End Qz98b.

Module Qz98c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Definition decoder_hash_result {F}(t:state 64 F) pl scratch out:=exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\
out=ValWord pl /\payload_hash_inputs(memory t)pl fin scratch.
Definition checked_extra_guard:=match payload_checked_tail with Seq g _=>g|_=>panLang.Skip end.
Theorem checked_payload_tail_result {F}(start s t:state 64 F) hp hash pl base extra lo wd bal len out:
mapped start ->mapped s ->reached Qz1e.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->decoder_hash_result t pl hash out.
Proof.
intros Ms M Site H Hi Low Room P Base X Lo W B L A C D Cap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(stored_word b z _ _ _ _ (increment_eval b _ _ (n2w 24) Pb) V Count) as(_ & Written & _).
assert(R:reached Qz1e.entry_call start payload_split_binding z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
refine(split_payload_hash_inputs start z t pl hp hash base lo wd bal len out Ms (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) R
ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Low Room (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C D Cap _ Run).
exists(w2n(lo-extra)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact Written].
Qed.
End Qz98c.

Module Qz98d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz98c.
Definition payload_word {F}(s:state 64 F)(k:string):word 64:=match FLOOKUP(locals s)(strlit k) with
|Some(Val(panSem.Word w))=>w|_=>n2w 0 end.
Definition offset_locals_ready {F}(s:state 64 F)(keys:list string):=forall k,In k keys ->exists w,has_word s(strlit k)w.
Lemma ready_offset {F}(s:state 64 F) keys:offset_locals_ready s keys ->forall k,In k keys ->has_word s(strlit k)(payload_word s k).
Proof. intros Env k H;destruct(Env k H) as(w & W);unfold payload_word;rewrite W;exact W. Qed.
Definition payload_stage_result keys(p:prog 64):=forall F(start s t:state 64 F) hp hash scratch pl base len out,
mapped start ->mapped s ->reached Qz1e.entry_call start p s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "len")len ->
w2n len<=2^32 ->offset_locals_ready s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->decoder_hash_result t pl hash out.
Lemma offset_stage_result:payload_stage_result payload_offset_names payload_offset_stage.
Proof.
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(ready_offset s payload_offset_names Vars) as Ready.
destruct(reached_payload_offsets start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
refine(checked_payload_tail_result start u t hp hash pl base (v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold heap_ptr_at;rewrite Gl;exact H) Hi Low Room (T _ _ P)(T _ _ Base) _ _ _ _ (T _ _ L) A B (conj C D) Cap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma declare_offset_result keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
payload_stage_result(key::keys)p ->payload_stage_result keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & V & Tail & ->);destruct(op_returns_word _ _ _ _ V) as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s) in *.
assert(R:reached Qz1e.entry_call start p b) by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:offset_locals_ready b(key::keys)).
{ intros nm [<-|K];[exists w;apply bind_same|];destruct(decide(key=nm)) as[->|Ne];[exists w;apply bind_same|].
destruct(Vars nm K) as(old & W);exists old;apply bind_other;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp hash scratch pl base len out Ms M R H Hi Low Room Sc Fit
(bind_other _ _ _ _ _ Npl P)(bind_other _ _ _ _ _ Np Base)(bind_other _ _ _ _ _ Nlen L) Cap New Tail).
Qed.
Definition payload_offset_decls:=match after_raw_install with Seq _ q=>q|_=>panLang.Skip end.
Theorem bound_offset_decls:payload_stage_result [] payload_offset_decls.
Proof.
do 4 (apply declare_offset_result;[discriminate|discriminate|discriminate|]).
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
apply(offset_stage_result F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn [payload_offset_names List.In] in *;tauto.
Qed.
End Qz98d.

Module Qz98e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz98c.
Import Qz98d Qz175.
Lemma payload_setup_store a e p:payload_stage_result [] p ->payload_stage_result [](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap _ E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run);destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached Qz1e.entry_call start p u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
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
mapped start ->mapped s ->reached Qz1e.entry_call start payload_body s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(payload_body,s)=(Some(panSem.Return out),t) ->decoder_hash_result t hp hash out.
Proof.
intros Ms M Site H Hi Low Sc Fit P L Cap E.
destruct(returning_sequence payload_entry_guard payload_alloc_stage _ _ _ eq_refl E) as(u & Guard & Alloc).
destruct(passed_ssz_guard_state s u _ (n2w 50)(proj1 M) Guard) as(_ & ->).
assert(R:reached Qz1e.entry_call start payload_alloc_stage s) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz81.entry_call s (strlit "alloc")[panLang.Const(n2w 136)] pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(returned_bind_has_clock _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 136) val (proj1 M) eq_refl Call) as(ptr & Hp & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s ptr) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=heap_next hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached Qz1e.entry_call start payload_record_setup b) by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top)) by exact Gl.
apply(installed_record_setup F start b last top hash scratch hp base len out Ms (mapped_preserved _ _ _ _ Call M) Rb);
[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End Qz98e.

Module Qz98f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz98c.
Import Qz98d Qz175.
Import Qz98e Qz82c.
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
End Qz98f.

Module Qz990.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz98c.
Import Qz98d Qz175.
Import Qz98e Qz98f Qz79b Qz7ab Qz7b3 Qz2ac Qz2b5 Qz17c ProtectedGlobal.
Lemma input_payload_lookup (raw n:word 64) pc ls rt:lookup_code guest_table(strlit "decode_payload")[ValWord raw;ValWord n]=Some(pc,(ls,rt)) ->
pc=payload_body /\ls=(FEMPTY |+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord n)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(payload_body,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem input_decodes_hashable_payload {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz1e.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists u last hp,reached Qz1e.entry_call start input_fields u /\evaluate(input_fields,u)=(Some(panSem.Return ret),last) /\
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
End Qz990.

Module Qz991.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Import Qz4d Qz159 Qz4f Qz82c Qz837 Qz98f Qz990 Qz79b Qz7b3 Qz7b1 Qz7aa Qz3ab Qz76 Qz7a7 Qz334 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem returned_outer_payload_layout {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz1e.entry_call start input_payload_binding s ->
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
End Qz991.

Module Qz992.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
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
End Qz992.

Module Qz993.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7aa Qz159 Qz76 Qz7a7 Qz334 Qz3ab Qz2ac.
Import Qz982 Qz7ab Qz7a9 Qz983 Qz79b Qze6 Qz51 Qz50 Qz2b5.
Import Qz984 Qz985 Qz986 Qz81d Qz826 Qz98f Qz991 Qz990 Qz992 Qz837.
Import lemmas.
Theorem bound_request_input {F}(start s t:state 64 F) si pl scratch hash np lo vh rq len ret:
mapped start ->reached Qz1e.entry_call start input_payload_binding s ->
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
End Qz993.

Module Qz994.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Theorem stateless_input_hash_layout {F}(start s t:state 64 F) scratch hash si p len (limit:word 64) ret:
mapped start ->reached Qz1e.entry_call start stateless_decoder_body s ->heap_ptr_at s si ->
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
End Qz994.

Module Qz995.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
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
mapped start ->reached Qz1e.entry_call start host_blob_binding s ->heap_ptr_at s base ->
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
rewrite C in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_data _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz81.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz1e.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(stateless_input_hash_layout start en end_ scratch hash si base (n2w(LENGTH input)) si ret M EndR Hnew
(eq_trans Snew Sc) ltac:(lia) ltac:(lia) Limit eq_refl eq_refl ltac:(unfold guest_input_length in Space;lia) ltac:(change(w2n heap_limit) with 2952790016 in Limit;lia) Run)
as(fin & HpFin & Bound & Out & Layout) end.
exists fin;split;[change(heap_ptr_at last fin);unfold heap_ptr_at;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
split;[exact Bound|];split;[exact Out|change(payload_request_inputs(memory last)si fin hash);rewrite(f_equal fst Mem:memory last=memory end_);exact Layout].
Qed.
End Qz995.

Module Qz996.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz97f.
Import Qz995 Qz55.
Import Qz361 Qz389.
Definition leaf_split_end:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p))))=>p|_=>panLang.Skip end.
End Qz996.

Module Qz997.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz2b5 Qz910 Qz44f Qz608.
Import alignment.
Import Qz2ac Qz915.
Import Qz996 Qz5fa.
Definition leaf_split_bind:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End Qz997.

Module Qz998.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz90f.
Lemma branch_payload_separates limit kinds live n:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=branch_block ->
disjoint_cells(cells(trie_graph_assertion kinds live))(fun a=>a=(n+n2w 160)%w \/a=(n+n2w 168)%w).
Proof.
intros Lim(Fit & Sep) In K a (b & Is & Edge) W.
pose proof(Fit n In) as Ncap;rewrite K in Ncap;cbn [trie_block_bytes] in Ncap.
destruct(decide(b=n)) as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|(i & Lt & ->)];destruct W as[Eq|Eq];apply(f_equal w2n) in Eq;unfold Qz425.slot_address in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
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
End Qz998.

Module Qz999.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz75b Qz42 Qz425 Qz973 Qz440.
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
End Qz999.

Module Qz99a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz999 Qz75c Qz2d1 Qz916 Qz911 Qz973 Qz440.
Definition branch_index_arm:=match insert_branch with If _ _ p=>p|_=>panLang.Skip end.
Lemma loaded_address_byte {F}(s:state 64 F) (e:exp 64) addr:eval s e=Some(ValWord addr) ->
eval s(LoadByte e)=eval s(LoadByte(panLang.Const addr)).
Proof. intro H;cbn [eval];rewrite H;reflexivity. Qed.
Theorem indexed_branch_selection {F}(s t:state 64 F) kinds live node key len level floor:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "level")level ->
nibble_slice s key len floor ->w2n level<w2n len ->evaluate(branch_index_arm,s)=(None,t) ->
exists i,i<16 /\let slot:=Qz425.slot_address node i in let child:=theWord(memory s slot) in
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
End Qz99a.

Module Qz99b.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz998 Qz2d1.
Definition insert_terminal:=match insert_branch with If _ p _=>p|_=>panLang.Skip end.
End Qz99b.

Module Qz99c.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz998 Qz2d1.
Import Qz99a Qz2d2 Qz916 Qz55 Qz56.
Import Qz999 Qz75d Qz75b.
Import Qz99b Qz337 Qz64.


Lemma branch_setup_running {F}(s t:state 64 F):evaluate(branch_index_arm,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intro E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & _ & _ & Run & ->).
apply leave_word;[discriminate|].
do 4 (let u:=fresh "mid" in destruct(seq_done _ _ _ _ Run) as(u & _ & Tail);clear Run;rename Tail into Run).
destruct(assignment_state _ _ _ _ Run) as(w & [= <-] & ->);reflexivity.
Qed.
End Qz99c.

Module Qz99d.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz99c Qz93d Qz916.
Definition insertion_key_operands {F}(s:state 64 F):=exists key len level floor ptr size,
has_word s(strlit "key")key /\has_word s(strlit "level")level /\has_word s(strlit "klen")len /\
has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")size /\nibble_slice s key len floor /\w2n level<=w2n len.
End Qz99d.

Module Qz99e.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz998 Qz2d1.
Import Qz999 Qz75d Qz75b.
Import Qz89.
Import Qz99a Qz99b Qz2d2 Qz916 Qz55 Qz56.
Import Qz75f Qz974.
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
+ destruct E as(i & Lt & ->);unfold Qz425.slot_address in A;rewrite frame_slot_offset in A by lia;lia.
- pose proof(structural_word_in_block (kinds n) n a ltac:(lia) Edge) as Extent;destruct(proj2 Blocks n node In N Ne);lia.
Qed.
End Qz99e.

Module Qz99f.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88.
Import Qz976.
Import Qz997 Qz941 Qz5ec.
Import Qz99c Qz93d.
Import Qz99d Qz75f Qz99e.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz998 Qz2d1.
Import Qz99a Qz2d2 Qz916 Qz55 Qz56.
Import Qz999 Qz75d Qz75b.
Import Qz99b Qz337 Qz64.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2ce Qz1c Qz65 Qz4a.
Import Qz2d1 Qz51 Qz93 Qzf.
Import Qz150 Qz2d3 Qz2d2.
Import Qz2d4.
Import Qz2d5 Qz337 Qz2d0.
Definition extension_mismatch:=match insert_extension with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (If _ _ q)))=>q|_=>panLang.Skip end.
Definition outside_extension_locals k:=k<>strlit "seg" /\k<>strlit "sl" /\k<>strlit "pl".
Lemma prefix_result_one (vs:list(v 64)) pc ls rt: lookup_code guest_table (strlit "common_prefix_length") vs=Some(pc,(ls,rt)) ->rt=One.
Proof. unfold lookup_code;rewrite prefix_decl;destruct(_ && _)%bool;[intros[= <- <- <-];reflexivity|discriminate]. Qed.
Theorem reached_extension_arms {F}(start s t:state 64 F) node key level len:
mapped start ->reached Qz1e.entry_call start insert_extension s ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
w2n level<=w2n len ->evaluate(insert_extension,s)=(None,t) ->
exists en fin seg sl pl,
let arm:=if bool_decide(pl=sl) then extension_matched else extension_mismatch in
reached Qz1e.entry_call start arm en /\evaluate(arm,en)=(None,fin) /\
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
assert(Site:Qz81.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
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
lazymatch type of Tail with evaluate(?p,_)=_=>assert(AtIf:reached Qz1e.entry_call start p en)
by(eapply reached_child;[exact At2|eapply continuation_run;[exact Site|exact Run|reflexivity|reflexivity]]) end.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ en _ Guard)) as Ch.
pose proof Look as Guest;change(code b) with(code s) in Guest;rewrite Code in Guest.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls One Guest (set_locals ls(dec_clock b)) z _ Code Run) as Obs.
exists en,fin,seg,sl,pl;cbn zeta.
assert(Selected:let arm:=if bool_decide(pl=sl) then extension_matched else extension_mismatch in
reached Qz1e.entry_call start arm en /\evaluate(arm,en)=(None,fin)).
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
End Qz99f.

Module Qz9a0.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Definition extension_wrap:=match extension_mismatch with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
End Qz9a0.

Module Qz9a1.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88.
Import Qz976.
Import Qz997 Qz941 Qz5ec.
Import Qz99c Qz93d.
Import Qz75f Qz99e.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz998 Qz2d1.
Import Qz99a Qz2d2 Qz916 Qz55 Qz56.
Import Qz999 Qz75d Qz75b.
Import Qz99b Qz337 Qz64.
Import Qz99d Qz99f Qz2d5.






Lemma matched_sets_go {F}(s t:state 64 F):evaluate(extension_matched,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intro E;do 4 (let u:=fresh "mid" in destruct(seq_done _ _ _ _ E) as(u & _ & Tail);clear E;rename Tail into E).
destruct(assignment_state _ _ _ _ E) as(w & [= <-] & ->);reflexivity.
Qed.
End Qz9a1.

Module Qz9a2.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Definition split_extension_body:=function_body guestFn__split_extension.
End Qz9a2.

Module Qz9a3.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qza1 Qz913 Qz911.
Definition split_suffix_body:=match split_extension_body with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End Qz9a3.

Module Qz9a4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Definition suffix_byte (p:mlstring):exp 64:=LoadByte(Op asm.Add[Var Local p;Var Local(strlit "pl")]).
Definition split_edge (idx:exp 64) k:prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]])(Var Local k).




Definition split_new_side:=match split_suffix_body with Dec _ _ _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition split_old_wrap:=match split_suffix_body with Dec _ _ _ (Seq _ (Seq(If _ p _) _))=>p|_=>panLang.Skip end.
Definition split_leaf_bind:=match split_new_side with Dec _ _ _ (Seq(If _ _ (Dec _ _ _ (Seq _ p))) _)=>p|_=>panLang.Skip end.
End Qz9a4.

Module Qz9a5.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Definition split_write_mark (k:mlstring)(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Local br;panLang.Const _;Panop Mul [_;panLang.Const _]])(Var Local rhs)=>bool_decide(br=strlit "br")&&bool_decide(rhs=k)|_=>false end.


Definition incoming_store_path:=[declaration_tail;seq_second;binding_tail].
End Qz9a5.

Module Qz9a6.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4.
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
assert(Entry:Qz81.entry_call s f args b ls rt) by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
End Qz9a6.

Module Qz9a7.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a6 Qz9a4 Qz94 Qz1c6 Qz38c Qz389.
Lemma selected_normal_arm {F}(start s t:state 64 F) g p q:
reached Qz1e.entry_call start(If g p q)s ->evaluate(If g p q,s)=(None,t) ->
(reached Qz1e.entry_call start p s /\evaluate(p,s)=(None,t)) \/(reached Qz1e.entry_call start q s /\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| |]|] eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p q s w G)) as Side.
destruct(negb _) in Side,E;[left|right];auto.
Qed.
End Qz9a7.

Module Qz9a8.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Definition read_mark:=path_mark incoming_store_path (split_write_mark(strlit "lf")).
End Qz9a8.

Module Qz9a9.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.


Lemma fresh_frames_backing_slice {F}(s t:state 64 F) p ret base size key len:
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t base size ret ->
nibble_slice s key len(w2n base) ->nibble_slice t key len(w2n base).
Proof.
intros Run (_ & _ & _ & _ & Outside) Slice.
apply(frame_key_slice s t p (Some(panSem.Return ret)) key len(w2n base) (fun a=>w2n base<=w2n a) Run Slice).
- intros a Miss;apply Outside;left;lia.
- intros a Read Above;pose proof(nibble_cells_below key len(w2n base)a(proj1 Slice)(w2n_lt base)Read);lia.
Qed.
End Qz9a9.

Module Qz9aa.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz90b Qz9a9 Qz916.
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
End Qz9aa.

Module Qz9ab.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Definition path_block k:=k=leaf_block \/k=extension_block.









Import Qz975.
End Qz9ab.

Module Qz9ac.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz9ab Qz974.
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
End Qz9ac.

Module Qz9ad.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz9ab Qz974.
Import Qz9ac.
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
End Qz9ad.

Module Qz9ae.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz9ab Qz974.
Import Qz3a2 Qz389 Qz1c6 Qz9ac Qz42 Qz425.
Definition node_post {F}(s:state 64 F) limit live kinds:=
holds(trie_graph_assertion kinds live)(memory s) /\separated_graph_paths s limit live kinds.
End Qz9ae.

Module Qz9af.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz9ab Qz974.
Import Qz9ac.
Import Qz9ad.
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
End Qz9af.

Module Qz9b0.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz90b Qz9a9 Qz916.
Import Qz9aa.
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
End Qz9b0.

Module Qz9b1.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz955 Qz9ab Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz975 Qz9ad Qz9ac Qz9ae Qz9af Qz9b0.
Import Qz976 Qz969 Qz440.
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
End Qz9b1.

Module Qz9b2.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz955 Qz9ab Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz975 Qz9ad Qz9ac Qz9ae Qz9af Qz9b0.
Import Qz976 Qz969 Qz440.
Import Qz9b1.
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
End Qz9b2.

Module Qz9b3.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz976 Qz979 Qz973 Qz974.
Import Qz97a.
Import Qz9b1 Qz9b2 Qz9af.
Import alignment.
Import Qz9ab Qz9ac Qz92b Qz918.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_body st ->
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
End Qz9b3.

Module Qz9b4.
Import alignment.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz954 Qz967 Qz966.
Import Qz977.

Import Qz969.
Import Qz978 Qz5f8 Qz4d Qz1c6 Qze0 Qz970 Qz2d8 Qz8f Qz173.
Import Qz979.
Import Qz976 Qz97a Qz97b Qz974 Qz973.
Import Qz9b1 Qz9ac.
Import Qz9ad Qz9af Qz9b3 Qz9ab Qz92b.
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
End Qz9b4.

Module Qz9b5.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz954 Qz967 Qz966.
Import Qz977.

Import Qz969.
Import Qz978 Qz5f8 Qz4d Qz1c6 Qze0 Qz970 Qz2d8 Qz8f Qz173.
Import Qz979.
Import Qz976 Qz97a Qz97b Qz974 Qz973.
Import Qz9b1 Qz9b3 Qz9ab Qz9ac.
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
End Qz9b5.

Module Qz9b6.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz975 Qz9ad Qz9ac Qz9ae Qz9af Qz9b0.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_leaf)s ->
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
End Qz9b6.

Module Qz9b7.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz50.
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
eval s a=Some(ValWord (Qz425.slot_address parent i)) ->eval s rhs=Some(ValWord child) ->
evaluate(panLang.Store a rhs,s)=(None,t) ->holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros Limit Blocks Graph P K I16 C A R E;pose proof(proj1 Blocks parent P) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
eapply(store_graph_child s t limit kinds live parent (Qz425.slot_address parent i) child a rhs Blocks Graph P);[| |exact C|exact A|exact R|exact E];
unfold Qz425.slot_address;rewrite frame_slot_offset by lia;try rewrite K;cbn [trie_block_bytes];lia.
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
End Qz9b7.

Module Qz9b8.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz9ab Qz974.
Import Qz3a2 Qz389 Qz1c6 Qz9ac Qz42 Qz425.
Import Qz9b1 Qz50 Qz9b7.
Lemma stored_height_frame {F}(s t:state 64 F) low live kinds writes:
writes_within writes(memory s)(memory t) ->
(forall n,live n ->path_block(kinds n) -> ~writes(n+n2w 32)%w /\ ~writes(n+n2w 40)%w) ->
path_cells_above s low live kinds ->path_cells_above t low live kinds.
Proof. intros W Header Above n In Kind k l K L;destruct(Header n In Kind) as(A & B).
rewrite(W _ A) in K;rewrite(W _ B) in L;exact(Above n In Kind k l K L). Qed.
End Qz9b8.

Module Qz9b9.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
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
End Qz9b9.

Module Qz9ba.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Theorem split_allocated_branch {F}(start s t:state 64 F) h hp live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_branch)s ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_leaf)s ->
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
End Qz9ba.

Module Qz9bb.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz9ab Qz974.
Import Qz3a2 Qz389 Qz1c6 Qz9ac Qz42 Qz425.
Import Qz9b1 Qz50 Qz9b7.
Import Qz9b8.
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
End Qz9bb.

Module Qz9bc.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9bb Qz50 Qz425 Qz9b7.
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
eval s a=Some(ValWord(Qz425.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros Pool In K I C A R E;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(store_keeps_bindings _ _ _ _ E) as(_ & G);pose proof(w2n_lt hp) as Cap.
pose proof(store_branch_child_graph s t(w2n hp) kinds live br i child a rhs ltac:(lia) Blocks Graph In K I C A R E) as Post.
apply(pool_node_change s t h hp live kinds br [32+i*8] (panLang.Store a rhs) Pool In);[|exact E|exact G|exact Post|].
- intros off [<-|[]];rewrite K;split;[change(32+i*8+8<=176);lia|intros[B|B];discriminate].
- destruct(stored_word s t a rhs _ _ A R E) as(_ & _ & Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End Qz9bc.

Module Qz9bd.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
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
assert(W:Qz378.writes_within(Qz9bb.node_changed br [160;168])(memory s)(memory t)).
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
End Qz9bd.

Module Qz9be.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Theorem split_attached_paths {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(split_attach lf k l v vl)s ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(split_step lf k l v vl)s ->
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
End Qz9be.

Module Qz9bf.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Definition split_local_input {F}(s:state 64 F) h hp live kinds k l v vl:=exists key len ptr size,
has_word s k key /\has_word s l len /\has_word s v ptr /\has_word s vl size /\split_buffer s h hp live kinds key len.
Lemma split_named_step {F}(start s t:state 64 F) h hp live kinds br lf k l v vl:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(split_step lf k l v vl)s ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start split_body s ->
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
change(reached Qz1e.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br"))))) entry) in Site.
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
End Qz9bf.

Module Qz9c0.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz996 Qz34a Qz995 Qz361 Qz389.
Theorem split_extension_paths {F}(start s t:state 64 F) h hp live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_ext)s ->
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
apply(Qz9b9.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(publish_path_storage s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as <-;injection V as <-;exact Low.
Qed.
Theorem tail_split_extension_paths {F}(start s t:state 64 F) h hp live kinds x y z nib len child ret:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_end s ->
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
End Qz9c0.

Module Qz9c1.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz9c0 Qz997 Qz996 Qz1c5.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_bind s ->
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
End Qz9c1.

Module Qz9c2.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz2b5 Qz910 Qz44f Qz608.
Import alignment.
Import Qz2ac Qz915.
Import Qz996 Qz5fa.
Import Qz997 Qz89.
Definition leaf_split_prefix:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
End Qz9c2.

Module Qz9c3.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_prefix s ->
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
unfold lookup_code in Look;rewrite Qz2d0.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
destruct(split_read_frame s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE) as(P & K).
apply(leaf_split_binding_paths start after u h hp live kinds ek el rk rl pl ptr size ret M B Site (P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz9c3.

Module Qz9c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz8f3 Qz44f.
Open Scope N_scope.
Section Frame.
Context (track:bool).
Definition index_table_frame {F}(s:state 64 F)(hp:word 64):=if track then sponge_block_table s hp else True.
Lemma transport_index_table_frame {F}(s t:state 64 F)(hp next:word 64):
index_table_frame s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->index_table_frame t next.
Proof.
unfold index_table_frame;destruct track;[apply sponge_block_table_frame|auto].
Qed.
End Frame.
End Qz9c4.

Module Qz9c5.
Import Qz9c4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9bb Qz50 Qz425 Qz9b7.
Import Qz8f3 Qz9bc.
Lemma framed_pool_node_table_frame (track:bool) {F}(s t:state 64 F) h hp live kinds node offsets p ret hdr:
split_path_pool s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds node)) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(p,s)=(ret,t) ->globals t=globals s ->
writes_within(node_changed node offsets)(memory s)(memory t) ->(index_table_frame track) t hdr.
Proof.
intros (out & dst & sec & P & O & D & Room & Low & Idx & Above & Sec & Blocks & _) In Off Le Table E G W.
specialize(Above node In);pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Lim.
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply W;intros (i & Member & Eq);specialize(Off i Member).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.


Theorem framed_branch_attachment_table (track:bool) {F}(s t:state 64 F) h hp live kinds br i child a rhs hdr:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
eval s a=Some(ValWord(Qz425.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
(index_table_frame track) t hdr.
Proof.
intros Pool In K I Le Table A R E.
destruct(store_keeps_bindings _ _ _ _ E)as(_ & G).
apply((framed_pool_node_table_frame track) s t h hp live kinds br [32+i*8] (panLang.Store a rhs) None hdr Pool In);[|exact Le|exact Table|exact E|exact G|].
- intros off [<-|[]];rewrite K;change(32+i*8+8<=176);lia.
- destruct(stored_word s t a rhs _ _ A R E)as(_ & _ & Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End Qz9c5.

Module Qz9c6.
Import Qz9c4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz8f3 Qz9c5.
Theorem framed_split_terminal_table (track:bool) {F}(s t:state 64 F) h hp live kinds br v vl ptr size hdr:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->has_word s v ptr ->has_word s vl size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros Pool In Kind Br V L Low Table Run;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(seq_done _ _ _ _ Run) as(u & A & B).
destruct(terminal_value_frame s u t(w2n hp) kinds live br (strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia) Blocks In Kind Graph Br V L A B) as(Post & G & Loc & Away).
assert(W:Qz378.writes_within(Qz9bb.node_changed br [160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
apply((framed_pool_node_table_frame track) s t h hp live kinds br [160;168] (terminal_stores(strlit "br")v vl) None hdr Pool In);try assumption.
intros off [<-|[<-|[]]];rewrite Kind;cbn;lia.
Qed.
Definition split_terminal_table {F} := @framed_split_terminal_table true F.
End Qz9c6.

Module Qz9c7.
Import Qz9c4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9c5 Qz9c6 Qz8f3.
Theorem framed_split_attached_table (track:bool) {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(split_attach lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->split_buffer s h hp live kinds key len ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Low Table Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & ret & z & u & Args & Look & Enter & Alloc & _ & Site & Write & ->).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "nib")(key+n2w 1)%w /\has_word en(strlit "nlen")(len-n2w 1)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni & Ln & Pt & Sz).
pose proof Pool as(out0 & dst0 & sec0 & Hp0 & _ & _ & Room0 & _).
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_leaf) M B eq_refl Enter) as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite Hp0 in Ptr;injection Ptr as <-.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])en) by(intros q [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh en z hp ret (path_code _ _ (proj1 M) _ _ Enter) Hp0 Cap Sc Alloc)as(_ & _ & _ & Gl & Away).
assert(Tz:(index_table_frame track) z hdr).
{ apply((transport_index_table_frame track) en z hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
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
exact((framed_branch_attachment_table track) after u h (heap_next hp(n2w 64))(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) br i hp _ (Var Local lf) hdr New (or_introl In) (eq_trans (Old br In) Kind) I Low Tz Addr Leaf Write).
Qed.
End Qz9c7.

Module Qz9c8.
Import Qz9c4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9c7 Qz9c6 Qz9bf Qz8f3.
Lemma framed_split_named_table (track:bool) {F}(start s t:state 64 F) h hp live kinds br lf k l v vl hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->split_local_input s h hp live kinds k l v vl ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_step lf k l v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros M B Site P In Kind Br FB FK (key & len & ptr & size & K & L & V & VL & Buf) Low Table Run.
pose proof(branch_guard s l len (n2w 0) L)as G;unfold split_step in Site,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(take_true _ _ _ _ G)in Run;exact((framed_split_terminal_table track) s t h hp live kinds br v vl ptr size hdr P In Kind Br V VL Low Table Run).
- rewrite(take_false _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ _ _ G))as Side.
eapply((framed_split_attached_table track) start s t h hp live kinds br lf k l v vl key len ptr size hdr);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.


Theorem framed_two_leaf_pool_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start split_body s ->
split_path_pool s h hp live kinds ->
split_local_input s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
split_local_input s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
(index_table_frame track) t hdr.
Proof.
intros M B At Pool First Second Low Table Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
pose proof Pool as(out & dst & sec & H0 & _ & _ & Room & _).
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_branch) M B eq_refl Enter)as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(branch_fresh en z hp val(path_code _ _ (proj1 M) _ _ Enter) H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tz:(index_table_frame track) z hdr).
{ apply((transport_index_table_frame track) en z hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(split_allocated_branch start en z h hp live kinds val M B Enter Pool Alloc) as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Loc:forall name w,name<>strlit "br" ->has_word s name w ->has_word entry name w).
{ intros name w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:has_word entry(strlit "br")hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=split_step (strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=split_step (strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u)) in Tail.
change(reached Qz1e.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br"))))) entry) in Site.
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
pose proof((framed_split_named_table track) start entry x h h0 live0 ks0 hp _ _ _ _ _ hdr M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 Low Tz A)as Tx.
destruct(split_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 A) as(h1 & live1 & ks1 & P1 & R1 & T1' & L1 & Old1 & Keep1).
assert(Bx:has_word x(strlit "br")hp) by(unfold has_word;rewrite L1;exact Br).
assert(X2:split_local_input x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact F2| |exact Keep1];intros name w _ W;unfold has_word;rewrite L1;exact W. }
pose proof((framed_split_named_table track) start x y h h1 live1 ks1 hp _ _ _ _ _ hdr M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 Low Tx B2)as Ty.
destruct(split_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 B2) as(h2 & live2 & ks2 & P2 & R2 & T2 & L2 & Old2 & Keep2).
assert(By:has_word y(strlit "br")hp) by(unfold has_word;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite By in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
exact Ty.
Qed.
End Qz9c8.

Module Qz9c9.
Import Qz9c4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz996 Qz34a Qz995 Qz361 Qz389.
Import Qz8f3.
Theorem framed_split_extension_table (track:bool) {F}(start s t:state 64 F) h hp live kinds nib len child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Ch Valid Le Table Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & Room & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_ext) M B eq_refl Site) as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct Fresh as(_ & _ & _ & Gl & Away).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Away;left;lia].
Qed.
Definition split_extension_table {F} := @framed_split_extension_table true F.
Theorem framed_tail_split_extension_table (track:bool) {F}(start s t:state 64 F) h hp live kinds x y z nib len child ret hdr:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros args call M B At Pool Buf Valid X Y Z Le Table E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:(index_table_frame track) u hdr ->(index_table_frame track) t hdr).
{ intro H;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E.
destruct(clock s=?0) eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _) in E;[discriminate|];injection E as <-;exact H. }
unfold args in A;cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
apply End;exact((framed_split_extension_table track) start entry u h hp live kinds nib len child ret hdr M B Site Pool Buf N Len Ch Valid Le Table Run).
Qed.


Theorem framed_leaf_split_end_table (track:bool) {F}(start s t:state 64 F) h hp live kinds nib pl child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_end s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib pl ->live_child live child ->has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")child ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Buf Valid X Y Z Le Table E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) child ret Z R) as(-> & ->);exact Table. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
eapply((framed_tail_split_extension_table track) start s t h hp live kinds _ _ _ nib pl child ret hdr M B Side Pool Buf Valid X Y Z Le Table Tail).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
End Qz9c9.

Module Qz9ca.
Import Qz9c4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz9c0 Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c8 Qz9c9 Qz8f3.
Theorem framed_leaf_split_binding_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_bind s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 Low Table E.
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
pose proof((framed_two_leaf_pool_table track) start en z h hp live kinds val hdr M B Enter Pool F1 F2 Low Table Run)as Tz.
destruct(two_leaf_stored_paths start en z h hp live kinds val M B Enter Pool F1 F2 Run) as(-> & next & more & ks & Post & Live & _ & _ & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "ek")ek /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
exact((framed_leaf_split_end_table track) start after u h next more ks ek pl hp ret hdr M B Site Post (Keep ek pl(split_buffer_prefix s h hp live kinds ek el pl Old B1)) (or_intror Live) X Y Z Low Tz End).
Qed.
End Qz9ca.

Module Qz9cb.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2cf Qz535.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9a6 Qz91d Qz2d0 Qz51 Qz55.
Definition push_cursor {F}(u:state 64 F)(parent key level len:word 64):=
has_word u top_key parent /\has_word u(strlit "key")key /\has_word u(strlit "level")level /\has_word u(strlit "klen")len.
Theorem extension_delete_prefix_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start delete_prefix_binding s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(delete_prefix_binding,s)=(None,t) ->
(has_word t(strlit "res")node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->has_word s k w ->has_word t k w) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
push_cursor u parent key level len /\evaluate(allocating_push true,u)=(None,z) /\t=leave_local s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & mid & last & Args & Look & Enter & Run & _ & Site & Arm & ->).
pose proof(path_code _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(normal_bind_clock _ _ _ _ _ _ _ E)as Tick.
assert(Call:Qz81.entry_call s(strlit "common_prefix_length")insertion_prefix_args pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(insertion_matched_prefix s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl & -> & Bsl & Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in * end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
destruct(split_read_frame s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE)as(P & _).
assert(T:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Table (N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u delete_match_guard=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,delete_match_guard;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if (pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then (n2w 1:word 64) else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold extension_choice in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(take_true _ _ _ _ Guard)in Arm.
assert(Nu:has_word u(strlit "node")node)by exact N.
rewrite(assign_from_word _ _ _ _ _ Nu Arm);left.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply leave_word;[congruence|];unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(take_false _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|auto]]]].
Qed.
End Qz9cb.

Module Qz9cc.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Definition ext_delete_arm:=match kind_dispatch with If _ _ (If _ arm _) =>arm|_=>panLang.Skip end.
Theorem extension_delete_arm_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start ext_delete_arm s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall k w,List.In k [strlit "go";strlit "top"] ->has_word s k w ->has_word t k w)) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\push_cursor u parent key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & At1 & R1 & ->).
pose proof(node_field_value s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:has_word a(strlit "node")node)by exact Nd.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At1 R1)as(v & mid & Read2 & Site & Run & ->).
pose proof(node_field_value a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
change(reached origin start delete_prefix_binding en)in Site.
assert(S:has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "node")node /\has_word en(strlit "key")key /\has_word en(strlit "level")level /\has_word en(strlit "klen")len).
{ unfold en,a,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S & L & N & X & Y & Z).
destruct(extension_delete_prefix_cases start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R & _ & _ & P & T & Keep)|(Fit & u & last & A & P & T & N' & Cursor & Call & _)].
- left;split;[repeat(apply leave_word;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w [<-|[<-|[]]] W;repeat(apply leave_word;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last;auto 8].
Qed.
End Qz9cc.

Module Qz9cd.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz8f3 Qz9b9 Qz9cc Qz2d2 Qz6e3.
Definition node_hash_uncached:=match function_body guestFn_node_hash with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem hash_table_via_uncached_from {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->reached root start(function_body guestFn_node_hash)s ->split_path_pool s h hp live kinds ->
live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
(forall u,reached root start node_hash_uncached u ->memory u(node+n2w 24)%w=Word(n2w 0) ->
has_word u(strlit "node")node ->split_path_pool u h hp live kinds ->sponge_block_table u hdr ->
forall fin,evaluate(node_hash_uncached,u)=(Some(panSem.Return ret),fin) ->sponge_block_table fin hdr) ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M At P In Nd T Cold E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(sponge_block_table last hdr);apply(Cold en Next Cell);[unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact P|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;exact T.
Qed.
End Qz9cd.

Module Qz9ce.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz698 Qze0 ProtectedGlobal Qz2b5 Qz7 Qz41c Qz50.
Definition publish_root_digest:=match node_hash_uncached with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem publish_root_digest_table {F}(s t:state 64 F)hdr node dst len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
sponge_block_table s hdr ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst /\memory t(node+n2w 24)%w=Word dst /\sponge_block_table t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Node Dst Len Low Base Fit T E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Nu:has_word u(strlit "node")node)by(unfold has_word;rewrite Lu;exact Node).
assert(Du:has_word u(strlit "h")dst)by(unfold has_word;rewrite Lu;exact Dst).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store)as(_ & W & Away).
destruct(store_keeps_bindings _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
apply(sponge_block_table_frame s v hdr hdr T(N.le_refl _)).
- rewrite Gv;exact(full_globals_sound (strlit "bs") _ (@preserves_key_sound F _ 6) (discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) eq_refl s u None C Hash).
- rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a S H;rewrite Away by(intro Eq;subst a;lia).
exact(keccak_preserves_low_cell s u (RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h")) _ _ dst len a C St Pad Dst Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Fit Hash).
Qed.
End Qz9ce.

Module Qz9cf.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz7ab Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Definition uncached_root_table_from {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start node_hash_uncached s ->split_path_pool s h hp live kinds ->live node ->has_word s(strlit "node")node ->
memory s(node+n2w 24)%w=Word(n2w 0) ->sponge_block_table s hdr ->evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Theorem nonempty_root_digest_table_from {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->uncached_root_table_from root start h hdr ->reached root start nonempty_root_hash s ->
split_path_pool s h hp live kinds ->live node ->has_word s(strlit "root")node ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At Pool In R Out Low Fit T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:sponge_block_table z hdr).
{ apply(hash_table_via_uncached_from root start en z h hp live kinds hdr node val M Enter Pool In N T);[intros u Hit Cell Nu Pu Tu fin X;exact(Cold u fin hp live kinds node val Hit Pu In Nu Cell Tu X)|exact Run]. }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(returning_sequence copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(encoding_return u last (panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:has_word after(strlit "out")dst)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(path_code _ _(proj1 M)_ _ Site)as C.
pose proof(Qz414.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(sponge_block_table_frame after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qz86.globals_check_sound _ copy_globals_env call eq_refl after u None C Copy);reflexivity end.
Qed.
End Qz9cf.

Module Qz9d0.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz159 Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Definition allocate_root_digest:=match node_hash_uncached with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem allocate_root_digest_table {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->sponge_block_table s hdr ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Hp Bound Node Pair Low Base T E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(heap_ptr_at s p)in Gp;unfold heap_ptr_at in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord sponge_state_address));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord sponge_pad_address));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
assert(Tab:sponge_block_table en hdr).
{ apply(sponge_block_table_frame s en hdr hdr T(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Glob,FLOOKUP_UPDATE;reflexivity|exact Dz|intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity]. }
destruct(publish_root_digest_table en fin hdr node hp len ret (eq_trans Cz C) Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt heap_limit);lia) Tab Tail)as(_ & _ & Fini);exact Fini.
Qed.
End Qz9d0.

Module Qz9d1.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz159 Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0 Qz7ab.
Import Qz173 Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->
evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->
exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a & ->);destruct(Y _ eq_refl)as(b & ->);intros[= <- <-];exists a,b;auto.
Qed.
Theorem returning_node_rlp_view_from {F} (root:prog 64)(start s t:state 64 F)node ret:
mapped start ->reached root start(function_body guestFn_node_rlp)s ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\
((memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s) \/
exists en z rv,reached root start(function_body guestFn__node_rlp_fill)en /\has_word en(strlit "node")node /\
en=set_locals (locals en)(dec_clock s) /\memory en(node+n2w 8)%w=Word(n2w 0) /\
evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) /\
memory t=memory z /\globals t=globals z /\memaddrs t=memaddrs z).
Proof.
intros M At Nd E;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 8)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 8 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in *;destruct(guarded_returns entry last g early later ret eq_refl Run)as(w & G & More)end.
assert(K:has_word entry(strlit "cached")cached)by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Eq;injection G as <-.
2:{ destruct(return_pair_words entry last (Var Local(strlit "cached"))(leaf_field 16)ret ltac:(intros v B;cbn[eval]in B;rewrite K in B;injection B as <-;eauto) (scalar_load_word entry _) More)as(a & b & -> & ->);exists a,b;split;[reflexivity|left;auto]. }
apply bool_decide_spec in Eq;subst cached.
lazymatch type of More with context[evaluate(Seq ?test (Seq ?call ?end_),_)]=>
change(evaluate(Seq test(Seq call end_),entry)=(Some(panSem.Return ret),last))in More;
destruct(returning_sequence test _ entry last ret eq_refl More)as(u & Test & More2);
assert(Same:u=entry)by(exact(mpt_fail_guard _ _ entry u C Test));subst u;
destruct(returning_sequence call end_ entry last ret eq_refl More2)as(mid & Fill & End)
end.
destruct(ordinary_call_exit _ _ _ _ _ Fill Logic.I)as(args & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
assert(N:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
cbn[extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(function_body guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Site with reached _ _ (Seq ?test _) _=>assert(Skip:evaluate(test,entry)=(None,entry))by(rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity)end.
assert(Path:reached root start(function_body guestFn__node_rlp_fill)(set_locals ls(dec_clock entry))).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Skip]|apply seq_right_run;exact Test]|apply seq_left_run]|].
apply called_run with(rt:=sh);exists[ValWord node];split;[cbn[extra.OPT_MMAP eval];rewrite N;reflexivity|];split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Fill)]. }
unfold lookup_code in Look;change(code entry)with(code s)in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
destruct(return_pair_words _ last (leaf_field 8)(leaf_field 16)ret (scalar_load_word _ _)(scalar_load_word _ _) End)as(a & b & -> & ->).
exists a,b;split;[reflexivity|right];eexists _,z,rv;split;[exact Path|];repeat first[exact Body|exact Cell|split|reflexivity].
Qed.
End Qz9d1.

Module Qz9d2.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz159 Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0 Qz7ab.
Definition returned_root_encoding_from {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start(function_body guestFn_node_rlp)s ->split_path_pool s h hp live kinds ->
live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\heap_ptr_at t next /\
w2n hdr<=w2n next /\w2n next<=w2n heap_limit /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\sponge_block_table t hdr.
Theorem uncached_table_from_encoding_from {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->returned_root_encoding_from root start h hdr ->uncached_root_table_from root start h hdr.
Proof.
intros M Low Enc s t hp live kinds node ret At Pool In Nd Cell T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Enc en z hp live kinds node val Enter Pool In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite frame_slot_offset;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(allocate_root_digest_table after last hdr node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End Qz9d2.

Module Qz9d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qz956 Qz8f Qz1c6 Qz1c4.
Import Qz957 Qz282 Qz968 Qz5f3.
Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
End Qz9d3.

Module Qz9d4.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz332.
Definition encoding_site(p:prog 64):=match p with Dec k One (panLang.Load One _) _=>bool_decide(k=strlit "cached")|_=>false end.
Lemma encoding_excluded:forallb(excluded_entry encoding_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma encoding_outside_writers:forallb(excluded_entry encoding_site Qz332.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_encoding {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site encoding_site early_calls a=true ->encoding_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ encoding_excluded _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem encoding_runtime_layout {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
encoding_site p=true ->reached Qz1e.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u) /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_encoding first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_encoding sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_encoding sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
split;[|exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3)].
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ encoding_site encoding_outside_writers Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qz9d4.

Module Qz9d5.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz159 Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0 Qz7ab.
Import Qz173 Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Definition root_encoding_layout {F}(s:state 64 F)hdr:=exists hp,heap_ptr_at s hp /\w2n hdr<=w2n hp /\w2n hp<=w2n heap_limit /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier /\sponge_block_table s hdr.
Lemma encoding_layout_frame {F}(s t:state 64 F)hdr:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->root_encoding_layout s hdr ->root_encoding_layout t hdr.
Proof.
intros Mem Gl Dom (hp & Hp & Low & Fit & Scr & Tab);exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact Hp|split;[exact Low|split;[exact Fit|split]]].
- unfold keccak_scratch_layout in *;rewrite Gl;exact Scr.
- apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
Qed.
Theorem root_encoding_via_fill_from {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->
(forall s hp live kinds,reached root start(function_body guestFn_node_rlp)s ->split_path_pool s h hp live kinds ->
w2n hp<=w2n heap_limit /\keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier) ->
(forall en z hp live kinds node rv,reached root start(function_body guestFn__node_rlp_fill)en ->
split_path_pool en h hp live kinds ->live node ->has_word en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
root_encoding_layout en hdr ->evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->root_encoding_layout z hdr) ->
returned_root_encoding_from root start h hdr.
Proof.
intros M Low Init Fill s t hp live kinds node ret At Pool In Nd T E.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
assert(Initial:root_encoding_layout s hdr).
{ destruct(Init s hp live kinds At Pool)as(Cap & Scratch);destruct Pool as(o & d & sec & Hp & _ & _ & Floor & _).
exists hp;repeat first[assumption|split|lia]. }
assert(Result:root_encoding_layout t hdr).
{ destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- exact(encoding_layout_frame s t hdr Mem Gl Dom Initial).
- apply(encoding_layout_frame z t hdr Mem Gl Dom);apply(Fill en z hp live kinds node rv Ent);[rewrite Same;exact Pool|exact In|exact N|exact Miss|rewrite Same;exact Initial|exact Run]. }
destruct Result as(next & Facts);exists ptr,len,next;auto.
Qed.
End Qz9d5.

Module Qz9d6.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cf Qz9b1 Qz9b9 Qz6e3.
Theorem index_root_table_from {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->uncached_root_table_from origin start h hdr ->reached origin start(function_body guestFn_mpt_root)s ->
indexed_path_graph s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At (hp & out & scratch & root & sec & live & kinds & Hp & Hs & K & Room & Lo & Kl & High & (Cell & Secure) & Blocks & Graph & Valid & Paths & Height) H O Low Fit T E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_frame s t h dst ret C H Cell O Fit E)as(G & Before).
apply(sponge_block_table_frame s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
assert(Pool:split_path_pool s h hp live kinds)by(exists out,scratch,sec;repeat first[assumption|split]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Stored & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:has_word en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(take_false _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(nonempty_root_digest_table_from origin start en last h hp live kinds hdr root dst ret M Cold Next Pool In R O Low Fit T Run).
Qed.
End Qz9d6.

Module Qz9d7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz67 Qz173 Qz906 Qz905 Qz4f7 Qz38a Qz4f Qz956 Qz932 Qz8f3 Qz159 Qz76 Qz18 Qz81 Qzef Qz4a Qz7 Qz197 Qz389 Qz3ab Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import Qz9d3 Qz96f Qz968 Qz282 Qz4d Qz4f6 Qz8f Qz1c6 Qz51 Qz378 Qz86.
Local Opaque evaluate guest_table.
Theorem empty_index_builder_frame {F}(s t:state 64 F) mark dst ret:
mapped s ->heap_ptr_at s mark ->w2n mark<=w2n heap_limit ->has_word s(strlit "n")(n2w 0) ->
has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t mark /\(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n mark ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M Hp Cap Zero Dest Fit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(av & pc & ls & rt & v & z & last & _ & Look & Get & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s))z (Var Global(strlit "heap_ptr"))mark v Hp Get)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & b & ps & sh & h & fin & end_ & [= <-] & L & New & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h (proj1 M) Hp Cap R S New)as((-> & Room & Limit & G & Keep) & Handle).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & final & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
assert(I:has_word head(strlit "i")(n2w 0))by reflexivity.
assert(N:has_word head(strlit "n")(n2w 0))by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Zero).
assert(Skip:evaluate(index_loop,head)=(None,head)).
{ change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,head)=(None,head)).
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite I,N;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate,Skip in Phase.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ head final ret eq_refl Phase)as(after & Root & Rest).
assert(Mh:has_word head(strlit "m")mark)by(unfold head,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Dh:has_word head(strlit "out")dst)by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Dest).
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(C:code head=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 M)).
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(root_entry:=st)in * end.
destruct(empty_index_root_frame root_entry mid mark dst value C eq_refl (proj1 Handle) eq_refl Fit Call)as(Gl & Before).
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ final ret eq_refl Rest)as(released & Release & End).
assert(Mark:has_word (set_locals(locals head)mid)(strlit "mark")mark)by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(release_mark_effect (set_locals(locals head)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released final (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(FLOOKUP(globals released)(strlit "heap_ptr")=Some(ValWord mark));rewrite Gr,FLOOKUP_UPDATE;reflexivity|split].
- intros k Ne;change(FLOOKUP(globals released)k=FLOOKUP(globals s)k);rewrite Gr,FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=k))eqn:SameKey;[congruence|].
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k);rewrite Gl;change(FLOOKUP(globals fin)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE,SameKey;reflexivity.
- intros a Old Low;change(memory released a=memory s a);rewrite Mem;change(memory mid a=memory s a);rewrite Before by exact Low;apply Keep;left;lia.
Qed.
End Qz9d7.

Module Qz9d8.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cf Qz9b1 Qz9b9 Qz6e3.
Import Qz9d6 Qz9d7 Qz890 Qz4f6 Qz8f Qz9d3 Qz173 Qz968 Qz282.
Theorem index_root_tail_table_from {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->uncached_root_table_from origin start h hdr ->reached origin start index_root_tail s ->
indexed_path_graph s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At Graph Mh Dh Mark Low Fit T E.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ s t ret eq_refl E)as(after & Root & Rest).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(function_body guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists [ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(returned_discard_has_clock _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(index_root_table_from origin start _ mid h hdr dst value M Cold Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ t ret eq_refl Rest)as(released & Release & End).
destruct(release_mark_effect (set_locals(locals s)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released t (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(sponge_block_table_frame (set_locals(locals s)mid) released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End Qz9d8.

Module Qz9d9.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz159 Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0 Qz7ab.
Import Qz173 Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8 Qz9b1.
Import Qz630 Qze3.
Definition indexed_encoding_fill_at {F}(start:state 64 F)h hdr (en:state 64 F):=forall z hp live kinds node rv,
reached Qz1e.entry_call start(function_body guestFn__node_rlp_fill)en ->
split_path_pool en h hp live kinds ->live node ->has_word en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
root_encoding_layout en hdr ->evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->root_encoding_layout z hdr.


Theorem timed_root_tail_via_fills {F}(start s t:state 64 F)h hdr dst mark ret lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
(forall en,lower<=clock en ->indexed_encoding_fill_at start h hdr en) ->
reached Qz1e.entry_call start index_root_tail s ->indexed_path_graph s h ->
has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->sponge_block_table t hdr.
Proof.
intros M Base Low Fill At Graph H O Mark D Fit T E Time.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(index_root_tail_table_from index_root_tail s s t h hdr dst mark ret Ms);try assumption;[|apply reached_root].
apply(uncached_table_from_encoding_from index_root_tail s h hdr Ms Low).
apply(root_encoding_via_fill_from index_root_tail s h hdr Ms Low).
- intros u hp live kinds P (o & d & sec & Ptr & Rest).
destruct(encoding_runtime_layout start u (function_body guestFn_node_rlp) M Base eq_refl (reached_trans _ _ _ _ _ _ At P))as((next & Hp & _ & Cap) & Scr).
rewrite Ptr in Hp;injection Hp as <-;auto.
- intros en z hp live kinds node rv Site Pool Member N Miss Layout Run.
pose proof(reached_exit_clock _ _ _ _ Site)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Fill en ltac:(lia) z hp live kinds node rv (reached_trans _ _ _ _ _ _ At Site) Pool Member N Miss Layout Run).
Qed.
End Qz9d9.

Module Qz9da.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Definition insert_set_call:=match setter_update_arm with If _ _ p=>p|_=>panLang.Skip end.
End Qz9da.

Module Qz9db.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz89 Qz5f2 Qz55 Qz337 Qz380 Qz81 Qz1c Qz7c Qz19 Qz1c5 Qz8c Qz5f3 Qz920.
Import Qz94b Qz936 Qz64 Qzb3 Qz5f4 Qz365 Qzf Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.
Import Qz8f Qz51 Qz173.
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
End Qz9db.

Module Qz9dc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz89 Qz5f2 Qz55 Qz337 Qz380 Qz81 Qz1c Qz7c Qz19 Qz1c5 Qz8c Qz5f3 Qz920.
Import Qz94b Qz936 Qz64 Qzb3 Qz5f4 Qz365 Qzf Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.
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
End Qz9dc.

Module Qz9dd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz89 Qz5f2 Qz55 Qz337 Qz380 Qz81 Qz1c Qz7c Qz19 Qz1c5 Qz8c Qz5f3 Qz920.
Import Qz94b Qz936 Qz64 Qzb3 Qz5f4 Qz365 Qzf Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.
Import Qz8f Qz51 Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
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
End Qz9dd.

Module Qz9de.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.
Import Qz9b5 Qz9b2 Qz9b1.
Lemma path_result_at_writeback {F}(s:state 64 F) h r:
has_word s(strlit "m")h ->has_word s(strlit "root")r ->path_returned_root s h r ->path_replacement s h.
Proof. intros H R Own;exists r;auto. Qed.
Lemma path_delete_empty_update {F}(start s t:state 64 F) h:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->indexed_path_graph s h ->
evaluate(setter_delete,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qz9de.

Module Qz9df.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Theorem path_leaf_result {F}(start s t:state 64 F) h nib nlen ptr len ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_leaf)s ->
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
End Qz9df.

Module Qz9e0.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.
Import Qz9b4 Qz9b5 Qz9df Qz916.
Import asm.
Definition row_buffer {F}(s:state 64 F) h:=exists key len level,has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\w2n level<=w2n len /\indexed_buffer s h key len.
Definition null_leaf_args:list(exp 64):=[Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")];Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")];Var Local(strlit "vptr");Var Local(strlit "vlen")].
Theorem assigning_path_leaf {F}(start s t:state 64 F) h dst:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
row_buffer s h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
exists r,has_word t dst r /\path_returned_root t h r.
Proof.
intros M B Site (key & len & level & K & L & Lv & Bound & Buffer) E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qz9e0.

Module Qz9e1.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz9e0 Qz9b4 Qz9b1 Qz9b5.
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
Definition path_null_row_step {F}(start:state 64 F) h p:=forall s t,reached Qz1e.entry_call start p s ->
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
End Qz9e1.

Module Qz9e2.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz976.
Import Qz9e0 Qz9e1 Qz9b5.
Lemma one_path_insertion_row {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
row_buffer s h ->evaluate(While descent_guard insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At Nd Slot Go Own E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(path_null_indexed_row start h M B (dec_clock s) u Site Nd Slot Own Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem path_empty_insertion {F}(start s t:state 64 F) h ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->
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
End Qz9e2.

Module Qz9e3.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9da Qz976.
Import Qz9de Qz9b5 Qz9b4 Qz9b3 Qz9e0 Qz9e2.
Lemma path_insert_empty_update {F}(start s t:state 64 F) h:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->encoded_index_paths s h ->
evaluate(insert_set_call,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qz9e3.

Module Qz9e4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9da.

Import Qz976.
Import Qz9b5 Qz9b3 Qz9de Qz9e3.


Lemma empty_path_arm {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start setter_update_arm s ->has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->
encoded_index_paths s h ->evaluate(setter_update_arm,s)=(None,t) ->path_replacement t h.
Proof.
intros M B Site Handle Root Forest E.
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g) in * end.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate E.
assert(Parent:reached Qz1e.entry_call start(If guard setter_delete insert_set_call)s) by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G)) as At.
destruct(negb _) eqn:Side.
- exact(path_delete_empty_update start s t h M B At Handle Root (encoded_index_paths_valid s h Forest) E).
- exact(path_insert_empty_update start s t h M B At Handle Root Forest E).
Qed.
End Qz9e4.

Module Qz9e5.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz977.
Import Qz978.
Definition index_row_mark(p:prog 64):=match p with DecCall k _ f _ (Seq a _)=>bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word") &&indexed_set_mark a|_=>false end.
Definition index_loop_mark(p:prog 64):=match p with While _ row=>index_row_mark row|_=>false end.
Definition index_spine:=match initialized_index with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition index_spine_mark(p:prog 64):=match p with Seq w _=>index_loop_mark w|_=>false end.
Example indexed_loop_sites:origins_checked index_loop_mark(immediate_mark index_loop_mark)no_origin /\
guest_sites(immediate_mark index_loop_mark)Qz1e.entry_call=[index_spine;index_loop] /\
unique_route[declaration_tail]index_spine_mark initialized_index index_spine.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example index_loop_parents:sole_parent index_row_mark index_loop.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz9e5.

Module Qz9e6.
Import alignment.
Import Qz4a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4 Qz3b8 Qz4f9 Qz94.
Import Qz9a5.
Import Qz99a.
Import Qz535 Qz9a7.
Import Qz9a8 Qz7ab.
Import Qz92b Qz378 Qz34a.
Import Qz9a9 Qz9aa.
Import Qz973 Qz97f.
Import Qz975 Qz9ad Qz9ac Qz9ae Qz9af Qz9b0.
Import Qz976 Qz969 Qz440.
Import Qz974 Qz388 Qz848 Qz9b1 Qz955 Qz3ab Qz389.
Theorem index_encoder_preserves_paths {F}(s t:state 64 F) h dst w ret:
code s=guest_table ->indexed_path_graph s h ->allocated_through(w2n dst+16)(globals s) ->
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "w")w ->evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros C (hp & out & d & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Blocks & Graph & Valid & Paths & AboveKeys)
(hp2 & P2 & _ & Hi) Dst D W E;rewrite Ptr in P2;injection P2 as <-;rewrite Dst in Key;injection Key as <-.
pose proof(w2n_lt hp) as Limit;destruct(rlp_word_output_range s t dst w ret C D W ltac:(lia) E) as(k & B & _ & G & Outside).
destruct(frame_high_paths s t(w2n h+16)(w2n hp)kinds live word_encoder (Some(panSem.Return ret)) ltac:(lia) Blocks NodeLow Paths AboveKeys E ltac:(intros a La;apply Outside;right;lia)) as(New & AboveNew).
exists hp,out,dst,root,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(trie_handle h root sec));[|exact Handle];intros a [->| ->];apply Outside;right;[lia|rewrite frame_slot_offset by lia;lia]|split;[exact Blocks|split;[|exact(conj Valid(conj New AboveNew))]]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);pose proof(proj1 Blocks n In) as Fit;pose proof(NodeLow n In) as Above.
destruct(structural_word_in_block (kinds n)n a ltac:(lia) Edge) as(Lo & _);apply Outside;right;lia.
Qed.
End Qz9e6.

Module Qz9e7.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz976 Qz9e5 Qz978 Qz977 Qz64.
Import Qz9b1 Qz9e6.
Lemma paths_at_set_call {F}(start row st:state 64 F) h i:mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start trie_row row ->
has_word row(strlit "m")h ->has_word row(strlit "i")i ->indexed_path_graph row h ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->
has_word st(strlit "m")h /\indexed_path_graph st h.
Proof.
intros M B Seen H Ix Own (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(installed_index_workspace start row trie_row M B eq_refl Seen) as(dst & _ & Key & Floor).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(index_encoder_preserves_paths entry z h dst i val C Own Floor Key D W Run)].
Qed.
End Qz9e7.

Module Qz9e8.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):
sponge_block_table s hp ->w2n hp<=w2n next -> FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as <-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst guest_table evaluate.
Theorem block_table_at_row_setter input ctxt s0 k row st hdr i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start trie_row row ->has_word row(strlit "i")i ->sponge_block_table row hdr ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->sponge_block_table st hdr.
Proof.
intros D start Seen Ix Own (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
assert(M:mapped (set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(indexed_row_key_below_block input ctxt s0 k row D Seen)as(dst & bs & Key & Bs & Low).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia) Run)as(n & Limit & _ & G & Mem).
apply(block_table_storage_frame row _ hdr hdr bs Own (N.le_refl _) Bs).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals row)(strlit "bs"));rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a High _;apply Mem;right;lia.
Qed.
End Qz9e8.

Module Qz9e9.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz976 Qz979 Qz973 Qz974.
Import Qz97a.
Import Qz9b1 Qz9b2 Qz9af.
Import alignment.
Import Qz9ab Qz9ac Qz92b Qz918.
Import Qz956 Qz282 Qz2d8 Qz9b3 Qz968 Qz967 Qz966.
Lemma setter_entry_handle {F}(s:state 64 F) h k a b c d ls rt:
code s=guest_table ->has_word s k h ->
Qz81.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d] setter_body ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "m")h.
Proof.
intros C H (vs & Args & Look & _);cbn [OPT_MMAP] in Args;change(eval s(Var Local k)) with (FLOOKUP(locals s)k) in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,declmpt_set in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz9e9.

Module Qz9ea.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz8f3.
Lemma indexed_delete_zero_table {F}(s t:state 64 F) hdr:
mapped s ->has_word s(strlit "root")(n2w 0) ->sponge_block_table s hdr ->
evaluate(setter_delete,s)=(None,t) ->sponge_block_table t hdr /\has_word t(strlit "root")(n2w 0).
Proof.
intros M Old Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(proj1 M),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_delete_wrapper entry z v (proj1 M) N Run) as(-> & Mem & G).
split;[|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
apply(sponge_block_table_frame s _ hdr hdr Table (N.le_refl _)).
- exact(G (strlit "bs") ltac:(discriminate)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma indexed_root_store_table {F}(s t:state 64 F) hdr handle newroot ret:
has_word s(strlit "m")handle ->has_word s(strlit "root")newroot ->w2n hdr<=w2n handle ->sponge_block_table s hdr ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros H R Low Table E;destruct(setter_store_trace s t handle newroot ret H R E)as(G & _ & Mem).
apply(sponge_block_table_frame s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;rewrite Mem;destruct(decide(a=handle));[subst a;lia|reflexivity].
Qed.
End Qz9ea.

Module Qz9eb.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz8f3 Qz3ab.
Theorem assign_leaf_block_table {F}(s t:state 64 F) hdr dst args:
code s=guest_table ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")args,s)=(None,t) ->
exists r,has_word t dst r /\sponge_block_table t hdr.
Proof.
intros C (hp & Ptr & Floor & Cap) Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H
| H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with S:One=shape_of ?val |- _=>let w:=fresh "word" in destruct(shaped_one val(eq_sym S)) as(w & ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
destruct(leaf_fresh entry z hp v C Ptr Cap ltac:(intros k In;destruct(Sc k In)as[w H];exists(Word w);exact H) Leaf)as(-> & _ & _ & G & Mem).
exists hp;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
apply(sponge_block_table_frame s _ hdr hdr Table (N.le_refl _)).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Leaf)).
- intros a _ Bound;apply Mem;left;lia.
Qed.
End Qz9eb.

Module Qz9ec.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz9e0 Qz9b4 Qz9b1 Qz9b5.
Import Qz8f3 Qz3ab Qz9eb.
Definition table_null_row_result {F}(t:state 64 F) h:=exists r,has_word t(strlit "result")r /\sponge_block_table t h /\inactive(strlit "go")t.
Lemma table_null_relink {F}(s t:state 64 F) h r:code s=guest_table ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "r")r ->
sponge_block_table s h ->inactive(strlit "go")s ->evaluate(insert_tail,s)=(None,t) ->table_null_row_result t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E) as(u & Write & Rotate).
unfold write_parent_link in Write;pose proof(branch_guard s _ (n2w 0)(n2w 0) Slot) as G.
rewrite(take_true _ _ _ _ G) in Write;rewrite(assign_from_word _ _ _ _ _ R Write) in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry) in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl en t None C Rotate) as Obs.
exists r;split;[unfold has_word;rewrite(framed_sound (strlit "result") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[apply(sponge_block_table_frame en t h h Ready (N.le_refl _));[rewrite (f_equal snd Obs:globals t=globals en);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Rotate))|intros;rewrite(f_equal fst Obs:memory t=memory en);reflexivity]|].
unfold inactive,has_word;rewrite(framed_sound (strlit "go") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition table_null_row_step {F}(start:state 64 F) h p:=forall s t,reached Qz1e.entry_call start p s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->allocated_through(w2n h)(globals s) ->sponge_block_table s h ->
evaluate(p,s)=(None,t) ->table_null_row_result t h.
Lemma table_null_row_decl {F}(start:state 64 F) h k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->
table_null_row_step start h p ->table_null_row_step start h(Dec k sh e p).
Proof.
intros N S G R Next s t At Node Slot Credit Own E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & z & _ & Site & Run & ->).
destruct(Next _ _ Site ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) Credit Own Run) as(r & Res & Ready & Off).
exists r;split;[now apply leave_word|split;[exact Ready|apply leave_word;assumption]].
Qed.
Theorem table_null_indexed_row {F}(start:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->table_null_row_step start h insert_row.
Proof.
intros M B;unfold insert_row,outer_step;cbn [first_loop function_body guestFn__mpt_insert_node body].
do 4 (apply table_null_row_decl;[discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Credit Own E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);
destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")(n2w 0)) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _ (n2w 0)(n2w 0) Nd) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test)) as Leaf.
destruct(assign_leaf_block_table en last h (strlit "r") _ (path_code _ _ (proj1 M) _ _ Leaf) Credit Own Choice) as(r & R & Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
apply(table_null_relink last t h r);[rewrite Code;exact(path_code _ _ (proj1 M) _ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "slot") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "go") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz9ec.

Module Qz9ed.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz976.
Import Qz9e0 Qz9e1 Qz9b5.
Import Qz9ec Qz8f3 Qz3ab.
Lemma one_table_insertion_row {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
allocated_through(w2n h)(globals s) ->sponge_block_table s h ->evaluate(While descent_guard insert_row,s)=(None,t) ->table_null_row_result t h.
Proof.
intros M B At Nd Slot Go Credit Own E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(table_null_indexed_row start h M B (dec_clock s) u Site Nd Slot Credit Own Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem empty_root_insert_table {F}(start s t:state 64 F) h ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")(n2w 0) ->allocated_through(w2n h)(globals s) ->sponge_block_table s h ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t h.
Proof.
intros M B At Nd Credit Own Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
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
destruct(one_table_insertion_row start entry u h M B Site N ltac:(reflexivity) ltac:(reflexivity) Credit Own Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qz9ed.

Module Qz9ee.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9da Qz976.
Import Qz9de Qz9b5 Qz9b4 Qz9b3 Qz9e0 Qz9e2.
Import Qz9ed Qz8f3 Qz3ab.
Lemma root_insert_call_table {F}(start s t:state 64 F) hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_set_call s ->
has_word s(strlit "root")(n2w 0) ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "root")r /\sponge_block_table t hdr.
Proof.
intros M B Site Old Credit Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "root")))with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)eqn:?;try discriminate Args end;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_root_insert_table start entry z hdr v M B Visit N Credit Table Run)as(r & -> & Kept).
exists r;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Kept].
Qed.
End Qz9ee.

Module Qz9ef.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz976 Qz979 Qz973 Qz974.
Import Qz97a.
Import Qz9b1 Qz9b2 Qz9af.
Import alignment.
Import Qz9ab Qz9ac Qz92b Qz918.
Import Qz955 Qz9b3.
Import Qz8f3 Qz3ab Qz8eb Qz17c Qz6ad.
Local Opaque guestAst guest_table evaluate.
Theorem indexed_key_allocation_floor {F}(start st before:state 64 F) handle (hdr:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_body st ->
has_word st(strlit "m")handle ->
allocated_through(w2n hdr)(globals st) ->child_run setter_body st setter_root_site before ->
allocated_through(w2n hdr)(globals before).
Proof.
intros M B Site Hm (hp & Hp & Floor & Bound) Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:has_word entry(strlit "m")handle) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_key_encoding entry z hp n val C Hp Lim En Fit Exec)as(hashed & Room & Ret & _).
destruct Ret as(_ & Next & Cap & _).
eexists;split;[exact Next|split;[|exact Cap]].
change(w2n hdr<=w2n(heap_next hp(n2w(2*key_words hashed n))));lia.
Qed.
End Qz9ef.

Module Qz9f0.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9da.

Import Qz976.
Import Qz9b5 Qz9b3 Qz9de Qz9e3.
Import Qz9ea Qz9ee Qz8f3 Qz3ab Qz9ef Qz924 Qz955 Qz919 Qz979 Qz969 Qz2ac Qz4d Qze0 Qz1c6 Qz934.
Lemma empty_root_arm_table {F}(start s t:state 64 F) hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_update_arm s ->
has_word s(strlit "root")(n2w 0) ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(setter_update_arm,s)=(None,t) ->exists r,has_word t(strlit "root")r /\sponge_block_table t hdr.
Proof.
intros M B Site Root Credit Table E.
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g) in * end.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate E.
assert(Parent:reached Qz1e.entry_call start(If guard setter_delete insert_set_call)s) by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G)) as At.
destruct(negb _) eqn:Side.
- destruct(indexed_delete_zero_table s t hdr (path_mapped _ _ _ _ M At) Root Table E)as(Keep & Key);exists(n2w 0);auto.
- exact(root_insert_call_table start s t hdr M B At Root Credit Table E).
Qed.
End Qz9f0.

Module Qz9f1.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import Qz8e7.
Theorem mpt_initializer_hash_before_index {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists out dst,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n out+40<=w2n dst.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(returned_allocation_prefix mpt_first_allocations _ s t hp ret eq_refl C H Hi E) as Prefix.
destruct(allocation_result mpt_first_allocations hp(globals s)) as[out gs].
destruct Prefix as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence mpt_hash_allocation _ u t ret eq_refl Tail) as(b & Alloc & Next).
destruct(allocate_global_layout u b _ 40 out Cu Ptr Upper eq_refl Alloc) as(Room & High & Al & Gb).
set(after_hash:=heap_next out(n2w 40)) in *.
assert(Hb:heap_ptr_at b after_hash) by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu) as Cb.
destruct(returning_sequence mpt_key_allocation _ b t ret eq_refl Next) as(z & Key & End).
destruct(allocate_global_layout b z _ 16 after_hash Cb Hb High eq_refl Key) as(Room2 & High2 & Al2 & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cb) as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End). }
exists out,after_hash;split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|exact Room]].
Qed.
End Qz9f1.

Module Qz9f2.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza.
Import Qz927 Qz924 Qz44f Qz41a.
Import Qz7c1 Qz935 Qz2f0 Qz31a.
Import Qz953.
Import Qz954 Qz9f1 Qz173 Qz282.
Theorem after_startup_index_hash_order {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->index_workspace_site p=true ->reached Qz1e.entry_call start p u ->
exists out key,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_index_workspace first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_index_workspace sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_index_workspace sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_index_workspace mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_index_workspace mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & rt & v & fin & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn L)as ->.
destruct(mpt_initializer_hash_before_index (set_locals ls(dec_clock d)) fin hp v (proj1 Md) Ptr Hi Run)as(out & key & Hash & Key & Low).
destruct mpt_scratch_checks as(Ch & Sh & _);destruct mpt_index_checks as(Ck & Sk & _).
exists out,key;split;[rewrite(proj2(reached_keeps_key _ _ Ch _ _ _ _ (proj1 Me) Sh T5));exact Hash|split;[rewrite(proj2(reached_keeps_key _ _ Ck _ _ _ _ (proj1 Me) Sk T5));exact Key|exact Low]].
Qed.
End Qz9f2.

Module Qz9f3.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz96d Qz9f2.
Definition hash_before_block {F}(s:state 64 F):=exists out bs,
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs.
Local Opaque guestAst guest_table evaluate.
Theorem indexed_setter_hash_order input ctxt s0 k row st i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start trie_row row ->has_word row(strlit "i")i ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->hash_before_block st.
Proof.
intros D start Seen Ix (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
assert(M:mapped (set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(after_startup_index_hash_order (set_clock k s0) row trie_row M (declaration_base _ _ _ D) eq_refl Seen)as(out & scratch & Hash & K0 & Range).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(indexed_row_key_below_block input ctxt s0 k row D Seen)as(dst & bs & Key & Bs & Low).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia) Run)as(n & Limit & _ & G & Mem).
rewrite Key in K0;injection K0 as <-.
exists out,bs;change(FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs);rewrite G;split;[exact Hash|split;[exact Bs|lia]].
Qed.
End Qz9f3.

Module Qz9f4.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz976 Qz979 Qz973 Qz974.
Import Qz97a.
Import Qz9b1 Qz9b2 Qz9af.
Import alignment.
Import Qz9ab Qz9ac Qz92b Qz918.
Import Qz955 Qz9b3.
Import Qz8f3 Qz3ab Qz8eb Qz17c Qz6ad.
Local Opaque guestAst guest_table evaluate.
Import Qz9e8 Qz9f3 Qz928 Qz44f Qz92a Qz416 Qz414.
Theorem indexed_any_key_table {F}(start st before:state 64 F) handle hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_body st ->
has_word st(strlit "m")handle ->hash_before_block st ->
allocated_through(w2n hdr)(globals st) ->sponge_block_table st hdr ->child_run setter_body st setter_root_site before ->
sponge_block_table before hdr.
Proof.
intros M B Site Hm (out & bs & Hash & Bs & OutSpan) (hp & Hp & Floor & Bound) Table Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:has_word entry(strlit "m")handle) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site)as(Layout & _).
assert(Base:w2n sponge_frontier<=w2n bs).
{ destruct Table as(b & tab & G & _ & Below & _);rewrite Bs in G;injection G as <-;exact Below. }
apply(block_table_storage_frame st _ hdr hdr bs Table (N.le_refl _) Bs).
- assert(Q:keeps_key(strlit "bs")after_init_name (function_body guestFn_mpt_nibble_key)=true)by(vm_compute;reflexivity).
exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (_,entry) C Q _ _ Exec).
- exact(proj1(evaluate_invariants _ _ _ _ Exec)).
- intros a Above Low;set(frame:=word_points_to a(memory st a)).
refine(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out frame C Hp Lim En Fit Layout Hash _ _ _ eq_refl Exec).
+ pose proof(w2n_lt bs);lia.
+ intros x ->;lia.
+ destruct Layout as(_ & _ & _ & _ & StateEnd & PadEnd);unfold hash_permissions;repeat split;intros x -> (Overlap & _);lia.
Qed.
End Qz9f4.

Module Qz9f5.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz954 Qz967 Qz966.
Import Qz977.

Import Qz969.
Import Qz978 Qz5f8 Qz4d Qz1c6 Qze0 Qz970 Qz2d8 Qz8f Qz173.
Import Qz979.
Import Qz976 Qz97a Qz97b Qz974 Qz973.
Import Qz9b1 Qz9b3 Qz9ab Qz9ac.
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


Import Qz9f4 Qz9f3 Qz9f0 Qz9ef Qz9ea Qz8f3 Qz3ab.
End Qz9f5.

Module Qz9f6.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Definition indexed_set_call:=match trie_row with DecCall _ _ _ _ (Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f [Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark trie_row indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz968 Qz9e9 Qz957 Qz9e8 Qz8f3 Qz2ac Qz23 Qz1e Qz3ab Qz450 Qz924 Qz966.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz9f0 Qz890 Qz8f Qz2d8 Qz173.
Import Qz9f5 Qz9f3 Qz9e7 Qz9b1 Qz9b5 Qz978 Qz1c Qz64.
Local Opaque guestAst guest_table evaluate.
End Qz9f6.

Module Qz9f7.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz977 Qz64.
Import Qz9e8 Qz978 Qz8f3.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz5f3.
Import Qz9f6 Qz9f5 Qz9b5 Qz9b1.
Definition table_and_tree {F}(s:state 64 F) hdr h:=indexed_path_graph s h /\sponge_block_table s hdr /\has_word s(strlit "m")h.
End Qz9f7.

Module Qz9f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qz956 Qz8f Qz1c6 Qz1c4.
Import Qz957 Qz282 Qz968 Qz5f3.
Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Import Qz9e4 Qz9e7 Qz9f7 Qz9f5 Qz9b1 Qz955.
End Qz9f8.

Module Qz9f9.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz67.
Import Qz97e Qz97d.
Import Qz5ec Qz5ed.
Import Qz941 Qz89 Qz40 Qz64 Qz55.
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
End Qz9f9.

Module Qz9fa.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz5ec Qz5ed.
Import Qz9b5 Qz9bb Qz9ab Qz378.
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
End Qz9fa.

Module Qz9fb.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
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
End Qz9fb.

Module Qz9fc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
evaluate(setter_delete,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Forest Cell Nz Tag E;assert(Own:path_returned_root s h node).
{ destruct(encoded_index_buffer s h Forest) as(k & len & _ & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & Low & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _);rewrite Cell in R;injection R as <-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qz9fc.

Module Qz9fd.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz997 Qz5ec.
Import Qz941 Qz2d2 Qz337.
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
End Qz9fd.

Module Qz9fe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz89 Qz5f2 Qz55 Qz380 Qz81 Qz1c Qz7c Qz19 Qz1c5 Qz8c Qz5f3 Qz920.
Import Qz94b Qz936 Qzb3 Qz5f4 Qz365 Qzf Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.
Import Qz2b1 Qz9fd Qz2cd Qz2ce Qz337 Qz64.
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
End Qz9fe.

Module Qz9ff.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e.
Import Qz2b5 Qz937.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9da Qz976.
Import Qz997.
Import Qz173 Qz88a Qz8f Qz9fe Qz9db Qz9dc Qz4d Qz389 Qz67 Qzc3.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_set_call s ->
has_word s(strlit "root")node ->node<>n2w 0 ->
evaluate(insert_set_call,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros M B At Old Nz E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_delete s ->
has_word s(strlit "root")node ->node<>n2w 0 ->
evaluate(setter_delete,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros M B At Old Nz E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qz9ff.
