From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0023 ProofBatch0024 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0031 ProofBatch0010 ProofBatch0011 ProofBatch0038 ProofBatch0041 ProofBatch0007 ProofBatch0033 ProofBatch0040 ProofBatch0020 ProofBatch0009 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.

Module Qz780.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz768 Qz77e Qz778 Qz777 Qz77f.
Lemma input_fields_return_value {F}(start s t:state 64 F) si ret:reached Qz1d.entry_call start input_fields s ->
has_word s(strlit "si")si ->evaluate(input_fields,s)=(Some(panSem.Return ret),t) ->ret=ValWord si.
Proof.
intros R Si E;assert(Site:prefix_target return_mark [strlit "si"] input_fields=Some(panLang.Return(loc "si"))) by reflexivity.
destruct(checked_prefix _ _ _ _ Site _ _ _ _ _ R E) as(b & last & At & Slots & Run).
apply returned_expression in Run;change(FLOOKUP(locals b)(strlit "si")=Some ret) in Run;rewrite(Slots _ (or_introl eq_refl)),Si in Run;congruence.
Qed.
Theorem returned_input_binding {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz1d.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word raw /\
(forall bound:word 64,w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound).
Proof.
intros M Site Si Hp Sc Gap Order Fit A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_payload,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(entry:=x) in * end.
assert(P:has_word entry(strlit "p")raw) by reflexivity.
assert(L:has_word entry(strlit "len")n) by reflexivity.
destruct(returned_payload_pointer start entry z raw pl scratch val M Visit P Hp Sc ltac:(lia) Fit Call) as(-> & Raw).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(install:=b) in * end.
assert(SiB:has_word install(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
assert(PlB:has_word install(strlit "pl")pl) by apply bind_same.
pose proof(increment_eval install(strlit "si")si(n2w 0) SiB) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word install u _ (loc "pl") si pl Dest PlB Put) as(_ & W & Rest).

assert(At:reached Qz1d.entry_call start input_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(store_keeps_bindings _ _ _ _ Put) as(Locs & G).
assert(Siu:has_word u(strlit "si")si) by(unfold has_word;rewrite Locs;exact SiB).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) (function_body guestFn_decode_payload) eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
destruct(payload_return_floor entry z pl (ValWord pl) Ms Hp Fit Call) as(hp & Hz & Room & Cap).
assert(Hu:heap_ptr_at u hp) by(unfold heap_ptr_at;rewrite G;exact Hz).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sz).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/ w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Low Earlier Where;apply(input_fields_frame F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Low|destruct Where as[->|];[left;lia|right;assumption]|exact Tail].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
split;[exact(input_fields_return_value start u last si ret At Siu Tail)|].
split;[change(memory last si=panSem.Word pl);rewrite(Keep si Gap ltac:(lia) (or_introl eq_refl));exact W|];split.
- change(memory last pl=panSem.Word raw);rewrite(Keep pl ltac:(lia) ltac:(lia) (or_intror Order)),Rest by(intro Eq;apply(f_equal w2n) in Eq;lia);exact Raw.
- intros bound Room0;exact(decoded_beneficiary_range entry z _ raw n bound (proj1 Ms) L Call Room0).
Qed.
End Qz780.

Module Qz781.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a Qz780.
Definition returned_input_cells {F}(t:state 64 F) ret si pl raw:=ret=ValWord si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word raw.
Lemma cells_at_same_memory {F}(s t:state 64 F) ret si pl raw:memory t=memory s ->returned_input_cells s ret si pl raw ->returned_input_cells t ret si pl raw.
Proof. unfold returned_input_cells;intros ->;auto. Qed.
Lemma declared_return_view {F} k sh e q root (start s t:state 64 F) ret:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v u,eval s e=Some v /\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intros At Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run) as(v & u & Ev & Sh & R & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v2 & u2 & Ev2 & Tail2 & ->);rewrite Ev in Ev2;injection Ev2 as <-;rewrite Tail in Tail2;injection Tail2 as <-;exists v,u;auto.
Qed.
Theorem returned_request_slice {F}(start s t:state 64 F) scratch lo hi rq n base (limit si pl:word 64) ret:
mapped start ->reached Qz1d.entry_call start payload_offsets_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s pl ->
has_word s(strlit "si")si ->has_word s(strlit "np")base ->has_word s(strlit "o_pl")lo ->
has_word s(strlit "o_vh")hi ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")n ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n base+w2n n<=w2n limit ->
evaluate(payload_offsets_site,s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si pl (base+n2w 44)%w /\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Lo Hi Rq Len Gap Order Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
destruct(checked_prefix_path _ _ _ _ payload_after_offset_check _ _ _ _ _ Site E) as(b & last & Path & At & Slots & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
destruct(checked_request_payload s pre scratch lo hi rq n base limit C Sc Lo Hi Rq Len ltac:(pose proof(w2n_lt pl);lia) Room Cut) as(-> & Bound).
assert(Keys:forall k,List.In k request_keys ->forall w,has_word s k w ->has_word b k w) by(intros k InK w Word;unfold has_word;rewrite(Slots k InK);exact Word).
assert(Globals:forall key,call_global_check key(preserves_key key 5) request_offset_prefix=true ->FLOOKUP(globals b)key=FLOOKUP(globals s)key).
{ intros key Check;rewrite <-(f_equal snd Data:globals pre=globals b);exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ Check s pre None C Cut). }
assert(Args:extra.OPT_MMAP(eval b)payload_args=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]).
{ cbn [payload_args extra.OPT_MMAP loc eval].
rewrite(Keys (strlit "np") ltac:(cbn;auto) _ Np),(Keys (strlit "o_pl") ltac:(cbn;auto) _ Lo),(Keys (strlit "o_vh") ltac:(cbn;auto) _ Hi).
change(Some[ValWord(base+(n2w 44+n2w 0))%w;ValWord(hi-n2w 44)%w]=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(returned_input_binding start b last si pl scratch (base+n2w 44)%w (hi-n2w 44)%w ret M At (Keys (strlit "si") ltac:(cbn;auto) _ Si) ltac:(unfold heap_ptr_at;rewrite Globals by reflexivity;exact Hp) ltac:(rewrite Globals by reflexivity;exact Sc) Gap Order Fit Args Run) as(Out & Obj & Raw & Range).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(z & Run2 & Data2);rewrite E in Run2;injection Run2 as <-.
split;[apply(cells_at_same_memory last t _ _ _ _ (f_equal fst Data2));exact(conj Out(conj Obj Raw))|exact(Range limit Bound)].
Qed.
End Qz781.

Module Qz782.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz781 Qz76b Qz76c.
Theorem returned_request_header {F}(start s t:state 64 F) scratch n base (limit si pl:word 64) ret:
mapped start ->reached Qz1d.entry_call start request_payload_declarations s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s pl ->
has_word s(strlit "si")si ->has_word s(strlit "np")base ->has_word s(strlit "nlen")n ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n base+w2n n<=w2n limit ->
evaluate(request_payload_declarations,s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si pl (base+n2w 44)%w /\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Len Gap Order Fit Room E.
destruct(declared_return_view _ _ _ _ _ _ _ _ _ Site E) as(v0 & t0 & Eval0 & Site0 & E0 & Mem0).
destruct(op_returns_word _ _ _ _ Eval0) as(lo & ->).
destruct(declared_return_view _ _ _ _ _ _ _ _ _ Site0 E0) as(v1 & t1 & Eval1 & Site1 & E1 & Mem1).
destruct(op_returns_word _ _ _ _ Eval1) as(hi & ->).
destruct(declared_return_view _ _ _ _ _ _ _ _ _ Site1 E1) as(v2 & t2 & Eval2 & Site2 & E2 & Mem2).
destruct(op_returns_word _ _ _ _ Eval2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Old:forall k w,k<>strlit "o_rq" ->k<>strlit "o_vh" ->k<>strlit "o_pl" ->has_word s k w ->has_word b k w).
{ intros k w X Y Z H;unfold b;apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;congruence]]. }
assert(Lo:has_word b(strlit "o_pl")lo) by(unfold b;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(Hi:has_word b(strlit "o_vh")hi) by(unfold b;apply bind_other;[discriminate|apply bind_same]).
destruct(returned_request_slice start b t2 scratch lo hi rq n base limit si pl ret M Site2 Sc Hp
(Old (strlit "si") _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Si)
(Old (strlit "np") _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Np)
Lo Hi ltac:(apply bind_same) (Old (strlit "nlen") _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Len)
Gap Order Fit Room E2) as(Cells & Range);split;[eapply cells_at_same_memory;[exact(eq_trans Mem0(eq_trans Mem1 Mem2))|exact Cells]|exact Range].
Qed.
Theorem returned_request_coordinates {F}(start s t:state 64 F) p wit si ret:
reached Qz1d.entry_call start request_coordinates s ->code s=guest_table ->has_word s(strlit "p")p ->
has_word s(strlit "si")si ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
evaluate(request_coordinates,s)=(Some(panSem.Return ret),t) ->
exists u last,reached Qz1d.entry_call start request_payload_declarations u /\
evaluate(request_payload_declarations,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals u=globals s /\
has_word u(strlit "si")si /\has_word u(strlit "np")(p+n2w 16)%w /\has_word u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(declared_return_view _ _ _ _ _ _ _ _ _ Site E) as(v & last & A & R & Run & M1).
cbn [eval extra.OPT_MMAP] in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0) in A;injection A as <-.
destruct(declared_return_view _ _ _ _ _ _ _ _ _ R Run) as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st) in * end.
assert(Oe:has_word en(strlit "o_npr")(n2w 16)) by(apply bind_other;[discriminate|exact O]).
assert(We:has_word en(strlit "o_wit")wit) by(apply bind_other;[discriminate|exact W]).
cbn [eval extra.OPT_MMAP] in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n) in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence request_minimum request_payload_declarations bound last2 ret eq_refl Run2) as(u & Gate & Tail).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) request_minimum eq_refl bound u None C Gate) as D.
assert(K:forall key w,has_word bound key w ->has_word u key w) by(intros key w;unfold has_word;rewrite(Qz3e.framed_sound key request_minimum eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply bind_same|apply bind_other;[discriminate|]|assumption].
Qed.
End Qz782.

Module Qz783.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz781 Qz782 Qz76d Qz778.
Theorem returned_allocated_input {F}(start s t:state 64 F) scratch p wit si (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start input_record_allocation s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit ->
evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si (heap_next si(n2w 96)) (p+n2w 60)%w /\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc H P O W Low Fit Bound E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 96) val C eq_refl Alloc) as(h & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Room.
destruct(return_after_store _ _ _ _ _ _ Body) as(a & Put & Tail);destruct(store_keeps_bindings _ _ _ _ Put) as(La & Ga).
assert(Ra:reached Qz1d.entry_call start request_coordinates a) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->has_word s key w ->has_word a key w) by(intros key w Ne V;unfold has_word;rewrite La;apply bind_other;[congruence|exact V]).
assert(Si:has_word a(strlit "si")si) by(unfold has_word;rewrite La;apply bind_same).
destruct(returned_request_coordinates start a last p wit si ret Ra (proj1(path_mapped _ _ _ _ M Ra))
(Keep (strlit "p") _ ltac:(discriminate) P) Si (Keep (strlit "o_npr") _ ltac:(discriminate) O) (Keep (strlit "o_wit") _ ltac:(discriminate) W) Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96)))) by(rewrite Gb,Ga;exact G).
destruct(returned_request_header start b done_ scratch (wit-n2w 16)%w (p+n2w 16)%w limit si (heap_next si(n2w 96)) ret M Rb ltac:(rewrite Globals,FLOOKUP_UPDATE;exact Sc) ltac:(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity) Sb Np Len Low Room Limit Bound Run) as(Cells & Range).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cells;rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-WORD_ADD_ASSOC,word_add_n2w in Range.
split;[apply(cells_at_same_memory done_ _ _ _ _ _ MemLast);exact Cells|exact Range].
Qed.
End Qz783.

Module Qz784.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz783 Qz781.
Theorem returned_outer_input {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start outer_offset_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate(outer_offset_site,s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si (heap_next si(n2w 96)) (p+n2w 60)%w /\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(returning_sequence outer_check outer_bindings s t ret eq_refl E) as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n]) by(cbn [extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(checked_slice_at_caller s a _ scratch (n2w 16) n 2 p limit C Args ltac:(lia) Check Room) as(wit & F0 & F1 & Bound).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) outer_check eq_refl s a _ C Check) as Data.
assert(G:globals a=globals s) by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sc).
assert(Pa:has_word a(strlit "p")p) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "p") outer_check eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached Qz1d.entry_call start outer_bindings a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(declared_return_view _ _ _ _ _ _ _ _ _ Ra Run) as(v & last & Read & R1 & Run1 & M1).
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word a (Var Global(strlit "ssz_offs")) scratch w Sca Read) as First;rewrite F0 in First;injection First as <-.
destruct(declared_return_view _ _ _ _ _ _ _ _ _ R1 Run1) as(val & last2 & Read2 & R2 & Run2 & M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st) in * end.
destruct(scalar_load_word _ _ _ Read2) as(w & ->).
assert(Addr:eval b(offset_destination 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn [eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(read_cell_word b _ _ _ Addr Read2) as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w) in Second;rewrite F1 in Second;injection Second as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Pe:has_word en(strlit "p")p) by(unfold en,b;apply bind_other;[discriminate|apply bind_other;[discriminate|exact Pa]]).
assert(O:has_word en(strlit "o_npr")(n2w 16)) by(unfold en,b;apply bind_other;[discriminate|apply bind_same]).
destruct(returned_allocated_input start en last2 scratch p wit si limit ret M R2 Sca ltac:(change(heap_ptr_at a si);unfold heap_ptr_at;rewrite G;exact Hp) Pe O ltac:(apply bind_same) Low Fit Bound Run2) as(Cells & Range);split;[exact(cells_at_same_memory last2 t _ _ _ _ (eq_trans M1 M2) Cells)|exact Range].
Qed.
End Qz784.

Module Qz785.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import Qz76f Qz784 Qz781.
Theorem returned_input_beneficiary {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start (function_body guestFn_decode_stateless_input) s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate((function_body guestFn_decode_stateless_input),s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si (heap_next si(n2w 96)) (p+n2w 62)%w /\w2n(p+n2w 94)%w+27<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Low Fit Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0)) as C.
destruct(returning_sequence (input_prefix_command 0) (input_prefix_tail 1) s t ret eq_refl E0) as(s1 & H0 & E1).
assert(R1:reached Qz1d.entry_call start (input_prefix_tail 1) s1) by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(returning_sequence (input_prefix_command 1) (input_prefix_tail 2) s1 t ret eq_refl E1) as(s2 & H1 & E2).
assert(R2:reached Qz1d.entry_call start (input_prefix_tail 2) s2) by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(returning_sequence (input_prefix_command 2) (input_prefix_tail 3) s2 t ret eq_refl E2) as(s3 & H2 & E3).
assert(R3:reached Qz1d.entry_call start (input_prefix_tail 3) s3) by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(returning_sequence (input_prefix_command 3) (input_prefix_tail 4) s3 t ret eq_refl E3) as(s4 & H3 & E4).
assert(R4:reached Qz1d.entry_call start (input_prefix_tail 4) s4) by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(returning_sequence (input_prefix_command 4) (input_prefix_tail 5) s4 t ret eq_refl E4) as(s5 & H4 & E5).
assert(R5:reached Qz1d.entry_call start (input_prefix_tail 5) s5) by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(returning_sequence (input_prefix_command 5) (input_prefix_tail 6) s5 t ret eq_refl E5) as(s6 & H5 & E6).
assert(R6:reached Qz1d.entry_call start (input_prefix_tail 6) s6) by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(returning_sequence (input_prefix_command 6) (input_prefix_tail 7) s6 t ret eq_refl E6) as(s7 & H6 & E7).
assert(R7:reached Qz1d.entry_call start (input_prefix_tail 7) s7) by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(passed_ssz_guard_state _ _ _ _ C H0) as(G & ->);destruct(passed_ssz_guard_state _ _ _ _ C H1) as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))) in G;cbn [eval loc] in G;rewrite Len in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64)) with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(assignment_state _ _ _ _ H2) as(v & V & ->);pose proof(increment_eval s(strlit "p")p(n2w 2) P) as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v) in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s) in *.
assert(La:has_word a(strlit "len")n) by(apply bind_other;[discriminate|exact Len]).
destruct(assignment_state _ _ _ _ H3) as(v & V & ->);cbn [eval extra.OPT_MMAP] in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v) in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a) in *.
destruct(passed_ssz_guard_state b _ _ _ C H4) as(_ & ->).
destruct(store_keeps_bindings _ _ _ _ H5) as(L6 & G6);destruct(store_keeps_bindings _ _ _ _ H6) as(L7 & G7).
assert(Lb:has_word s7(strlit "len")(n-n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_same).
assert(Pb:has_word s7(strlit "p")(p+n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_other;[discriminate|apply bind_same]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit) by(rewrite frame_slot_offset by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64)) with 2;lia).
destruct(returned_outer_input start s7 t scratch (p+n2w 2)%w (n-n2w 2)%w si limit ret M R7 ltac:(rewrite G7,G6;exact Sc) ltac:(unfold heap_ptr_at;rewrite G7,G6;exact Hp) Pb Lb Low Fit Bound E7) as(Cells & Range).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cells,Range;auto.
Qed.
End Qz785.

Module Qz786.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Definition host_blob_binding:=match function_body guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
End Qz786.

Module Qz787.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Lemma returning_tail_memory {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Theorem returned_host_beneficiary input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1d.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
returned_input_cells t ret si (heap_next si(n2w 96)) (base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Low Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz7e.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz1d.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(returned_input_beneficiary start entry end_ scratch base (n2w(LENGTH input)) (heap_next base(n2w(LENGTH input)+n2w 8)%w) (heap_next base(n2w(LENGTH input)+n2w 8)%w) ret M EndR (eq_trans Snew Sc) Hnew eq_refl eq_refl ltac:(lia) Limit ltac:(unfold guest_input_length in Space;lia) Run) as(Cells & Range) end.
split;[exact(cells_at_same_memory end_ last _ _ _ _ Mem Cells)|exact Range].
Qed.
End Qz787.

Module Qz788.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz17 Qz5f Qz71 Qz72.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ffi.
Import HostMemory.
Import SourceSemantics.
Import list.
Definition matches_host host(st:ffi_state HostMemory):=ffi_state_oracle st=sourceOracle /\ffi_state_ffi_state st=host.
Lemma mapped_read_matches host st config bytes next response:matches_host host st ->
call_FFI st(SharedMem MappedRead) config bytes=FFI_return next response ->matches_host host next.
Proof.
intros(Oracle & Data) Read;unfold call_FFI in Read;rewrite Oracle,Data in Read;cbn [sourceOracle sharedOracle] in Read.
change(negb(bool_decide(SharedMem MappedRead=ExtCall(strlit [])))) with true in Read;cbn iota in Read.
destruct(readHost _ _) in Read;[|discriminate Read];destruct(_=?_) in Read;[injection Read as <- <-;split;reflexivity|discriminate Read].
Qed.
Lemma shared_load_matches_host host vk key addr nb (s t:state 64 HostMemory) r:matches_host host(panSem.ffi s) ->
sh_mem_load vk key addr nb s=(r,t) ->matches_host host(panSem.ffi t).
Proof.
intros H E;unfold sh_mem_load in E;destruct(nb=?0) in E;destruct(classical_dec _) in E;try solve[injection E as <- <-;exact H].
all:destruct(call_FFI _ _ _ _) eqn:Read in E;injection E as <- <-;first[exact H|eapply mapped_read_matches;[exact H|exact Read]].
Qed.
Definition read_effect (initial:HostMemory) p := forall (s t:state 64 HostMemory) r,mapped s -> matches_host initial(panSem.ffi s) ->
evaluate(p,s)=(r,t) -> successful r -> matches_host initial(panSem.ffi t).
Definition read_call_effect (initial:HostMemory) f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 HostMemory) v,mapped s -> matches_host initial(panSem.ffi s) -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> matches_host initial(panSem.ffi t).
Definition read_env initial allow := forall f,allow f=true -> read_call_effect initial f.
Import finite_map.
Import string.

Definition inert_read (p:prog 64) := match p with
| ShMemLoad _ _ _ _|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint read_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>read_check allow a && read_check allow b
| Dec _ _ _ b|While _ b=>read_check allow b
| DecCall _ _ f _ b=>allow f && read_check allow b
| panLang.Call (Some(None,None)) f _|panLang.Call None f _=>allow f
| panLang.Call (Some(Some(k,key),None)) f _=>allow f
| _=>inert_read p end.
Lemma inert_host_read initial p : inert_read p=true -> read_effect initial p.
Proof.
destruct p;cbn [inert_read];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
try solve[repeat match type of E with context[match eval _ _ with _=>_ end]=>destruct(eval _ _) as[[[addr]| | ]|] eqn:V in E;try solve[injection E as <- <-;exact A] end;destruct(lookup_kvar _ _ _) as[[[w]| | ]|] in E;try solve[injection E as <- <-;exact A];eapply shared_load_matches_host;[exact A|exact E]];
repeat first [solve [injection E as <- <-;exact A]|

match type of E with context [match ?x with _=>_ end]=>destruct x end].
all: injection E as <- <-;destruct v;exact A.
Qed.

Lemma while_host_read initial g b : read_effect initial b -> read_effect initial (While g b).
Proof.
intros P s;remember (clock s) as fuel eqn:K;revert s K;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (bool_decide _);[injection E as <- <-;exact A|].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as Le;cbn [dec_clock clock set_clock] in Le.
destruct o as [exit|];[destruct exit|];try solve [injection E as <- <-;eapply (P (dec_clock s) _ _ M A B);exact Ok || exact I];try solve [injection E as <- <-;contradiction].
all: exact (IH (clock u) ltac:(lia) u eq_refl t r (mapped_preserved _ _ _ _ B M) (P (dec_clock s) _ _ M A B I) E Ok).
Qed.

Lemma read_check_sound initial allow : read_env initial allow -> forall p,read_check allow p=true -> read_effect initial p.
Proof.
intros Env p;induction p;cbn [read_check];try apply inert_host_read;try apply IHp;try (intros Check;apply while_host_read,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact (IHp Check u0 _ _ M A B Ok) end.
- apply Bool.andb_true_iff in Check as [CL CR];destruct (evaluate(p1,st)) as [[r1|] u] eqn:B;[injection E as <- <-;exact (IHp1 CL _ _ _ M A B Ok)|].
exact (IHp2 CR _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 CL _ _ _ M A B I) E Ok).
- apply Bool.andb_true_iff in Check as [CL CR];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 CL _ _ _ M A E Ok)|exact (IHp2 CR _ _ _ M A E Ok)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as [[[[kind key]|] [handler|]]|];try destruct handler as [tag [slot handler]];cbn [inert_read] in Check;try discriminate Check.
all: destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Import finite_map.
Import string.
Definition add_host_reader (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if read_check allow p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_read_env initial allow f : read_env initial allow -> read_env initial (add_host_reader allow f).
Proof.
intros Env;unfold add_host_reader;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (read_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (read_check_sound initial allow Env body Check st t _ M A Run I) end.
Qed.
Definition precheck_helpers:=map strlit ["ssz_fail";"ssz_check_offsets";"host_input_byte";"host_input_le32";"precheck_host_ssz_header"].
Definition host_readers:=fold_left add_host_reader precheck_helpers (fun _=>false).
Lemma host_readers_sound host:read_env host host_readers.
Proof. apply(fold_property add_host_reader (read_env host) (extend_read_env host));intros f Bad;discriminate Bad. Qed.
End Qz788.

Module Qz789.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz788 Qz18b Qz2f5.
Definition precheck_allowed f:=existsb(fun k=>bool_decide(f=k)) precheck_helpers.
Lemma precheck_closed key:forallb(entry_ok key precheck_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem host_precheck_globals {F}(s t:state 64 F) key:code s=guest_table ->evaluate(pre_call,s)=(None,t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(run_keeps_key key precheck_allowed(precheck_closed key)(pre_call,s) C eq_refl _ _ E). Qed.
Theorem host_precheck_input host(s t:state 64 HostMemory):mapped s ->matches_host host(panSem.ffi s) ->
evaluate(pre_call,s)=(None,t) ->matches_host host(panSem.ffi t).
Proof. intros M Matches E;exact(read_check_sound host _ (host_readers_sound host) pre_call eq_refl s t None M Matches E Logic.I). Qed.
End Qz789.

Module Qz78a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Theorem guest_decoder_beneficiary input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1d.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
returned_input_cells t ret si (heap_next si(n2w 96)) (base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Gap Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz1d.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(returned_host_beneficiary input start a t base scratch ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) Gap Fit Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
End Qz78a.

Module Qz78b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Theorem main_decoded_beneficiary input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached Qz1d.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\memory t si=panSem.Word(heap_next si(n2w 96)) /\
memory t(heap_next si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M Site Hp Sc Gap Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz7e.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz1d.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(guest_decoder_beneficiary input start en u base scratch rv M At Hp Sc Gap Fit Al O H Dom Run) as((Eq & Obj & Raw) & Bound);subst rv end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
split;[apply bind_same|exact(conj Obj(conj Raw Bound))].
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
End Qz78b.

Module Qz78c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz774.
Definition ssz_workspace {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\allocated_through(w2n scratch+32)(globals s).
Definition ssz_initial_guard:=match function_body guestFn_ssz_init with Seq g _=>g|_=>panLang.Skip end.
Definition ssz_after_offsets:=match function_body guestFn_ssz_init with Seq _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition ssz_allocation_allow f:=bool_decide(f=strlit "alloc" \/ f=strlit "trap_with").
Lemma ssz_allocations_preserve_offsets:forallb(entry_ok(strlit "ssz_offs")ssz_allocation_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_ssz_workspace {F}(s t:state 64 F) ret:mapped s ->ssz_workspace s ->
evaluate(function_body guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->ssz_workspace t.
Proof.
intros M (old & S & hp & H & Gap & Fit) E.
change(evaluate(Seq ssz_initial_guard (Seq(allocate_global_bytes(strlit "ssz_len_chunk")32)(Seq(allocate_global_bytes(strlit "ssz_offs")64)ssz_after_offsets)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(ssz_initial_guard,s)) as[r a] eqn:Guard in E.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) ssz_initial_guard eq_refl s a r (proj1 M) Guard) as Data.
destruct r as[r|] in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(mapped_preserved _ _ _ _ Guard M) as Ma;destruct(returning_sequence(allocate_global_bytes(strlit "ssz_len_chunk")32) _ a t ret eq_refl E) as(b & First & E1).
destruct(returning_sequence(allocate_global_bytes(strlit "ssz_offs")64) _ b t ret eq_refl E1) as(c & Second & Tail).
destruct(allocate_global_layout a b _ 32 hp (proj1 Ma) ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H) Fit eq_refl First) as(Room1 & Hi1 & _ & G1).
set(scratch:=heap_next hp(n2w 32)) in *;pose proof(mapped_preserved _ _ _ _ First Ma) as Mb.
destruct(allocate_global_layout b c _ 64 scratch (proj1 Mb) ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity) Hi1 eq_refl Second) as(Room2 & Hi2 & _ & G2).
pose proof(mapped_preserved _ _ _ _ Second Mb) as Mc.
assert(Floor:allocated_through(w2n scratch+32)(globals c)) by(exists(heap_next scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(run_keeps_key _ _ ssz_allocations_preserve_offsets (ssz_after_offsets,c) (proj1 Mc) eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(credit_check_sound _ (unrelated_heap_floor _) allocator_only (allocator_heap_floor _) ssz_after_offsets eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End Qz78c.

Module Qz78d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Fixpoint declared_literal key (prior:option(word 64))(ds:list(decl 64)):=match ds with
|[]=>prior
|panLang.Decl _ name e::tail=>declared_literal key (if decide(key=name) then match e with panLang.Const w=>Some w|_=>None end else prior) tail
|_::tail=>declared_literal key prior tail end.
Lemma installed_literal {F} key ds (s t:state 64 F) prior:
(forall w,prior=Some w ->FLOOKUP(globals s)key=Some(ValWord w)) ->
evaluate_decls s ds=Some t ->forall w,declared_literal key prior ds=Some w ->FLOOKUP(globals t)key=Some(ValWord w).
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E w Quote.
- injection E as <-;exact(Before w Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn [declared_literal] in Quote;
try solve[destruct(andb _ _) in E;[refine(IH _ _ _ E w Quote);exact Before|discriminate E]|exact(IH s prior Before E w Quote)].
destruct(eval _ _) as[v|] eqn:V in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
refine(IH _ _ _ E w Quote);cbn [set_globals globals];intros x Lit;rewrite FLOOKUP_UPDATE.
destruct(decide _) as[Same|Different].
+ subst.
lazymatch type of V with eval _ ?e=_=>destruct e;try discriminate Lit end;injection Lit as <-;destruct(decide(m=m));[exact(eq_sym V)|congruence].
+ destruct(decide _) as[Eq|Ne];[congruence|apply Before,Lit].
Qed.
Theorem initial_ssz_offset_literal {F}(s t:state 64 F):
evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord(n2w 0)).
Proof. intro E;refine(installed_literal _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
End Qz78d.

Module Qz78e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Definition after_memory_init(f:funname):=negb(bool_decide(f=strlit "main")).
Example permanent_sponge_checks:
forallb(excluded_entry mem_init_mark after_memory_init)(functions guestAst)=true /\
excludes_site mem_init_mark after_memory_init after_sponge_startup=true /\
check_marks [] after_sponge_startup=true /\writes_other_heap after_sponge_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_sponge_cursor {F}(s a b c:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(first_initializer,s)=(None,a) ->
evaluate(sha_start,a)=(None,b) ->evaluate(sponge_start,b)=(None,c) ->
allocated_through(w2n sponge_frontier)(globals c).
Proof.
intros M Base Mem Sha Sponge.
pose proof(mapped_preserved _ _ _ _ Mem M) as Ma;pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
pose proof(mem_start_pointer s a (proj1 M) Mem) as Hp;rewrite Base in Hp.
pose proof(sha_start_pointer a b _ (proj1 Ma) Hp ltac:(vm_compute;discriminate) Sha) as Hb.
destruct(ordinary_call_exit _ _ _ _ _ Sponge Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "keccak_init")=Some([],(function_body guestFn_keccak_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(keccak_init_layout (set_locals ls(dec_clock b)) z _ val (proj1 Mb) Hb ltac:(vm_compute;discriminate) Call) as(_ & Ptr & _).
exists sponge_frontier;split;[exact Ptr|split;[apply N.le_refl|vm_compute;discriminate]].
Qed.
Theorem transaction_permanent_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
transaction_array_mark p=true ->reached Qz1d.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_arrays first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_arrays sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qz78e.

Module Qz78f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78c Qz78d Qz78e Qz4d1 Qza.
Definition ssz_start:prog 64:=discard "ssz_init" [].
Definition after_ssz_startup:=match after_sponge_startup with Seq _ tail=>tail|_=>panLang.Skip end.
Definition decode_mark:=invokes_name(strlit "decode_host_input").
Definition before_ssz_calls f:=existsb(fun k=>bool_decide(f=k))(map strlit ["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition through_ssz_calls f:=bool_decide(f=strlit "ssz_init")||before_ssz_calls f.
Definition after_ssz_calls(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "ssz_init")).
Example workspace_path_checks:
forallb(excluded_entry decode_mark through_ssz_calls)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_offs")before_ssz_calls)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_offs")after_ssz_calls)(functions guestAst)=true /\
keeps_key(strlit "ssz_offs")after_ssz_calls after_ssz_startup=true /\
forallb(excluded_entry decode_mark Qz5da.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_memory_init after_ssz_startup=true /\
check_marks [] after_ssz_startup=true /\writes_other_heap after_ssz_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma skip_before_decode {F} a b(s dest:state 64 F)p:code s=guest_table ->excludes_site decode_mark through_ssz_calls a=true ->
decode_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C X Mark Visit;destruct(reach_first _ _ _ _ Visit) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 workspace_path_checks) _ _ _ _ C X Tail);congruence|eauto].
Qed.
Theorem decoder_workspace_reached {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->
decode_mark p=true ->reached Qz1d.entry_call s p u ->ssz_workspace u.
Proof.
intros M Base Initial Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_decode first_initializer _ entry u p C eq_refl Mark Tail) as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem) C) as Ca.
destruct(skip_before_decode sha_start _ a u p Ca eq_refl Mark T1) as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha) Ca) as Cb.
destruct(skip_before_decode sponge_start _ b u p Cb eq_refl Mark T2) as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) as Cc.
destruct(skip_before_decode ssz_start after_ssz_startup c u p Cc eq_refl Mark T3) as(d & SSZ & T4).
destruct workspace_path_checks as(_ & Pre & Post & PostSafe & Ex & NoInit & Marks & Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(run_keeps_key _ _ Pre (sponge_start,b) Cb eq_refl _ _ Sponge) as Z3.
pose proof(run_keeps_key _ _ Pre (sha_start,a) Ca eq_refl _ _ Sha) as Z2.
pose proof(run_keeps_key _ _ Pre (first_initializer,entry) C eq_refl _ _ Mem) as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as(hp & Hp & Lo & Hi).
assert(Old:ssz_workspace c) by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n heap_limit);change(2701132496<=w2n hp) in Lo;lia]]).
destruct(ordinary_call_exit _ _ _ _ _ SSZ Logic.I) as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_init")=Some([],(function_body guestFn_ssz_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc Fn Look) as ->.
assert(Mc:mapped c) by(exact(mapped_preserved _ _ _ _ Sponge (mapped_preserved _ _ _ _ Sha (mapped_preserved _ _ _ _ Mem M)))).
destruct(initialized_ssz_workspace (set_locals ls2(dec_clock c)) z rv Mc Old Run) as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cc) as Cz.
set(d:=set_locals(locals c)z) in T4.
exists scratch;split;[rewrite(proj2(reached_keeps_key _ _ Post after_ssz_startup d p u Cz PostSafe T4));exact Sc|].
refine(runtime_heap_floor after_ssz_startup d (w2n scratch+32) Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_ssz_startup d q y Cz NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz78f.

Module Qz790.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78f Qz6eb Qz6ea Qz78e Qz431.
Definition decoder_call_exclusion:=forallb(excluded_entry decode_mark after_memory_init)(functions guestAst)=true.
Lemma checked_decoder_exclusion:decoder_call_exclusion.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded {F} p(s u:state 64 F):code s=guest_table ->excludes_site decode_mark after_memory_init p=true ->
reached p s input_call u ->False.
Proof. intros C X R;pose proof(excluded_reach _ _ checked_decoder_exclusion _ _ _ _ C X R) as Bad;discriminate Bad. Qed.
Definition decoder_observes_ffi(p:prog 64):=forall F(s u:state 64 F),mapped s ->reached p s input_call u ->panSem.ffi u=panSem.ffi s.
Lemma observe_seq_right p q:excludes_site decode_mark after_memory_init p=true ->host_check startup_host_allow p=true ->
decoder_observes_ffi q ->decoder_observes_ffi(Seq p q).
Proof.
intros X Safe Tail F s u M R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst;[exfalso;eapply decoder_excluded;[exact(proj1 M)|exact X|exact More]|].
match goal with Run:evaluate(p,s)=(None,?a) |- _=>exact(eq_trans(Tail F a u (mapped_preserved _ _ _ _ Run M) More)(host_check_sound _ _ (startup_host_sound (panSem.ffi s)) p Safe s a None M eq_refl Run Logic.I)) end.
Qed.
Lemma observe_declaration k sh e q:decoder_observes_ffi q ->decoder_observes_ffi(Dec k sh e q).
Proof.
intros Tail F s u M R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of More with reached _ ?st _ _=>exact(Tail F st u M More) end.
Qed.
Lemma observe_alloc k sh args q:decoder_observes_ffi q ->decoder_observes_ffi(DecCall k sh(strlit "alloc")args q).
Proof.
intros Tail F s u M R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:Qz7e.entry_call s _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u (proj1 M) (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ (proj1 M) En eq_refl) More) end end.
- lazymatch goal with En:Qz7e.entry_call s _ _ ?pc _ _ |- _=>
destruct En as(vs & Args & Look & _);rewrite(proj1 M) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as Eq;subst pc end.
lazymatch goal with Run:evaluate(function_body guestFn_alloc,?st)=(Some(panSem.Return ?v),?z) |- _=>lazymatch type of More with reached _ ?bound _ _=>exact(eq_trans(Tail F bound u (mapped_preserved _ _ _ _ Run M) More)(alloc_return_ffi st z v (proj1 M) Run)) end end.
Qed.
Lemma input_call_observes_ffi:decoder_observes_ffi input_call.
Proof.
intros F s u M R;destruct(reach_first _ _ _ _ R) as[(_ & <-)|(p & t & Edge & More)];[reflexivity|].
inversion Edge;subst.
- match goal with En:Qz7e.entry_call s _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u (proj1 M) (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ (proj1 M) En eq_refl) More) end end.
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark after_memory_init decode_handler=true)|exact More].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root input_call s) Edge)).
Qed.
Lemma observed_main_suffix:decoder_observes_ffi(Seq input_call after_decode).
Proof.
intros F s u M R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(p & t & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- exact(input_call_observes_ffi F _ u M More).
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark after_memory_init after_decode=true)|exact More].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq input_call after_decode) s) Edge)).
Qed.
Theorem main_observes_host:decoder_observes_ffi(function_body guestFn_main).
Proof. repeat first[exact observed_main_suffix|apply observe_seq_right;[reflexivity|vm_compute;reflexivity|]|apply observe_alloc|apply observe_declaration]. Qed.
End Qz790.

Module Qz791.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz78f.
Example decoder_init_exclusion:forallb(excluded_entry decode_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_writer_exclusion:forallb(excluded_entry decode_mark Qz43b.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_decoder_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
decode_mark p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach decode_mark init_only decoder_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel decode_mark decoder_writer_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.
End Qz791.

Module Qz792.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz74c.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(excluded_entry transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz792.

Module Qz793.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz769 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Lemma declared_data_view {F} k sh e q root(start s t:state 64 F) ret:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v u,eval s e=Some v /\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\memory_globals t=memory_globals u.
Proof.
intros R Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & u & Ev & Body & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R Run) as(v2 & u2 & Ev2 & Sh & At & Body2).
rewrite Ev in Ev2;injection Ev2 as <-;exists v,u;auto.
Qed.
Lemma payload_offset_context {F}(start s t:state 64 F) si np len ret:
reached Qz1d.entry_call start request_payload_declarations s ->has_word s(strlit "si")si ->has_word s(strlit "np")np ->
has_word s(strlit "nlen")len ->evaluate(request_payload_declarations,s)=(Some(panSem.Return ret),t) ->
exists u last lo vh rq,reached Qz1d.entry_call start payload_offsets_site u /\evaluate(payload_offsets_site,u)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals u=globals s /\has_word u(strlit "si")si /\has_word u(strlit "np")np /\has_word u(strlit "nlen")len /\
has_word u(strlit "o_pl")lo /\has_word u(strlit "o_vh")vh /\has_word u(strlit "o_rq")rq.
Proof.
intros Site Si Np Len E;destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site E) as(v0 & t0 & V0 & R0 & E0 & D0);destruct(op_returns_word _ _ _ _ V0) as(lo & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R0 E0) as(v1 & t1 & V1 & R1 & E1 & D1);destruct(op_returns_word _ _ _ _ V1) as(vh & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 E1) as(v2 & t2 & V2 & R2 & E2 & D2);destruct(op_returns_word _ _ _ _ V2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?u)=_=>exists u,t2,lo,vh,rq end.
split;[exact R2|];split;[exact E2|];split;[exact(eq_trans D0(eq_trans D1 D2))|];split;[reflexivity|].
repeat split;repeat first[apply bind_same|apply bind_other;[discriminate|]|assumption].
Qed.
End Qz793.

Module Qz794.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz793 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Definition stateless_decoder_body:=function_body guestFn_decode_stateless_input.
Theorem outer_decoder_context {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start stateless_decoder_body s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists u,reached Qz1d.entry_call start outer_offset_site u /\evaluate(outer_offset_site,u)=(Some(panSem.Return ret),t) /\globals u=globals s /\
has_word u(strlit "p")(p+n2w 2)%w /\has_word u(strlit "len")(n-n2w 2)%w /\w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0)) as C.
destruct(returning_sequence (input_prefix_command 0) (input_prefix_tail 1) s t ret eq_refl E0) as(s1 & H0 & E1).
assert(R1:reached Qz1d.entry_call start (input_prefix_tail 1) s1) by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(returning_sequence (input_prefix_command 1) (input_prefix_tail 2) s1 t ret eq_refl E1) as(s2 & H1 & E2).
assert(R2:reached Qz1d.entry_call start (input_prefix_tail 2) s2) by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(returning_sequence (input_prefix_command 2) (input_prefix_tail 3) s2 t ret eq_refl E2) as(s3 & H2 & E3).
assert(R3:reached Qz1d.entry_call start (input_prefix_tail 3) s3) by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(returning_sequence (input_prefix_command 3) (input_prefix_tail 4) s3 t ret eq_refl E3) as(s4 & H3 & E4).
assert(R4:reached Qz1d.entry_call start (input_prefix_tail 4) s4) by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(returning_sequence (input_prefix_command 4) (input_prefix_tail 5) s4 t ret eq_refl E4) as(s5 & H4 & E5).
assert(R5:reached Qz1d.entry_call start (input_prefix_tail 5) s5) by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(returning_sequence (input_prefix_command 5) (input_prefix_tail 6) s5 t ret eq_refl E5) as(s6 & H5 & E6).
assert(R6:reached Qz1d.entry_call start (input_prefix_tail 6) s6) by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(returning_sequence (input_prefix_command 6) (input_prefix_tail 7) s6 t ret eq_refl E6) as(s7 & H6 & E7).
assert(R7:reached Qz1d.entry_call start (input_prefix_tail 7) s7) by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(passed_ssz_guard_state _ _ _ _ C H0) as(G & ->);destruct(passed_ssz_guard_state _ _ _ _ C H1) as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))) in G;cbn [eval loc] in G;rewrite Len in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64)) with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(assignment_state _ _ _ _ H2) as(v & V & ->);pose proof(increment_eval s(strlit "p")p(n2w 2) P) as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v) in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s) in *.
assert(La:has_word a(strlit "len")n) by(apply bind_other;[discriminate|exact Len]).
destruct(assignment_state _ _ _ _ H3) as(v & V & ->);cbn [eval extra.OPT_MMAP] in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v) in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a) in *.
destruct(passed_ssz_guard_state b _ _ _ C H4) as(_ & ->).
destruct(store_keeps_bindings _ _ _ _ H5) as(L6 & G6);destruct(store_keeps_bindings _ _ _ _ H6) as(L7 & G7).
assert(Lb:has_word s7(strlit "len")(n-n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_same).
assert(Pb:has_word s7(strlit "p")(p+n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_other;[discriminate|apply bind_same]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit) by(rewrite frame_slot_offset by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64)) with 2;lia).
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];auto.
Qed.
End Qz794.

Module Qz795.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz794 Qz82.
Definition stateless_input_bytes input (start final:state 64 HostMemory) base scratch:=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists entry last ret,reached Qz1d.entry_call start stateless_decoder_body entry /\
evaluate(stateless_decoder_body,entry)=(Some(panSem.Return ret),last) /\memory final=memory last /\
has_word entry(strlit "p")base /\has_word entry(strlit "len")(n2w(LENGTH input)) /\
FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\heap_ptr_at entry si /\
input_window entry base input 0 (guest_input_length input) /\
w2n scratch+32<=w2n base /\w2n base+guest_input_length input+8<=w2n si /\w2n si<=w2n heap_limit /\guest_input_length input<=134217712.
Theorem returning_input_bytes input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1d.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
stateless_input_bytes input start t base scratch.
Proof.
intros M R Hp Sc Low Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(returned_input_bytes input base en z val C Hp Al BE Oracle Host Dom Call)) as Bytes;destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz7e.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz1d.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End Qz795.

Module Qz796.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz793 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz82 Qz81 Qz7f Qz48 Qz4c.
Import GasLimit.
Theorem checked_outer_input {F} input (start s t:state 64 F) scratch p n (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start stateless_decoder_body s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) -> w2n scratch+8<dimword 64 ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
input_window s p input 0 (w2n n) ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
request_start input=18 /\ exists u,reached Qz1d.entry_call start outer_offset_site u /\ evaluate(outer_offset_site,u)=(Some(panSem.Return ret),t) /\
globals u=globals s /\has_word u(strlit "p")(p+n2w 2)%w /\has_word u(strlit "len")(n-n2w 2)%w /\
w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit /\
(forall a,a<>scratch ->a<>(scratch+n2w 8)%w ->memory u a=memory s a).
Proof.
intros M R0 Sc Scratch P Len Room Bytes E0;pose proof(proj1(path_mapped _ _ _ _ M R0)) as C.
destruct(returning_sequence (input_prefix_command 0) (input_prefix_tail 1) s t ret eq_refl E0) as(s1 & H0 & E1).
assert(R1:reached Qz1d.entry_call start (input_prefix_tail 1) s1) by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(returning_sequence (input_prefix_command 1) (input_prefix_tail 2) s1 t ret eq_refl E1) as(s2 & H1 & E2).
assert(R2:reached Qz1d.entry_call start (input_prefix_tail 2) s2) by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(returning_sequence (input_prefix_command 2) (input_prefix_tail 3) s2 t ret eq_refl E2) as(s3 & H2 & E3).
assert(R3:reached Qz1d.entry_call start (input_prefix_tail 3) s3) by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(returning_sequence (input_prefix_command 3) (input_prefix_tail 4) s3 t ret eq_refl E3) as(s4 & H3 & E4).
assert(R4:reached Qz1d.entry_call start (input_prefix_tail 4) s4) by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(returning_sequence (input_prefix_command 4) (input_prefix_tail 5) s4 t ret eq_refl E4) as(s5 & H4 & E5).
assert(R5:reached Qz1d.entry_call start (input_prefix_tail 5) s5) by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(returning_sequence (input_prefix_command 5) (input_prefix_tail 6) s5 t ret eq_refl E5) as(s6 & H5 & E6).
assert(R6:reached Qz1d.entry_call start (input_prefix_tail 6) s6) by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(returning_sequence (input_prefix_command 6) (input_prefix_tail 7) s6 t ret eq_refl E6) as(s7 & H6 & E7).
assert(R7:reached Qz1d.entry_call start (input_prefix_tail 7) s7) by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(passed_ssz_guard_state _ _ _ _ C H0) as(G & ->);destruct(passed_ssz_guard_state _ _ _ _ C H1) as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))) in G;cbn [eval loc] in G;rewrite Len in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64)) with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(assignment_state _ _ _ _ H2) as(v & V & ->);pose proof(increment_eval s(strlit "p")p(n2w 2) P) as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v) in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s) in *.
assert(La:has_word a(strlit "len")n) by(apply bind_other;[discriminate|exact Len]).
destruct(assignment_state _ _ _ _ H3) as(v & V & ->);cbn [eval extra.OPT_MMAP] in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v) in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a) in *.
destruct(passed_ssz_guard_state b _ _ _ C H4) as(Size & ->).
destruct(store_keeps_bindings _ _ _ _ H5) as(L6 & G6);destruct(store_keeps_bindings _ _ _ _ H6) as(L7 & G7).
assert(Lb:has_word s7(strlit "len")(n-n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_same).
assert(Pb:has_word s7(strlit "p")(p+n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_other;[discriminate|apply bind_same]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit) by(rewrite frame_slot_offset by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64)) with 2;lia).

assert(Nb:has_word b(strlit "len")(n-n2w 2)%w) by apply bind_same.
destruct(cmp_lower_false _ _ _ Size) as(short & fixed & Ns & Fixed & Enough).
change(has_word b(strlit "len")short) in Ns;unfold has_word in Nb,Ns;rewrite Nb in Ns;injection Ns as <-;injection Fixed as <-.
change(w2n(n2w 16:word 64)) with 16 in Enough;rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64)) with 2 in Enough.
assert(Bp:has_word b(strlit "p")(p+n2w 2)%w) by(unfold b,a;apply bind_other;[discriminate|apply bind_same]).
assert(Read:eval b(offset_expression(strlit "p"))=Some(ValWord(n2w(le32 input 2)))) by
(apply(eval_offset b _ _ input 2 Bp);exact(input_subwindow s p input 0 (w2n n) 2 4 Bytes ltac:(lia))).
destruct(stored_word _ _ _ _ _ _ (Sc:eval b(Var Global(strlit "ssz_offs"))=Some(ValWord scratch)) Read H5) as(_ & First & Miss).
assert(A8:eval s6(offset_destination 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval s6(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn [eval extra.OPT_MMAP];rewrite G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));(change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity). }
destruct(stored_value _ _ _ _ H6) as(v & V);destruct(op_returns_word _ _ _ _ V) as(w & ->).
destruct(stored_word _ _ _ _ _ _ A8 V H6) as(_ & _ & Other).
destruct(returning_sequence outer_check outer_bindings s7 t ret eq_refl E7) as(u & Check & _).
assert(Args:extra.OPT_MMAP(eval s7)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord(n-n2w 2)%w]) by(cbn [extra.OPT_MMAP eval loc];rewrite G7,G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)),Lb;reflexivity).
pose proof(proj1(path_mapped _ _ _ _ M R7)) as C7.
destruct(checked_slice_at_caller s7 u _ scratch (n2w 16) (n-n2w 2)%w 2 (p+n2w 2)%w limit C7 Args ltac:(lia) Check Bound) as(_ & F0 & _).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) outer_check eq_refl s7 u _ C7 Check) as Data.
assert(Ne:scratch<>(scratch+n2w 8)%w) by(intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by exact Scratch;lia).
rewrite(f_equal fst Data:memory u=memory s7),Other,First in F0 by exact Ne.
injection F0 as Eq;rewrite N.mod_small in Eq by(pose proof(le32_bound input 2);change(le32 input 2<18446744073709551616);lia).
split;[unfold request_start;change(16 mod dimword 64) with 16 in Eq;lia|].
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];split;[exact Pb|];split;[exact Lb|];split;[exact Bound|].
intros addr Off0 Off8;rewrite Other,Miss by assumption;reflexivity.
Qed.
Theorem stateless_request_offset {F} input (start s t:state 64 F) scratch p n (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start stateless_decoder_body s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) -> w2n scratch+8<dimword 64 ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
input_window s p input 0 (w2n n) ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
request_start input=18.
Proof. intros M At Sc Space P Len Room Bytes Run;exact(proj1(checked_outer_input input start s t scratch p n limit ret M At Sc Space P Len Room Bytes Run)). Qed.
End Qz796.

Module Qz797.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz795 Qz796 Qz794 Qz82.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E) as(_ & _ & Endian & _);exact Endian end.
Qed.
Lemma declarations_byte_order {F} ds (s t:state 64 F):evaluate_decls s ds=Some t ->be t=be s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context [match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
Theorem guest_decoder_bytes input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1d.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
stateless_input_bytes input start t base scratch.
Proof.
intros M R Hp Sc Gap Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz1d.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(returning_input_bytes input start a t base scratch ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) Gap Fit (eq_trans(reached_byte_order _ _ _ _ Ra) BE) Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoded_bytes input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached Qz1d.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
stateless_input_bytes input start t base scratch.
Proof.
intros M Site Hp Sc Gap Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz7e.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz1d.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(guest_decoder_bytes input start en u base scratch rv M At Hp Sc Gap Fit BE Al O H Dom Run) as Bytes end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exact Bytes.
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Theorem installed_decoder_bytes input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base scratch,heap_ptr_at s base /\ stateless_input_bytes input (set_clock k s0) t base scratch.
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz437.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
exists base,scratch;split;[exact Hp|].
exact(main_decoded_bytes input start s t base scratch M At Hp Sc Low Fit (declarations_byte_order _ _ _ D) Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run).
Qed.
Theorem installed_request_start input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->
request_start input=18.
Proof.
intros D At Run;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run)
as(base & scratch & _ & en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
exact(stateless_request_offset input _ en last scratch base (n2w(LENGTH input)) si ret M Visit Sc
ltac:(change(w2n heap_limit) with 2952790016 in Cap;change(dimword 64) with 18446744073709551616;lia) P Len ltac:(unfold guest_input_length in Room;lia) Bytes Ev).
Qed.
Corollary installed_copy_limit input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->
guest_input_length input<=134217712.
Proof.
intros D At Run;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run)
as(base & scratch & _ & en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size);exact Size.
Qed.
End Qz797.

Module Qz798.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Definition attempt_body:=function_body guestFn_run_attempt.
End Qz798.

Module Qz799.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Definition attempt_validation:=match attempt_body with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:
attempt_body=Dec(strlit "pl") One(header_load(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
End Qz799.

Module Qz79a.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz799 Qz48.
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
End Qz79a.

Module Qz79b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz19f Qz70 Qz4c Qz46 Qz4d Qz3 Qz1 Qz17.
Open Scope N_scope.

(** Only the start of a store needs checking. Each additional word of a
    successful aggregate store stays above that start in ordinary memory. *)
Fixpoint stores_at_offsets (key:mlstring) (limit:N) (p:prog 64) : bool :=
match p with
| Seq (Store addr _) tail =>
match fixed_offset key addr with
| Some off => (off <=? limit) && stores_at_offsets key limit tail
| None => false end
| panLang.Return _ => true
| _ => false end.

Theorem stores_at_offsets_preserve_below {F} key limit p :
stores_at_offsets key limit p=true -> forall (s t:state 64 F) base r,
mapped s -> has_word s key base -> w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) -> forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
induction p;intros Q st t base r M K Room E a Low;try discriminate Q.
- destruct p1;try discriminate Q;cbn [stores_at_offsets] in Q.
destruct (fixed_offset key e) as [off|] eqn:Addr;[|discriminate Q].
apply andb_true_iff in Q as (Le & Tail);apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(Store e e0,st)) as [res u] eqn:Store.
assert(Frame:locals u=locals st /\ memory u a=memory st a).
{ rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store.
rewrite(fixed_address _ _ _ _ _ Addr K) in Store.
destruct(eval st e0);[|injection Store as <- <-;auto].
cbn [ValWord] in Store;rewrite(proj2 M) in Store;destruct(mem_stores _ _ _ _) as [m|] eqn:W;
[|injection Store as <- <-;auto].
injection Store as <- <-;split;[reflexivity|].
assert(B:w2n base<=w2n(base+n2w off)%w) by (rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W a Low).
}
destruct Frame as (Loc & Mem);destruct res;[injection E as <- <-;exact Mem|].
rewrite (IHp2 Tail u t base r (mapped_preserved _ _ _ _ Store M) ltac:(unfold has_word;rewrite Loc;exact K) Room E a Low);exact Mem.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Definition point_initialiser p:=p=function_body guestFn_ec_set_infinity \/ p=function_body guestFn_ec_set_affine.
Corollary point_initialiser_frame {F} p (s t:state 64 F) pt r:
point_initialiser p -> mapped s -> has_word s(strlit "pt")pt ->w2n pt+96<=dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n pt ->memory t a=memory s a.
Proof.
intros Init M P Room;apply(stores_at_offsets_preserve_below (strlit "pt") 64 p);try assumption;[destruct Init as [->| ->];reflexivity|lia].
Qed.
End Qz79b.

Module Qz79c.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz63 Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Definition record_below key size p:=forall F(s t:state 64 F) r (base a:word 64),
mapped s ->has_word s key base ->w2n base+size<=dimword 64 ->w2n a<w2n base ->
evaluate(p,s)=(r,t) ->memory t a=memory s a /\globals t=globals s.
Lemma record_reader key size p:arithmetic_read_only(arithmetic_reader 8)p=true ->record_below key size p.
Proof.
intros Q F s t r base a M H Fit Low E.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) p Q s t r (proj1 M) E) as D.
unfold memory_globals in D;injection D as Mem G;rewrite Mem;auto.
Qed.
Lemma record_store key size addr e off:fixed_offset key addr=Some off ->off<size ->record_below key size(panLang.Store addr e).
Proof.
intros A O F s t r base a M K Fit Low E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(fixed_address _ _ _ _ _ A K) in E.
destruct(eval s e);[|injection E as <- <-;auto];cbn [ValWord] in E;rewrite(proj2 M) in E.
destruct(mem_stores _ _ _ _) eqn:W;[|injection E as <- <-;auto].
injection E as <- <-;split;[|reflexivity];eapply stores_above;[|exact W|exact Low];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz79c.

Module Qz79d.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz63 Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz5f Qz8c Qz52.
Ltac header_field_program callee:=
first [apply frame_read;apply(arithmetic_read_only_sound _ (arithmetic_reader_sound 5));vm_compute;reflexivity
|apply frame_bind_read;[first[exact callee|apply frame_read_call;apply(arithmetic_reader_sound 5);vm_compute;reflexivity]|header_field_program callee]
|apply frame_seq;header_field_program callee|apply frame_if;header_field_program callee
|apply frame_dec;header_field_program callee|apply frame_while;header_field_program callee].
Lemma hdr_uint_field_frame {F}:@frame_call F(strlit "hdr_uint_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_hdr_uint_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_uint_field body];header_field_program (@item_framed F).
Qed.
Lemma hdr_bytes_field_frame {F}:@frame_call F(strlit "hdr_bytes_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (function_body guestFn_hdr_bytes_field) (One));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_bytes_field body];header_field_program (@item_framed F).
Qed.
Lemma hdr_raw_field_frame {F}:@frame_call F(strlit "hdr_raw_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_hdr_raw_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_raw_field body];header_field_program (@item_framed F).
Qed.
Lemma hdr_word_field_frame {F}:@frame_call F(strlit "hdr_word_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_hdr_word_field) (One));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_word_field body];header_field_program (@hdr_uint_field_frame F).
Qed.
Lemma hdr_u256_field_frame {F}:@frame_call F(strlit "hdr_u256_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_hdr_u256_field) (Comb[One;One;One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_u256_field body];header_field_program (@hdr_uint_field_frame F).
Qed.
End Qz79d.

Module Qz79e.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz63 Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz5f Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Definition arena_record_frame key size p:=forall F(s t:state 64 F) r (base hp fp sp a:word 64),
mapped s ->has_word s key base ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n base+size<=w2n hp ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->successful r ->
arena_pointers t hp fp sp /\memory t a=memory s a.
Lemma arena_record_pure key size p:record_below key size p ->arena_record_frame key size p.
Proof.
intros Keep F s t r base hp fp sp a M K Ptr O Room Low E Ok.
destruct(Keep F s t r base a M K ltac:(pose proof(w2n_lt hp);lia) Low E) as(Mem & Gl).
split;[unfold arena_pointers;rewrite Gl;exact Ptr|exact Mem].
Qed.
Lemma lifted_header_call {F} f (vs:list(panSem.v 64)) pc ls rt (s t:state 64 F) ret hp fp sp:
@frame_call F f ->lookup_code guest_table f vs=Some(pc,(ls,rt)) ->mapped s ->arena_pointers s hp fp sp ->
ordered_arenas hp fp sp ->evaluate(pc,s)=(Some(panSem.Return ret),t) ->
arena_pointers t hp fp sp /\forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Cal L M P O E;assert(Pre:Qz97.framed s s hp fp sp) by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Cal vs pc ls rt L s s t hp fp sp ret Pre E) as(_ & _ & Pt & (_ & _ & Below) & _).
split;[exact Pt|];intros a Low;apply Below;destruct O as(_ & B & B' & _);lia.
Qed.
Lemma arena_record_assigned key size dst f args:(forall F,@frame_call F f) ->
arena_record_frame key size(panLang.Call(Some(Some(Local,dst),None)) f args).
Proof.
intros Cal F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|injection E as <- <-;contradiction];rewrite(proj1 M) in E.
destruct(lookup_code _ _ _) as[[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[res|] z] eqn:C;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Sh;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _);injection E as <- <-;try contradiction.
lazymatch type of C with evaluate(_,?en)=_=>destruct(lifted_header_call _ _ _ _ _ en z _ hp fp sp (Cal F) L M P O C) as(Pt & Below) end.
split;[exact Pt|apply Below;lia].
Qed.
Lemma arena_record_bind key size dst sh f args q:dst<>key ->(forall F,@frame_call F f) ->arena_record_frame key size q ->
arena_record_frame key size(DecCall dst sh f args q).
Proof.
intros Ne Cal Rest F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|injection E as <- <-;contradiction];rewrite(proj1 M) in E.
destruct(lookup_code _ _ _) as[[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[res|] z] eqn:C;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(q,_)) as[o last] eqn:Body;injection E as <- <-.
lazymatch type of C with evaluate(_,?en)=_=>destruct(lifted_header_call _ _ _ _ _ en z _ hp fp sp (Cal F) L M P O C) as(Pz & Below);pose proof(mapped_preserved _ en _ _ C M) as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Rest F b last o base hp fp sp a Mz (bind_other _ _ _ _ _ Ne K) Pz O Room Low Body Ok) as(Pl & Mem) end.
split;[exact Pl|exact(eq_trans Mem (Below a ltac:(lia)))].
Qed.
Lemma arena_record_seq key size x y:Qz3e.framed key x=true ->arena_record_frame key size x ->arena_record_frame key size y ->
arena_record_frame key size(Seq x y).
Proof.
intros Frame X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(x,s)) as[o z] eqn:A;destruct o;[injection E as <- <-;exact(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Ok)|].
destruct(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Logic.I) as(Pz & Mem).
assert(Kz:has_word z key base) by(unfold has_word;rewrite(Qz3e.framed_sound _ _ Frame _ _ _ A Logic.I);exact K).
destruct(Y _ _ _ _ _ _ _ _ _ (mapped_preserved _ _ _ _ A M) Kz Pz O Room Low E Ok) as(Pt & End);split;[exact Pt|exact(eq_trans End Mem)].
Qed.
Lemma arena_record_if key size g x y:arena_record_frame key size x ->arena_record_frame key size y ->arena_record_frame key size(If g x y).
Proof.
intros X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| |]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[eapply X|eapply Y];eassumption.
Qed.
End Qz79e.

Module Qz79f.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz63 Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz5f Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Fixpoint arena_record_check key size (allow:mlstring->bool)(p:prog 64):=match p with
|panLang.Store a _=>match fixed_offset key a with Some off=>off<?size|None=>false end
|Seq x y=>Qz3e.framed key x && arena_record_check key size allow x && arena_record_check key size allow y
|If _ x y=>arena_record_check key size allow x && arena_record_check key size allow y
|DecCall k _ f _ q=>bool_decide(k<>key) && allow f && arena_record_check key size allow q
|panLang.Call(Some(Some(Local,_),None)) f _=>allow f
|_=>arithmetic_read_only(arithmetic_reader 8)p end.
Theorem arena_record_check_sound key size allow:
(forall f,allow f=true ->forall F,@frame_call F f) ->forall p,arena_record_check key size allow p=true ->arena_record_frame key size p.
Proof.
intros Env p;induction p;cbn [arena_record_check];intro Q;try solve[apply arena_record_pure,record_reader;exact Q].
- destruct(fixed_offset key e) as[off|] eqn:A;[|discriminate Q];apply arena_record_pure;apply(record_store _ _ _ _ off A),N.ltb_lt,Q.
- apply andb_true_iff in Q as(Both & R);apply andb_true_iff in Both as(Frame & L);apply arena_record_seq;auto.
- apply andb_true_iff in Q as(L & R);apply arena_record_if;auto.
- destruct o as[[[[kind dst]|][h|]]|];try destruct kind;try solve[apply arena_record_pure,record_reader;exact Q].
apply arena_record_assigned,Env,Q.
- apply andb_true_iff in Q as(Both & Body);apply andb_true_iff in Both as(Ne & Read);apply bool_decide_spec in Ne;apply arena_record_bind;auto.
Qed.
Definition header_field_reader(f:mlstring):=bool_decide(f=strlit "hdr_uint_field" \/f=strlit "hdr_bytes_field" \/ f=strlit "hdr_raw_field" \/f=strlit "hdr_word_field" \/f=strlit "hdr_u256_field").
Lemma header_field_reader_valid f:header_field_reader f=true ->forall F,@frame_call F f.
Proof.
unfold header_field_reader;intro Q;apply bool_decide_spec in Q;destruct Q as[->|[->|[->|[->| ->]]]];intro F;
first[apply hdr_uint_field_frame|apply hdr_bytes_field_frame|apply hdr_raw_field_frame|apply hdr_word_field_frame|apply hdr_u256_field_frame].
Qed.
Definition decoded_header_binding:=match find_binding(strlit "h")(function_body guestFn_decode_header) with Some q=>q|_=>panLang.Skip end.
Definition decoded_header_fields:=binding_continuation decoded_header_binding.
Example actual_header_fields:
decoded_header_binding=DecCall(strlit "h") One(strlit "alloc")[panLang.Const(n2w 248)]decoded_header_fields /\
arena_record_check(strlit "h")248 header_field_reader decoded_header_fields=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem decoded_header_fields_frame:arena_record_frame(strlit "h")248 decoded_header_fields.
Proof. apply(arena_record_check_sound _ _ _ header_field_reader_valid), (proj2 actual_header_fields). Qed.
End Qz79f.

Module Qz7a0.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz131 Qz68 Qz5f Qz63.
Import Parameters.
Definition header_grows p:=forall F(s t:state 64 F) hp fp sp ret,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists hp',w2n hp<=w2n hp' /\arena_pointers t hp' fp sp /\ordered_arenas hp' fp sp /\
forall a,w2n a<w2n hp ->memory t a=memory s a.
Lemma decoded_header_alloc_grows:header_grows decoded_header_binding.
Proof.
intros F s t hp fp sp ret M P O E;rewrite(proj1 actual_header_fields) in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & A & L & Call & Body & ->).
injection A as <-;rewrite(proj1 M) in L.
destruct(alloc_array_call (n2w 248) pc ls rt (dec_clock s) z hp fp sp val (proj1 M) P O L Call) as(-> & Room & Ptr & Ord & Mem).
set(hp':=heap_next hp(n2w 248)) in *;change(w2n hp+248<=w2n hp') in Room.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(mapped_preserved _ en _ _ Call M) as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>pose proof(fun a Low=>decoded_header_fields_frame F b last _ hp hp' fp sp a Mz (bind_same _ _ _) Ptr Ord Room Low Body Logic.I) as Keep end.
assert(Pos:0<w2n hp) by(destruct O as(H & _);change(2701131776<=w2n hp) in H;lia).
exists hp';split;[lia|];split;[exact(proj1(Keep (n2w 0) ltac:(change(0<w2n hp);lia)))|];split;[exact Ord|].
intros a Low;exact(eq_trans(proj2(Keep a Low))(f_equal(fun m=>m a) Mem)).
Qed.
Lemma header_grows_decl k sh e q:header_grows q ->header_grows(Dec k sh e q).
Proof.
intros Q F s t hp fp sp r M P O E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & u & _ & Body & ->).
exact(Q F (set_var k v s) u hp fp sp r M P O Body).
Qed.
Lemma header_grows_guard g q:ordinary_or_raise g=true ->arithmetic_read_only(arithmetic_reader 5)g=true ->
header_grows q ->header_grows(Seq g q).
Proof.
intros Fall Read Q F s t hp fp sp r M P O E;destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound g Fall a b _ R) E) as(u & Guard & Body).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ Read _ _ _ (proj1 M) Guard) as Eq.
unfold memory_globals in Eq;injection Eq as Mu Gu.
assert(Pu:arena_pointers u hp fp sp) by(unfold arena_pointers;rewrite Gu;exact P).
destruct(Q F u t hp fp sp r (mapped_preserved _ _ _ _ Guard M) Pu O Body) as(h & L & Pt & Ot & Frame).
exists h;split;[exact L|];split;[exact Pt|];split;[exact Ot|];intros a B;rewrite Frame,Mu by assumption;reflexivity.
Qed.
End Qz7a0.

Module Qz7a1.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46 Qz1a2.
Definition grows_call f:=forall (vs:list(panSem.v 64)) pc ls rt,lookup_code guest_table f vs=Some(pc,(ls,rt)) ->header_grows pc.
Lemma scratch_call_grows f:(forall F,@frame_call F f) ->grows_call f.
Proof.
intros Fr vs pc ls rt L F s t hp fp sp ret M P O E.
destruct(lifted_header_call _ _ _ _ _ s t ret hp fp sp (Fr F) L M P O E) as(Pt & Mem).
exists hp;split;[lia|auto].
Qed.
Lemma slices_call_grows:grows_call(strlit "rlp_list_to_slices").
Proof.
intros vs pc ls rt L F s t hp fp sp ret M P O E.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite <-(proj1 M) in L;pose proof(mapped_body s _ _ _ _ _ pc ls rt (proj1 M) Fn L) as BP;rewrite BP in E.
destruct(bounded_slices_frame _ _ _ _ _ _ M P O E) as(n & _ & _ & Room & Pt & Ot & (_ & _ & Low) & _).
eexists;split;[|split;[exact Pt|auto]];eapply N.le_trans;[|exact Room];lia.
Qed.
Lemma header_grows_bind k sh f args q:grows_call f ->header_grows q ->header_grows(DecCall k sh f args q).
Proof.
intros Fn Q F s t hp fp sp ret M P O E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & mid & last & A & L & Run & Body & ->).
rewrite(proj1 M) in L.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Fn vs pc ls rt L F en mid hp fp sp val M P O Run) as(h & Room & Ph & Oh & Below);
pose proof(mapped_preserved _ en _ _ Run M) as Mm end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Q F b last h fp sp ret Mm Ph Oh Body) as(fin & Space & Pt & Ot & Saved) end.
exists fin;split;[lia|];split;[exact Pt|];split;[exact Ot|].
intros a Low;exact(eq_trans(Saved a ltac:(lia))(Below a Low)).
Qed.
Theorem decoded_header_preserves_lower_memory:header_grows(function_body guestFn_decode_header).
Proof.
apply header_grows_bind;[apply scratch_call_grows;intro;apply full_framed|].
apply header_grows_guard;[reflexivity|vm_compute;reflexivity|].
apply header_grows_bind;[exact slices_call_grows|].
do 3 apply header_grows_decl.
apply header_grows_guard;[reflexivity|vm_compute;reflexivity|exact decoded_header_alloc_grows].
Qed.
End Qz7a1.

Module Qz7a2.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz63 Qz4d Qz162 Qz51.
Definition header_area_size(stride:N):exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w stride)];panLang.Const(n2w stride)].
Lemma header_area_bytes {F}(s:state 64 F)n stride:
has_word s(strlit "n")(n2w n) ->
eval s(header_area_size stride)=Some(ValWord(n2w(n*stride+stride))).
Proof.
intro N;cbn [header_area_size loc eval extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w stride)+(n2w stride+n2w 0))%w:word 64))=Some(ValWord(n2w(n*stride+stride)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma allocate_header_area {F}(s t:state 64 F) key q n stride hp ret:
code s=guest_table ->has_word s(strlit "n")(n2w n) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
n*stride+stride<dimword 64 ->
evaluate(DecCall key One(strlit "alloc")[header_area_size stride]q,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w(n*stride+stride)) in
exists (b last:state 64 F),evaluate(q,b)=(Some(panSem.Return ret),last) /\
code b=guest_table /\memaddrs b=memaddrs s /\memory b=memory s /\globals b=globals s |+ (strlit "heap_ptr",ValWord next) /\
has_word b key hp /\(forall k w,k<>key ->has_word s k w ->has_word b k w) /\
w2n hp+(n*stride+stride)<=w2n next /\w2n next<=w2n heap_limit /\memory_globals t=memory_globals last.
Proof.
intros C N H Fit Size E next.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & mid & last & Args & L & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(header_area_bytes _ _ _ N) in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en mid _ val C eq_refl Call) as(h & Ptr & Room & Cap & -> & Mem & Gl) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Size.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,last end.
split;[exact Body|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C)|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Call))|];split;[exact Mem|];split;[exact Gl|];split;[apply bind_same|].
split;[intros k w Ne Hw;apply bind_other;[congruence|exact Hw]|].
auto.
Qed.
Definition header_loop_setup:=match headers_body with Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Theorem allocated_header_arrays {F}(s t:state 64 F) (n hp:word 64) ret:
code s=guest_table ->has_word s(strlit "n")n ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
let count:=w2n n in let hashes:=heap_next hp(n2w(count*8+8)) in let end_:=heap_next hashes(n2w(count*32+32)) in
exists (b last:state 64 F),evaluate(header_loop_setup,b)=(Some(panSem.Return ret),last) /\memory b=memory s /\
has_word b(strlit "hs")hp /\has_word b(strlit "hashes")hashes /\has_word b(strlit "n")n /\
heap_ptr_at b end_ /\count<=256 /\w2n hp+count*8+8<=w2n hashes /\w2n hashes+count*32+32<=w2n end_ /\
w2n end_<=w2n heap_limit /\code b=guest_table /\memaddrs b=memaddrs s /\
globals b=(globals s |+ (strlit "heap_ptr",ValWord hashes)) |+ (strlit "heap_ptr",ValWord end_) /\memory_globals t=memory_globals last.
Proof.
intros C N H Fit E count hashes end_.
destruct(returning_header_count _ _ _ E) as(v & V & Cap).
unfold has_word in V;rewrite N in V;injection V as <-.
destruct(after_raise_guard _ _ _ _ _ _ _ E) as(_ & Body).
assert(Nc:has_word s(strlit "n")(n2w count)) by(unfold count;rewrite n2w_w2n;exact N).
assert(Sz:count*8+8<dimword 64 /\count*32+32<dimword 64) by(unfold count;change(dimword 64) with 18446744073709551616;lia).
destruct(allocate_header_area s t (strlit "hs") _ count 8 hp ret C Nc H Fit (proj1 Sz) Body)
as(a & z & Tail & Ca & Da & Ma & Ga & Ha & Ka & Ra & Ba & Mz).
assert(Ptr:heap_ptr_at a hashes) by(unfold heap_ptr_at;rewrite Ga,FLOOKUP_UPDATE;reflexivity).
destruct(allocate_header_area a z (strlit "hashes") header_loop_setup count 32 hashes ret Ca (Ka (strlit "n") (n2w count) ltac:(discriminate) Nc) Ptr Ba (proj2 Sz) Tail)
as(b & last & Run & Cb & Db & Mb & Gb & Hb & Kb & Rb & Bb & Ml).
exists b,last;split;[exact Run|];split;[exact(eq_trans Mb Ma)|];split;[apply Kb;[discriminate|exact Ha]|].
split;[exact Hb|];split;[apply Kb;[discriminate|apply Ka;[discriminate|exact N]]|].
split;[unfold heap_ptr_at;rewrite Gb,FLOOKUP_UPDATE;reflexivity|].
fold hashes in Ra;fold end_ in Rb,Bb;fold hashes in Ga;fold end_ in Gb;repeat split;try lia;try assumption;congruence.
Qed.
End Qz7a2.

Module Qz7a3.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Definition first_header_loop:=match header_loop_setup with Dec _ _ _ (Seq lp _)=>lp|_=>panLang.Skip end.
Definition header_step:=match first_header_loop with While _ b=>b|_=>panLang.Skip end.
Definition header_raw:=panLang.Load One(indexed_address(strlit "arr")(strlit "i")16).
Definition header_size_addr:=Op Add[loc "arr";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Definition header_len:=panLang.Load One header_size_addr.
Definition header_slot:=indexed_address(strlit "hs")(strlit "i")8.
Definition digest_slot:=indexed_address(strlit "hashes")(strlit "i")32.
Definition header_hash_cmd:=discard "keccak256"[header_raw;header_len;digest_slot].
Definition header_advance:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)):prog 64.
Definition header_writes:=Seq(panLang.Store header_slot(loc "h"))(Seq header_hash_cmd header_advance).
Example header_iteration_shape:header_step=DecCall(strlit "h") One(strlit "decode_header")[header_raw;header_len]header_writes.
Proof. reflexivity. Qed.
Definition digest_state_keys:=map strlit ["keccak_st";"keccak_pad"].
Definition arena_state_keys:=map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Example header_global_checks:
forallb(fun k=>call_global_check k(preserves_key k 12)header_step)digest_state_keys=true /\
forallb(fun k=>call_global_check k(preserves_key k 8)header_writes)arena_state_keys=true /\
forallb(fun k=>call_global_check k(preserves_key k 12)(function_body guestFn_decode_header))digest_state_keys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma checked_global_list {F} ks depth p (s t:state 64 F) r:forallb(fun k=>call_global_check k(preserves_key k depth)p)ks=true ->
code s=guest_table ->evaluate(p,s)=(r,t) ->forall k,In k ks ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof. intros Q C E k InK;rewrite forallb_forall in Q;exact(full_globals_sound k _ (@preserves_key_sound F k depth) p (Q _ InK) s t r C E). Qed.
Lemma header_slot_position ptr i stride:w2n ptr+i*stride<dimword 64 ->
w2n(indexed_word ptr(n2w i)stride)=w2n ptr+i*stride.
Proof. intro Fit;unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset by lia;reflexivity. Qed.
Lemma hash_header_output {F}(s t:state 64 F) st pad out a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s digest_slot=Some(ValWord out) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->
w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(header_hash_cmd,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D As Ap S P Sep Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & val & z & Args & _).
change(extra.OPT_MMAP(eval s)[header_raw;header_len;digest_slot]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args.
destruct(eval s header_raw);[|discriminate Args];destruct(eval s header_len) as[w|] eqn:Len;[|discriminate Args].
destruct(scalar_load_word _ _ _ Len) as(n & ->).
exact(keccak_preserves_low_cell s t header_raw header_len digest_slot st pad out n a C St Pad D Len As Ap S P Sep Room E).
Qed.
Theorem header_writes_preserve {F}(s t:state 64 F) hs hashes i st pad a:
mapped s ->has_word s(strlit "hs")hs ->has_word s(strlit "hashes")hashes ->has_word s(strlit "i")(n2w i) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=dimword 64 ->
evaluate(header_writes,s)=(None,t) ->memory t a=memory s a /\has_word t(strlit "i")(n2w(i+1)).
Proof.
intros M Hs Hashes I St Pad As Ap S P Sep Hroom Droom E.
destruct(seq_done _ _ _ _ E) as(v & Store & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Hash & Inc).
destruct(store_keeps_bindings _ _ _ _ Store) as(Lv & Gv).
assert(Mem:memory v a=memory s a).
{ refine(store_above s v header_slot (loc "h") (indexed_word hs(n2w i)8) (w2n hs) M (indexed_eval _ _ _ _ _ _ Hs I) _ Store a ltac:(lia)).
rewrite header_slot_position by(pose proof(w2n_lt hashes);lia);lia. }
assert(Iv:has_word v(strlit "i")(n2w i)) by(unfold has_word;rewrite Lv;exact I).
assert(Hv:has_word v(strlit "hashes")hashes) by(unfold has_word;rewrite Lv;exact Hashes).
assert(Dpos:w2n(indexed_word hashes(n2w i)32)=w2n hashes+i*32) by(apply header_slot_position;lia).
pose proof(hash_header_output v z st pad (indexed_word hashes(n2w i)32) a
(eq_trans(evaluate_code_invariant _ _ _ _ Store)(proj1 M)) ltac:(rewrite Gv;exact St) ltac:(rewrite Gv;exact Pad)
(indexed_eval _ _ _ _ _ _ Hv Iv) As Ap S P ltac:(lia) ltac:(lia) Hash) as Kept.
assert(Iz:has_word z(strlit "i")(n2w i)) by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Hash);exact Iv).
destruct(assignment_state _ _ _ _ Inc) as(w & V & ->);rewrite(increment_eval _ _ _ _ Iz),word_add_n2w in V;injection V as <-.
split;[exact(eq_trans Kept Mem)|apply bind_same].
Qed.
End Qz7a3.

Module Qz7a4.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305 Qz3c.
Theorem header_step_frame {F}(s t:state 64 F) hs hashes hp fp sp i st pad a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "hs")hs ->has_word s(strlit "hashes")hashes ->has_word s(strlit "i")(n2w i) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=w2n hp ->
evaluate(header_step,s)=(None,t) ->exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\
memory t a=memory s a /\has_word t(strlit "i")(n2w(i+1)).
Proof.
intros M P O Hs Hashes I St Pad As Ap S B Low Room Fit E;rewrite header_iteration_shape in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_header")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_header,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(decoded_header_preserves_lower_memory F en z hp fp sp val M P O Call) as(end_ & Grow & Pz & Oz & Kept);
pose proof(mapped_preserved _ en _ _ Call M) as Mz;
pose proof(checked_global_list digest_state_keys 12 _ en z _ (proj2(proj2 header_global_checks)) (proj1 M) Call) as Gl end.
lazymatch type of Body with evaluate(_,?b)=_=>set(bound:=b) in * end.
assert(K:forall key w,key<>strlit "h" ->has_word s key w ->has_word bound key w)
by(intros key w Ne H;unfold bound;apply bind_other;[congruence|exact H]).
assert(Stb:FLOOKUP(globals bound)(strlit "keccak_st")=Some(ValWord st)) by(change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st));rewrite (Gl (strlit "keccak_st") ltac:(cbn;auto));exact St).
assert(Padb:FLOOKUP(globals bound)(strlit "keccak_pad")=Some(ValWord pad)) by(change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad));rewrite (Gl (strlit "keccak_pad") ltac:(cbn;auto));exact Pad).
destruct(header_writes_preserve bound last hs hashes i st pad a Mz (K (strlit "hs") _ ltac:(discriminate) Hs)
(K (strlit "hashes") _ ltac:(discriminate) Hashes) (K (strlit "i") _ ltac:(discriminate) I) Stb Padb As Ap S B Low Room ltac:(pose proof(w2n_lt hp);lia) Body) as(Saved & It).
pose proof(checked_global_list arena_state_keys 8 header_writes bound last None (proj1(proj2 header_global_checks)) (proj1 Mz) Body) as Keys.
exists end_;split;[exact Grow|];split.
- change(arena_pointers last end_ fp sp);unfold arena_pointers in *;destruct Pz as(H & Fp & Sp);repeat split;rewrite Keys by(cbn;auto);assumption.
- split;[exact Oz|];split;[exact(eq_trans Saved (Kept a ltac:(lia)))|].
unfold has_word;rewrite leave_other_local by discriminate;exact It.
Qed.
End Qz7a4.

Module Qz7a5.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305.
Import Qz7a4 Qz6 Qz2.
Definition header_guard:exp 64:=Cmp Less(loc "i")(loc "n").
Lemma first_header_shape:first_header_loop=While header_guard header_step.
Proof. reflexivity. Qed.
Lemma header_guard_eval {F}(s:state 64 F) i n:i<=n ->n<=256 ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->
eval s header_guard=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I N;cbn [header_guard loc eval];rewrite I,N;cbn [word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia || reflexivity.
Qed.
Theorem parsed_headers_loop {F}(s t:state 64 F) hs hashes hp fp sp i n st pad a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "hs")hs ->has_word s(strlit "hashes")hashes ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->
i<=n ->n<=256 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->
evaluate(first_header_loop,s)=(None,t) ->exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\
memory t a=memory s a /\has_word t(strlit "i")(n2w n).
Proof.
remember(n-i) as left eqn:Rank;revert s hp i Rank;induction left as[left IH] using(well_founded_induction N.lt_wf_0).
intros s hp i -> M P O H D I N Le Cap St Pad As Ap S B Sep Room Fit E;rewrite first_header_shape,evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(header_guard_eval _ _ _ Le Cap I N) in E;destruct(N.ltb_spec i n) as[More|Done].
2:{ injection E as <-;replace n with i by lia;exists hp;split;[lia|auto]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(header_step,dec_clock s)) as[[res|] z] eqn:Step.
{ pose proof(ordinary_or_raise_sound header_step eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
destruct(header_step_frame (dec_clock s) z hs hashes hp fp sp i st pad a M P O H D I St Pad As Ap S B Sep ltac:(lia) ltac:(lia) Step)
as(end_ & Grow & Pz & Oz & Mem & Iz).
assert(K:forall key w,Qz3e.framed key header_step=true ->has_word s key w ->has_word z key w)
by(intros key w Check Init;unfold has_word;rewrite(Qz3e.framed_sound key header_step Check _ _ _ Step Logic.I);exact Init).
pose proof(checked_global_list digest_state_keys 12 _ (dec_clock s) z _ (proj1 header_global_checks) (proj1 M) Step) as G.
destruct(IH (n-(i+1)) ltac:(lia) z end_ (i+1) eq_refl (mapped_preserved _ (dec_clock s) _ _ Step M) Pz Oz
(K (strlit "hs") hs eq_refl H) (K (strlit "hashes") hashes eq_refl D) Iz (K (strlit "n") _ eq_refl N) ltac:(lia) Cap
ltac:(rewrite G by(cbn;auto);exact St) ltac:(rewrite G by(cbn;auto);exact Pad) As Ap S B Sep Room ltac:(lia) E) as(fin & Bigger & Pf & Of & Saved & Ifin).
exists fin;split;[lia|];split;[exact Pf|];split;[exact Of|];split;[exact(eq_trans Saved Mem)|exact Ifin].
Qed.
End Qz7a5.

Module Qz7a6.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305.
Import Qz7a4 Qz6 Qz2.
Import Qz7a5 Qz3c Qz51.
Definition header_links:=match header_loop_setup with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Example header_passes:
header_loop_setup=Dec(strlit "i") One(panLang.Const(n2w 0))(Seq first_header_loop header_links) /\
ordinary_or_raise first_header_loop=true /\arithmetic_read_only(arithmetic_reader 5)header_links=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem parsed_header_array_frame {F}(s t:state 64 F) hs hashes hp fp sp n st pad a ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "hs")hs ->has_word s(strlit "hashes")hashes ->has_word s(strlit "n")(n2w n) ->n<=256 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->
evaluate(header_loop_setup,s)=(Some(panSem.Return ret),t) ->exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\memory t a=memory s a.
Proof.
intros M P O H D N Cap St Pad As Ap S B Sep Span Fit E.
destruct header_passes as(Shape & Ordinary & Read);rewrite Shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(val & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(seq_return_after first_header_loop header_links entry last ret (fun s t v R=>ordinary_or_raise_sound _ Ordinary s t _ R) Body) as(z & Scan & Link).
assert(K:forall key w,key<>strlit "i" ->has_word s key w ->has_word entry key w) by(intros key w Ne V;apply bind_other;[congruence|exact V]).
destruct(parsed_headers_loop entry z hs hashes hp fp sp 0 n st pad a M P O
(K (strlit "hs") hs ltac:(discriminate) H) (K (strlit "hashes") hashes ltac:(discriminate) D) (bind_same _ _ _)
(K (strlit "n") _ ltac:(discriminate) N) ltac:(lia) Cap St Pad As Ap S B Sep Span Fit Scan)
as(end_ & Room & Pz & Oz & Mem & _).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ Read _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Scan)(proj1 M)) Link) as Eq.
unfold memory_globals in Eq;injection Eq as Ml Gl.
exists end_;split;[exact Room|];split;[change(arena_pointers last end_ fp sp);unfold arena_pointers;rewrite Gl;exact Pz|].
split;[exact Oz|exact(eq_trans(f_equal(fun m=>m a)Ml)Mem)].
Qed.
End Qz7a6.

Module Qz7a7.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305.
Import Qz7a4 Qz6 Qz2.
Import Qz7a5 Qz3c Qz51.
Import Qz7a6 Qz57 Qz56 Qz41 Qz48 Qz58 Qz1f Qz23 Qz236 Qz7d Qz7b Qzc Qz10 Qz31 Qz46 Qz1.
Definition header_primitive_prices:=match FLOOKUP(rlp_item_prices validator_body_ticks)(strlit "rlp_item_total") with
|Some ticks=>validation_table((2+ticks)*18446744073709551616)|None=>FEMPTY end.
Lemma header_primitive_prices_sound {F}:@term_sound F header_primitive_prices.
Proof.
destruct(item_price_exists validator_body_ticks) as(i & Q);unfold header_primitive_prices;rewrite Q.
apply(validation_table_sound _ (rlp_count_from_progress i (rlp_item_prices_sound _ (@validator_body_callee F) _ _ Q) guest_count_advances)).
Qed.
Definition header_link_body:=match header_links with Seq _ (Seq(While _ b)_)=>b|_=>panLang.Skip end.
Definition price_header_body p:=normal_quote(routine_price header_primitive_prices)p.
Definition parse_per_header:=Eval vm_compute in match price_header_body header_step with Some n=>n|_=>0 end.
Definition link_per_header:=Eval vm_compute in match price_header_body header_link_body with Some n=>n|_=>0 end.
Example header_body_quotes:price_header_body header_step=Some parse_per_header /\price_header_body header_link_body=Some link_per_header.
Proof. vm_compute;split;reflexivity. Qed.
Lemma priced_header_body {F} p price:price_header_body p=Some price ->@fine_budget F statement_steps p price.
Proof. apply(normal_quote_sound _ (routine_price_sound _ (@header_primitive_prices_sound F))). Qed.
Definition header_loop_price p price n:=statement_steps(While header_guard p)+(statement_steps(While header_guard p)+price)*n.
Lemma counted_header_work {F} p price:
nested_stride(strlit "i")p=Some 1 ->nested_stride(strlit "n")p=Some 0 ->
@fine_budget F statement_steps p price ->forall(s t:state 64 F) i n r k,mapped s ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->i<=257 ->n<=256 ->
evaluate(While header_guard p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps(While header_guard p)s=Some k ->
k<=header_loop_price p price(n-i).
Proof.
intros Inc Const Price s t i n r k M I N Small Cap E Nt W.
refine(ranked_fine_work statement_steps header_guard p (fun st j=>mapped st /\has_word st(strlit "n")(n2w n) /\
exists x,x<=257 /\has_word st(strlit "i")(n2w x) /\j=n-x) price _ (n-i) s r t _ E Nt k W).
2:{ split;[exact M|];split;[exact N|exists i;auto]. }
intros st j w res u (Map & Count & x & Bnd & Ix & ->) G NZ Clock Body Ok;split;[intros h H;exact(Price (dec_clock st) res u h Map Body Ok H)|].
assert(Lt:x<n).
{ cbn [header_guard loc eval] in G;rewrite Ix,Count in G;cbn [word_cmp ValWord] in G;rewrite word_lt_Zs in G;unfold Zs in G.
rewrite !w2n_n2w,!N.mod_small in G by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808 in G;destruct(N.leb_spec 9223372036854775808 x);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N x)(Z.of_N n));[lia|injection G as <-;contradiction]. }
pose proof(nested_stride_sound _ _ _ Inc (dec_clock st) _ Ix) as D.
pose proof(nested_stride_sound _ _ _ Const (dec_clock st) _ Count) as Stay.
rewrite Body in D,Stay;destruct res as[rr|];[destruct rr|];try solve[lia|contradiction].
all:rewrite (proj1 WORD_ADD_0) in Stay;rewrite word_add_n2w in D;exists(n-(x+1));split;[lia|];split;[exact(mapped_preserved _ (dec_clock st) _ _ Body Map)|];split;[exact Stay|exists(x+1);split;[lia|auto]].
Qed.
Example header_step_counters:
nested_stride(strlit "i")header_step=Some 1 /\nested_stride(strlit "n")header_step=Some 0 /\
nested_stride(strlit "i")header_link_body=Some 1 /\nested_stride(strlit "n")header_link_body=Some 0.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz7a7.

Module Qz7a8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qz5f Qzd2 Qz7d.
Import Qzd3.
Import Ast.
Import Qzd4 Qz72 Qzcf Qzce.
Import Qz1ab Qz5d Qzbc.
Local Opaque guest_table.
Import Qz1ac Qz1b1.
Import Qz1b2.
Import Qz1b3.
Import Qz7e.
Lemma seq_work_after {F} p q (s:state 64 F) a b :
work_at s p a -> (forall u,evaluate(p,s)=(None,u) -> work_at u q b) ->
work_at s (Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p s) as [j J];rewrite J in W.
- injection E as <- <-;pose proof (left _ _ _ L good J);injection W as <-;change (1+j<=1+(a+b));lia.
- destruct (source_work_total statement_steps q u) as [h H];rewrite H in W.
pose proof (left _ _ _ L ltac:(discriminate) J);pose proof (right _ eq_refl _ _ _ E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
Qed.
Lemma local_write_tail {F} key e q (s:state 64 F) b :
(forall v,eval s e=Some v -> evaluate(Assign Local key e,s)=(None,set_var key v s) ->
work_at (set_var key v s) q b) ->
work_at s (Seq (Assign Local key e) q) (1+(statement_steps (Assign Local key e)+b)).
Proof.
intros After;apply seq_work_after.
- intros r t j _ _ W;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-;rewrite N.add_0_r;reflexivity.
- intros u Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];injection E as <-;exact (After _ eq_refl Run).
Qed.

Lemma reached_decl_work {F} root (start:state 64 F) key sh e p (s t:state 64 F) r k n :
reached root start (Dec key sh e p) s -> (forall v,eval s e=Some v -> reached root start p (set_var key v s) -> forall u o h,
evaluate(p,set_var key v s)=(o,u) -> o<>Some TimeOut -> source_work statement_steps p (set_var key v s)=Some h -> h<=n) ->
evaluate(Dec key sh e p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps (Dec key sh e p) s=Some k ->
k<=(1+operand_steps e)+n.
Proof.
intros R step E ok W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[destruct (bool_decide _) eqn:Sh|];try solve [injection W as <-;cbn [statement_steps];lia].
destruct (source_work_total statement_steps p (set_var key v s)) as [h H].
rewrite <-source_work_unfold in W;change (prefix_grade (statement_steps (Dec key sh e p)) (source_work statement_steps p (set_var key v s))=Some k) in W;rewrite H in W;destruct (evaluate(p,set_locals (locals s |+ (key,v)) s)) as [res u] eqn:B.
injection E as <- _;pose proof (step v eq_refl (reached_child _ _ _ _ _ _ R (dec_run _ _ _ _ _ _ V (proj1(bool_decide_spec _) Sh))) _ _ _ B ok H);injection W as <-;apply N.add_le_mono_l;assumption.
all: injection W as <-;change ((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
End Qz7a8.

Module Qz7a9.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305.
Import Qz7a4 Qz6 Qz2.
Import Qz7a5 Qz3c Qz51.
Import Qz7a6 Qz57 Qz56 Qz41 Qz48 Qz58 Qz1f Qz23 Qz236 Qz7d Qz7b Qzc Qz10 Qz31 Qz46 Qz1.
Import Qz7a7 Qzd2 Qzd4 Qz7a8 Qzbc Qz1cc Qz79a Qz799 Qz63.
Definition header_link_start:=Assign Local(strlit "i")(panLang.Const(n2w 1)):prog 64.
Definition header_table_result:=panLang.Return(panLang.RStruct[loc "hs";loc "hashes"]):prog 64.
Definition header_link_loop:=While header_guard header_link_body.
Example header_links_exact:header_links=Seq header_link_start(Seq header_link_loop header_table_result).
Proof. reflexivity. Qed.
Definition small_quote:=normal_quote(fun _=>None).
Lemma small_budget {F} p price:small_quote p=Some price ->@fine_budget F statement_steps p price.
Proof. apply(normal_quote_sound (fun _=>None));intros f ps b sh n D H;discriminate H. Qed.
Definition small_header_price p:=match small_quote p with Some price=>price|_=>0 end.
Definition header_link_grade:=1+(small_header_price header_link_start+(1+(header_loop_price header_link_body link_per_header 255+small_header_price header_table_result))).
Definition header_parse_grade:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(header_loop_price header_step parse_per_header 256+header_link_grade)).
Lemma header_link_work {F}(s:state 64 F)n:mapped s ->has_word s(strlit "n")(n2w n) ->n<=256 ->
Qzd2.work_at s header_links header_link_grade.
Proof.
intros M N Cap;rewrite header_links_exact;unfold header_link_grade;apply seq_work_after.
- exact(fun r t k=>@small_budget F header_link_start (small_header_price header_link_start) eq_refl s r t k M).
- intros u Assigned;destruct(assignment_state _ _ _ _ Assigned) as(w & V & ->);injection V as <-.
eapply sequence_work_at;[exact M| |exact(@small_budget F header_table_result (small_header_price header_table_result) eq_refl)].
intros r t k E Good W;destruct header_step_counters as(_ & _ & Inc & Stay).
eapply N.le_trans;[exact(counted_header_work _ _ Inc Stay (@priced_header_body F _ _ (proj2 header_body_quotes))
(set_var(strlit "i")(ValWord(n2w 1))s) t 1 n r k M (bind_same _ _ _) (bind_other s (strlit "i") _ (strlit "n") _ ltac:(discriminate) N) ltac:(lia) Cap E Good W)|].
unfold header_loop_price;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma header_parse_work {F}(s:state 64 F)n:mapped s ->has_word s(strlit "n")(n2w n) ->n<=256 ->
Qzd2.work_at s header_loop_setup header_parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply fine_decl_at;[|exact E|exact Nt|exact W];intros v V;injection V as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:has_word en(strlit "n")(n2w n)) by(apply bind_other;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(seq_work_after first_header_loop header_links en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite first_header_shape in Run,Work;destruct header_step_counters as(Inc & Stay & _).
eapply N.le_trans;[exact(counted_header_work _ _ Inc Stay (@priced_header_body F _ _ (proj1 header_body_quotes))
en z 0 n out j M (bind_same _ _ _) Nen ltac:(lia) Cap Run Good Work)|].
unfold header_loop_price;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(header_link_work z n (mapped_preserved _ en _ _ Pass M));[|exact Cap].
unfold has_word;rewrite(Qz3e.framed_sound (strlit "n") first_header_loop eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
End Qz7a9.

Module Qz7aa.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305.
Import Qz7a4 Qz6 Qz2.
Import Qz7a5 Qz3c Qz51.
Import Qz7a6 Qz57 Qz56 Qz41 Qz48 Qz58 Qz1f Qz23 Qz236 Qz7d Qz7b Qzc Qz10 Qz31 Qz46 Qz1.
Import Qz7a7 Qzd2 Qzd4 Qz7a8 Qzbc Qz1cc Qz79a Qz799 Qz63.
Import Qz7a9.
Definition header_cap_guard:=match headers_body with Seq g _=>g|_=>panLang.Skip end.
Definition header_allocation k stride q:=DecCall k One(strlit "alloc")[header_area_size stride]q.
Definition header_hash_binding:=header_allocation(strlit "hashes")32 header_loop_setup.
Definition header_hs_binding:=header_allocation(strlit "hs")8 header_hash_binding.
Definition header_alloc_cost:=Eval vm_compute in match routine_price header_primitive_prices(strlit "alloc") with Some x=>x|_=>0 end.
Example header_alloc_price:routine_price header_primitive_prices(strlit "alloc")=Some header_alloc_cost.
Proof. vm_compute;reflexivity. Qed.
Definition alloc_header_grade k stride tail n:=statement_steps(header_allocation k stride tail)+(header_alloc_cost+n).
Lemma priced_header_alloc {F}(s:state 64 F) key stride q grade n:
key<>strlit "n" ->mapped s ->has_word s(strlit "n")(n2w n) ->
(forall u:state 64 F,mapped u ->has_word u(strlit "n")(n2w n) ->Qzd2.work_at u q grade) ->
Qzd2.work_at s (header_allocation key stride q)(alloc_header_grade key stride q grade).
Proof.
intros Ne M N Q;apply(returned_binding_work_at _ _ _ _ _ _ _ s (fun _ _=>True));[exact M| |].
- intros ps b rt ls Decl;split;[|auto].
intros r t k;exact(routine_price_sound _ (@header_primitive_prices_sound F) _ _ _ _ _ Decl header_alloc_price (set_locals ls(dec_clock s)) r t k M).
- intros u v Mu _;apply Q;[exact Mu|apply bind_other;[exact Ne|exact N]].
Qed.
Lemma header_cap_normal {F}(s u:state 64 F):evaluate(header_cap_guard,s)=(None,u) ->
exists n,u=s /\has_word s(strlit "n")(n2w n) /\n<=256.
Proof.
change(header_cap_guard) with (If(Cmp Lower(panLang.Const(n2w 256))(loc "n"))(Raise(strlit "BlockErr")(panLang.Const(n2w 1)))panLang.Skip).
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(eval s(Cmp Lower(panLang.Const(n2w 256))(loc "n"))) as[[[w]| |]|] eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0))) eqn:Z.
- rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(FLOOKUP _ _);try discriminate;destruct(_ && _)%bool;discriminate.
- rewrite evaluate_eqn;cbn [evaluate_body];intros [= <-];apply Bool.negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
destruct(cmp_lower_false _ _ _ G) as(x & y & X & Y & Size);injection X as <-.
exists(w2n y);rewrite n2w_w2n;auto.
Qed.
Definition capped_headers_grade:=1+(small_header_price header_cap_guard+
alloc_header_grade(strlit "hs")8 header_hash_binding(alloc_header_grade(strlit "hashes")32 header_loop_setup header_parse_grade)).
Theorem capped_headers_work {F}:@fine_budget F statement_steps headers_body capped_headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq header_cap_guard header_hs_binding) in E,W.
refine(seq_work_after header_cap_guard header_hs_binding s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@small_budget F header_cap_guard (small_header_price header_cap_guard) eq_refl s r t k M).
- intros u G;destruct(header_cap_normal _ _ G) as(n & -> & N & Cap).
apply(priced_header_alloc _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(priced_header_alloc _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(header_parse_work b n Mb Nb Cap).
Qed.
End Qz7aa.

Module Qz7ab.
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
Import Qz3 Qz1 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz29.
Import Qz1d9 Qz7b Qz17 Qzc.
Lemma database_doubling_ticks {F}:@terminating_budget F db_capacity 64.
Proof.
intros s r t M E Nt;destruct(FLOOKUP(locals s)(strlit "cap")) as[[[cap]| | ]|] eqn:C.
1:exact(bounded_doubling db_test (strlit "cap") 64 s cap r t C ltac:(apply LSL_LIMIT;reflexivity) E Nt).
all: change(evaluate(While db_test(double_local(strlit "cap")),s)=(r,t)) in E;
rewrite(evaluate_eqn(While _ _)) in E;cbn [evaluate_body] in E;
cbn [db_test db_capacity function_body guestFn_nodedb_build body eval] in E;rewrite C in E;injection E as <- <-;lia.
Qed.
Definition doubling_work:=segment_price db_capacity 64.
Lemma database_doubling_work {F}:@fine_budget F statement_steps db_capacity doubling_work.
Proof. exact(tick_work db_capacity 64 eq_refl database_doubling_ticks). Qed.
End Qz7ab.

Module Qz7ac.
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
Import Qz3 Qz1 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz236 Qz234 Qz5a Qzc Qz7d Qz2d Qz29 Qz1f.
Import Qz12 Qz6a5 Qz6a6 Qz7ab Qz7b Qz17.
Definition database_loop_extra (g:exp 64)(b:prog 64):=
match g with Cmp _ (Var Local k) _ =>Some(if bool_decide(k=strlit "cap") then doubling_work
else (statement_steps(While g b)+row_work)*window_budget 16)|_=>None end.
Definition database_constructor f:=if bool_decide(f=strlit "htab_new") then Some 163065 else None.
Definition fine_database_quote:=normal_quote_using database_loop_extra database_constructor (function_body guestFn_nodedb_build).
Definition fine_database_work:=Eval vm_compute in match fine_database_quote with Some n=>n|None=>0 end.
Lemma database_constructor_sound {F}:@normal_env F database_constructor.
Proof.
intros f ps p sh n D;unfold database_constructor;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;subst f|discriminate].
intros [= <-];apply(attempt_fixed_sound _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
Theorem fine_database_work_sound {F}:@fine_budget F statement_steps (function_body guestFn_nodedb_build) fine_database_work.
Proof.
apply(@normal_quote_using_sound F database_loop_extra database_constructor database_constructor_sound);
[|vm_compute;reflexivity].
unfold function_body;cbn [guestFn_nodedb_build body loop_obligations];split.
- intros extra [= <-] s r t k M E Nt W;pose proof(@database_doubling_work F s r t k M E Nt W) as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra [= <-];exact database_row_loop_work.
Qed.
End Qz7ac.

Module Qz7ad.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz235 Qz234 Qz7aa Qz79a.
Import Qz2d Qz7ac.
Definition capped_static_prices f:=if bool_decide(f=strlit "validate_headers") then Some capped_headers_grade else if bool_decide(f=strlit "nodedb_build") then Some fine_database_work else attempt_fixed_prices f.
Lemma capped_static_sound {F}:@normal_env F capped_static_prices.
Proof.
intros f args p sh n D;unfold capped_static_prices;destruct(bool_decide(f=strlit "validate_headers")) eqn:B.
2:{ destruct(bool_decide(f=strlit "nodedb_build")) eqn:Db;[|exact(attempt_fixed_sound _ _ _ _ _ D)].
apply bool_decide_spec in Db;subst f;intros [= <-].
rewrite(proj2(proj2 database_declarations)) in D;injection D as _ <- _;apply fine_database_work_sound. }
apply bool_decide_spec in B;subst f;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;apply capped_headers_work.
Qed.
Definition capped_attempt_prices si ph eb f:=
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else if bool_decide(f=strlit "is_valid_versioned_hashes") then Some versioned_scan_price else capped_static_prices f.
Definition capped_attempt_quote si ph eb:=normal_quote (capped_attempt_prices si ph eb) (function_body guestFn_run_attempt).
Definition capped_open_env f:=
if bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init")
then Some(0,[f]) else option_map static_cost (if bool_decide(f=strlit "is_valid_versioned_hashes") then Some versioned_scan_price else capped_static_prices f).
Definition capped_fixed_work:=Eval vm_compute in match fine_open_quote capped_open_env (function_body guestFn_run_attempt) with
|Some(n,_)=>n|None=>0 end.
Example capped_structure:fine_open_quote capped_open_env (function_body guestFn_run_attempt)=Some(capped_fixed_work,map strlit ["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Lemma capped_attempt_prices_agree si ph eb f:quoted_by (pending_price si ph eb) (capped_open_env f) (capped_attempt_prices si ph eb f).
Proof.
unfold capped_open_env,capped_attempt_prices;destruct(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,pending_price;rewrite ?E,?P;cbn [fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem capped_attempt_affine si ph eb:capped_attempt_quote si ph eb=Some(capped_fixed_work+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (capped_attempt_prices_agree si ph eb) _ _ capped_structure) as Eq;unfold capped_attempt_quote.
rewrite Eq;change(Some(capped_fixed_work+(si+(ph+(eb+0))))=Some(capped_fixed_work+si+ph+eb));f_equal;lia.
Qed.
Local Opaque guestAst guest_table capped_fixed_work capped_static_prices.
Theorem capped_reached_attempt {F} root (start:state 64 F) si ph eb:
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (capped_fixed_work+si+ph+eb).
Proof.
intros Si Ph Eb;refine(reached_quote_sound root start _ (capped_attempt_prices si ph eb) _ _ _ (default_loops _) (capped_attempt_affine si ph eb)).
intros f ps p sh n D;unfold capped_attempt_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:B3.
{ apply bool_decide_spec in B3;subst f;intros [= <-];rewrite V in D;injection D as _ <- _;apply everywhere_reached;exact(versioned_scan_sound _ versioned_scan_checked). }
intros Price;apply everywhere_reached;exact(capped_static_sound _ _ _ _ _ D Price).
Qed.
End Qz7ad.

Module Qz7ae.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz769 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz793 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Theorem request_coordinate_data {F}(start s t:state 64 F) p wit si ret:
reached Qz1d.entry_call start request_coordinates s ->code s=guest_table ->has_word s(strlit "p")p ->
has_word s(strlit "si")si ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
evaluate(request_coordinates,s)=(Some(panSem.Return ret),t) ->
exists u last,reached Qz1d.entry_call start request_payload_declarations u /\
evaluate(request_payload_declarations,u)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last /\globals u=globals s /\
has_word u(strlit "si")si /\has_word u(strlit "np")(p+n2w 16)%w /\has_word u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site E) as(v & last & A & R & Run & M1).
cbn [eval extra.OPT_MMAP] in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0) in A;injection A as <-.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R Run) as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st) in * end.
assert(Oe:has_word en(strlit "o_npr")(n2w 16)) by(apply bind_other;[discriminate|exact O]).
assert(We:has_word en(strlit "o_wit")wit) by(apply bind_other;[discriminate|exact W]).
cbn [eval extra.OPT_MMAP] in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n) in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence request_minimum request_payload_declarations bound last2 ret eq_refl Run2) as(u & Gate & Tail).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) request_minimum eq_refl bound u None C Gate) as D.
assert(K:forall key w,has_word bound key w ->has_word u key w) by(intros key w;unfold has_word;rewrite(Qz3e.framed_sound key request_minimum eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply bind_same|apply bind_other;[discriminate|]|assumption].
Qed.
Theorem allocated_request_header {F}(start s t:state 64 F) scratch p wit si ret:
mapped start ->reached Qz1d.entry_call start input_record_allocation s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
exists b last,reached Qz1d.entry_call start request_payload_declarations b /\evaluate(request_payload_declarations,b)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96))) /\
w2n si+96<=w2n(heap_next si(n2w 96)) /\w2n(heap_next si(n2w 96))<=w2n heap_limit /\has_word b(strlit "si")si /\
has_word b(strlit "np")(p+n2w 16)%w /\has_word b(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 96) val C eq_refl Alloc) as(h & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Room.
destruct(return_after_store _ _ _ _ _ _ Body) as(a & Put & Tail);destruct(store_keeps_bindings _ _ _ _ Put) as(La & Ga).
assert(Ra:reached Qz1d.entry_call start request_coordinates a) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->has_word s key w ->has_word a key w) by(intros key w Ne V;unfold has_word;rewrite La;apply bind_other;[congruence|exact V]).
assert(Si:has_word a(strlit "si")si) by(unfold has_word;rewrite La;apply bind_same).
destruct(request_coordinate_data start a last p wit si ret Ra (proj1(path_mapped _ _ _ _ M Ra))
(Keep (strlit "p") _ ltac:(discriminate) P) Si (Keep (strlit "o_npr") _ ltac:(discriminate) O) (Keep (strlit "o_wit") _ ltac:(discriminate) W) Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96)))) by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];auto.
Qed.
End Qz7ae.

Module Qz7af.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz793 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz7ae Qz4c.
Theorem outer_allocation_data {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start outer_offset_site s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
heap_ptr_at s si ->has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate(outer_offset_site,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached Qz1d.entry_call start input_record_allocation u /\evaluate(input_record_allocation,u)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals u=globals s /\has_word u(strlit "p")p /\has_word u(strlit "o_npr")(n2w 16) /\
has_word u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit /\memory u=memory s.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(returning_sequence outer_check outer_bindings s t ret eq_refl E) as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n]) by(cbn [extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(checked_slice_at_caller s a _ scratch (n2w 16) n 2 p limit C Args ltac:(lia) Check Room) as(wit & F0 & F1 & Bound).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) outer_check eq_refl s a _ C Check) as Data.
assert(G:globals a=globals s) by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sc).
assert(Pa:has_word a(strlit "p")p) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "p") outer_check eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached Qz1d.entry_call start outer_bindings a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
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
split;[exact Pe|];split;[exact O|];split;[apply bind_same|split;[exact Bound|exact(f_equal fst Data)]].
Qed.

Import Qz48 Qz76f Qz7f Qz4c.
Theorem coordinate_words {F}(start s t:state 64 F) p wit si ret:
reached Qz1d.entry_call start request_coordinates s ->code s=guest_table ->has_word s(strlit "p")p ->
has_word s(strlit "si")si ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
evaluate(request_coordinates,s)=(Some(panSem.Return ret),t) ->
exists u last,reached Qz1d.entry_call start request_payload_declarations u /\
evaluate(request_payload_declarations,u)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last /\globals u=globals s /\
has_word u(strlit "si")si /\has_word u(strlit "np")(p+n2w 16)%w /\has_word u(strlit "nlen")(wit-n2w 16)%w /\memory u=memory s /\44<=w2n(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site E) as(v & last & A & R & Run & M1).
cbn [eval extra.OPT_MMAP] in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0) in A;injection A as <-.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R Run) as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st) in * end.
assert(Oe:has_word en(strlit "o_npr")(n2w 16)) by(apply bind_other;[discriminate|exact O]).
assert(We:has_word en(strlit "o_wit")wit) by(apply bind_other;[discriminate|exact W]).
cbn [eval extra.OPT_MMAP] in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n) in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence request_minimum request_payload_declarations bound last2 ret eq_refl Run2) as(u & Gate & Tail).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) request_minimum eq_refl bound u None C Gate) as D.
assert(K:forall key w,has_word bound key w ->has_word u key w) by(intros key w;unfold has_word;rewrite(Qz3e.framed_sound key request_minimum eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
assert(EnLen:has_word bound(strlit "nlen")(wit-n2w 16)%w) by apply bind_same.
destruct(passed_ssz_guard_state bound u _ _ C Gate) as(Test & Same).
destruct(cmp_lower_false _ _ _ Test) as(x & y & X & Y & Enough).
change(has_word bound(strlit "nlen")x) in X;unfold has_word in X,EnLen;rewrite EnLen in X;injection X as <-;injection Y as <-.
split;[|split;[|split;[|split;[exact(f_equal fst D)|exact Enough]]]];apply K;unfold bound,en;repeat first[apply bind_same|apply bind_other;[discriminate|]|assumption].
Qed.
Theorem allocated_request_words {F}(start s t:state 64 F) scratch p wit si ret:
mapped start ->reached Qz1d.entry_call start input_record_allocation s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
exists b last,reached Qz1d.entry_call start request_payload_declarations b /\evaluate(request_payload_declarations,b)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96))) /\
w2n si+96<=w2n(heap_next si(n2w 96)) /\w2n(heap_next si(n2w 96))<=w2n heap_limit /\has_word b(strlit "si")si /\
has_word b(strlit "np")(p+n2w 16)%w /\has_word b(strlit "nlen")(wit-n2w 16)%w /\44<=w2n(wit-n2w 16)%w /\
(forall addr,w2n addr<w2n si ->memory b addr=memory s addr).
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 96) val C eq_refl Alloc) as(h & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Room.
destruct(return_after_store _ _ _ _ _ _ Body) as(a & Put & Tail);destruct(store_keeps_bindings _ _ _ _ Put) as(La & Ga).
assert(Ra:reached Qz1d.entry_call start request_coordinates a) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->has_word s key w ->has_word a key w) by(intros key w Ne V;unfold has_word;rewrite La;apply bind_other;[congruence|exact V]).
assert(Si:has_word a(strlit "si")si) by(unfold has_word;rewrite La;apply bind_same).
destruct(coordinate_words start a last p wit si ret Ra (proj1(path_mapped _ _ _ _ M Ra))
(Keep (strlit "p") _ ltac:(discriminate) P) Si (Keep (strlit "o_npr") _ ltac:(discriminate) O) (Keep (strlit "o_wit") _ ltac:(discriminate) W) Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len & Same & Min).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96)))) by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];split;[exact Room|];split;[exact Limit|];split;[exact Sb|];split;[exact Np|];split;[exact Len|];split;[exact Min|].
lazymatch type of Put with evaluate(_,?bound)=_=>pose proof(increment_eval bound (strlit "si") si (n2w 88) ltac:(apply bind_same)) as Dest;destruct(stored_value _ _ _ _ Put) as(v & Read);destruct(op_returns_word _ _ _ _ Read) as(word & ->);destruct(stored_word bound a _ _ _ _ Dest Read Put) as(_ & _ & Other) end.
intros addr Small;rewrite Same,Other by(intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia);lia);exact(f_equal(fun m=>m addr) Mem).
Qed.
End Qz7af.

Module Qz7b0.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz793 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz82 Qz81 Qz7f Qz48 Qz4c.
Import GasLimit.
Import Qz2c8 Qz76a Qz768 Qz75e.
Theorem checked_payload_start {F} input (start s t:state 64 F) scratch np len (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start request_payload_declarations s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "np")np ->has_word s(strlit "nlen")len ->
w2n scratch+16<dimword 64 ->w2n np+w2n len<=w2n limit ->
input_window s np input (request_start input) 4 ->
evaluate(request_payload_declarations,s)=(Some(panSem.Return ret),t) ->
payload_start input=request_start input+44.
Proof.
intros M Site Sc Np Len Gap Room Bytes E.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site E) as(v0 & t0 & V0 & R0 & E0 & _).
pose proof(eval_offset s (strlit "np") np input (request_start input) Np Bytes) as First.
change(eval s(offset_expression(strlit "np"))=Some v0) in V0;rewrite First in V0;injection V0 as <-.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R0 E0) as(v1 & t1 & V1 & R1 & E1 & _);destruct(op_returns_word _ _ _ _ V1) as(hi & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 E1) as(v2 & t2 & V2 & R2 & E2 & _);destruct(op_returns_word _ _ _ _ V2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?en)=_=>set(b:=en) in * end.
destruct(checked_prefix_path _ _ _ _ payload_after_offset_check _ _ _ _ _ R2 E2) as(after & last & Path & At & Slots & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(proj1(path_mapped _ _ _ _ M R2)) as C.
destruct(checked_request_payload b pre scratch (n2w(le32 input(request_start input))) hi rq len np limit C Sc
ltac:(unfold b;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
ltac:(unfold b;apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_same)
ltac:(unfold b;repeat (apply bind_other;[discriminate|]);exact Len) Gap Room Cut) as(Eq & _).
apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq by(pose proof(le32_bound input(request_start input));change(le32 input(request_start input)<18446744073709551616);lia).
change(w2n(n2w 44:word 64)) with 44 in Eq;rewrite payload_start_eq,Eq;reflexivity.
Qed.
End Qz7b0.

Module Qz7b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition payload_suffix_frame low(p:prog 64):=forall F(s t:state 64 F) pl wd ret,
has_word s(strlit "pl")pl ->has_word s(strlit "nwd")wd ->w2n pl+136<dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\globals t=globals s /\
forall a,w2n a<w2n pl+low \/ w2n pl+136<=w2n a ->memory t a=memory s a.
Lemma payload_suffix_return low:payload_suffix_frame low(panLang.Return(loc "pl")).
Proof. intros F s t pl wd ret P W Fit E;rewrite evaluate_eqn in E;cbn [loc evaluate_body eval] in E;rewrite P in E;
destruct(_<=?_) in E;[injection E as <- <-;auto|discriminate]. Qed.
Definition payload_scalar(e:exp 64):=forall F(s:state 64 F) wd v,has_word s(strlit "nwd")wd ->eval s e=Some v ->exists w,v=Val w.
Lemma payload_scalar_op op args:payload_scalar(Op op args).
Proof. intros F s wd v W V;destruct(op_returns_word _ _ _ _ V) as(w & ->);eexists;reflexivity. Qed.
Lemma payload_scalar_withdrawals:payload_scalar(loc "nwd").
Proof. intros F s wd v W V;change(FLOOKUP(locals s)(strlit "nwd")=Some v) in V;rewrite W in V;injection V as <-;eexists;reflexivity. Qed.
Lemma payload_suffix_store low off e q:low<=off<136 ->payload_scalar e ->payload_suffix_frame low q ->
payload_suffix_frame low(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)q).
Proof.
intros Range Scalar Tail F s t pl wd ret P W Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl);destruct(stored_value _ _ _ _ Put) as(v & V);destruct(Scalar F s wd v W V) as(x & ->).
destruct(Tail F u t pl wd ret ltac:(unfold has_word;rewrite Loc;exact P) ltac:(unfold has_word;rewrite Loc;exact W) Fit Run) as(Out & G & Keep).
split;[exact Out|];split;[congruence|];intros a Apart;rewrite Keep by exact Apart.
apply(store_scalar_other s u _ _ _ x (increment_eval _ _ _ _ P) V Put);intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Definition payload_header_suffix:=match after_fixed_count with Seq _ (Seq _ (Seq _ (Seq _ q)))=>q|_=>panLang.Skip end.
Theorem installed_header_suffix:payload_suffix_frame 80 payload_header_suffix.
Proof. repeat first[apply payload_suffix_store;[lia|apply payload_scalar_op|]|apply payload_suffix_return]. Qed.
Theorem installed_withdrawal_suffix:payload_suffix_frame 48 after_fixed_count.
Proof. repeat first[apply payload_suffix_store;[lia|first[apply payload_scalar_op|apply payload_scalar_withdrawals]|]|apply payload_suffix_return]. Qed.
End Qz7b1.

Module Qz7b2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Theorem installed_decoder_beneficiary input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\memory t si=panSem.Word(heap_next si(n2w 96)) /\
memory t(heap_next si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz437.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
exists base;split;[exact Hp|].
exact(main_decoded_beneficiary input start s t base scratch M At Hp Sc Low Fit Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run).
Qed.
End Qz7b2.

Module Qz7b3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz768 Qz77e Qz778 Qz777.
Import Qz76d Qz774 Qz77f.
Definition ensures_frontier (floor:word 64->N)(p:prog 64):=forall F(s t:state 64 F) hp ret,
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
allocated_through(floor hp)(globals t).
Lemma unchanged_heap_prefix mark p target floor:prefix_target mark [] p=Some target ->
call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")5)(before_mark mark p)=true ->
ensures_frontier floor target ->ensures_frontier floor p.
Proof.
intros Found Clean Quot F s t hp ret M H Fit E;destruct(checked_prefix_path _ _ _ _ Found _ _ _ _ _ (reached_root p s) E) as(b & last & Path & At & _ & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(u & Cut & Data).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals u=globals b),(full_globals_sound _ _ (preserves_key_sound _ 5) _ Clean s u _ (proj1 M) Cut);exact H).
pose proof(Quot F b last hp ret (path_mapped _ _ _ _ M At) Hb Fit Run) as Floor.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(v & Run2 & Out);rewrite E in Run2;injection Run2 as <-;rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
Definition record_after_alloc:=match input_record_allocation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma binding_keeps_payload_end:ensures_frontier (fun hp=>w2n hp+136) input_payload_binding.
Proof.
intros F s t hp ret M H Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_payload,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(payload_return_floor en z hp val M H Fit Call) as Floor;pose proof(mapped_preserved _ _ _ _ Call (M:mapped en)) as Mz end.
lazymatch type of Tail with evaluate(_,?en)=_=>exact(credit_check_sound _ (unrelated_heap_floor _) _ (decoder_heap_sound _) (Seq install_payload input_fields) eq_refl en last _ Mz Floor Tail Logic.I) end.
Qed.
Lemma record_body_keeps_payload_end:ensures_frontier (fun hp=>w2n hp+136) record_after_alloc.
Proof. eapply(unchanged_heap_prefix (binding_name "pl") record_after_alloc input_payload_binding);[reflexivity|vm_compute;reflexivity|exact binding_keeps_payload_end]. Qed.
Definition input_heap_floor (hp:word 64):=w2n(heap_next hp(n2w 96))+136.
Lemma input_alloc_keeps_payload_end:ensures_frontier input_heap_floor input_record_allocation.
Proof.
intros F s t hp ret M H Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 96) val (proj1 M) eq_refl Call) as(p & Ptr & _ & Cap & -> & _ & G);pose proof(mapped_preserved _ _ _ _ Call (M:mapped en)) as Mz end.
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Hz:heap_ptr_at z(heap_next hp(n2w 96))) by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(_,?en)=_=>exact(record_body_keeps_payload_end F en last (heap_next hp(n2w 96)) ret Mz Hz Cap Tail) end.
Qed.
Theorem stateless_decoder_reservation:ensures_frontier input_heap_floor(function_body guestFn_decode_stateless_input).
Proof. apply(unchanged_heap_prefix (binding_name "si") _ input_record_allocation);[reflexivity|vm_compute;reflexivity|exact input_alloc_keeps_payload_end]. Qed.
End Qz7b3.

Module Qz7b4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz7b3 Qz774 Qz243.
Lemma returning_tail_globals {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\globals t=globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Import Qzb1.
Definition decoded_object_end (si:word 64):=N.max (w2n si+96) (input_heap_floor si).
Theorem host_blob_reservation input (start s t:state 64 HostMemory) base ret:
mapped start ->reached Qz1d.entry_call start host_blob_binding s ->heap_ptr_at s base ->
w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
allocated_through(decoded_object_end si)(globals t).
Proof.
intros M R Hp Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_globals _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz7e.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz1d.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
change(allocated_through (decoded_object_end(heap_next base(n2w(LENGTH input)+n2w 8)%w)) (globals last));rewrite Mem.
lazymatch type of Run with evaluate(_,?entry)=_=>pose proof(stateless_decoder_reservation HostMemory entry end_ _ ret (path_mapped _ _ _ _ M EndR) Hnew Limit Run) as Floor end.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
destruct Floor as(hp & Ptr & Lo & Hi);exists hp;split;[exact Ptr|];split;[|exact Hi].
unfold decoded_object_end;apply N.max_lub;[|exact Lo].
pose proof(rounded_heap_interval si 96 ltac:(change(w2n si<=2952790016) in Limit;change(dimword 64) with 18446744073709551616;lia)) as Room.
unfold input_heap_floor in Lo;lia.
Qed.
End Qz7b4.

Module Qz7b5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b4 Qz7b3 Qz774 Qz243.
Theorem host_decoder_reservation input (start s t:state 64 HostMemory) base ret:
mapped start ->reached Qz1d.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
allocated_through(decoded_object_end(heap_next base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M R Hp Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz1d.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(host_blob_reservation input start a t base ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) Fit Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoder_reservation input(start s t:state 64 HostMemory)base:
mapped start ->reached Qz1d.entry_call start input_call s ->heap_ptr_at s base ->
w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
allocated_through(decoded_object_end(heap_next base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M Site Hp Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz7e.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz1d.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(host_decoder_reservation input start en u base rv M At Hp Fit Al O H Dom Run) as Floor end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exact Floor.
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Theorem installed_decoder_reservation input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\
allocated_through(decoded_object_end(heap_next base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz437.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
exists base;split;[exact Hp|].
exact(main_decoder_reservation input start s t base M At Hp Fit Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run).
Qed.
End Qz7b5.

Module Qz7b6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz774.
Import Qz78c Qz78d.
Definition length_workspace {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\allocated_through(w2n scratch+32)(globals s).
Lemma length_allocations_keep_chunk:forallb(entry_ok(strlit "ssz_len_chunk")ssz_allocation_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma initial_length_chunk {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->
FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)).
Proof. intro E;refine(installed_literal _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
Theorem initialized_length_workspace {F}(s t:state 64 F) ret:mapped s ->length_workspace s ->
evaluate(function_body guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->length_workspace t.
Proof.
intros M (old & S & hp & H & Gap & Fit) E.
change(evaluate(Seq ssz_initial_guard (Seq(allocate_global_bytes(strlit "ssz_len_chunk")32)(Seq(allocate_global_bytes(strlit "ssz_offs")64)ssz_after_offsets)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(ssz_initial_guard,s)) as[r a] eqn:Guard in E.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) ssz_initial_guard eq_refl s a r (proj1 M) Guard) as Data.
destruct r as[r|] in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(mapped_preserved _ _ _ _ Guard M) as Ma;destruct(returning_sequence(allocate_global_bytes(strlit "ssz_len_chunk")32) _ a t ret eq_refl E) as(b & First & E1).
destruct(allocate_global_layout a b _ 32 hp (proj1 Ma) ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H) Fit eq_refl First) as(Room1 & Hi1 & _ & G1).
pose proof(mapped_preserved _ _ _ _ First Ma) as Mb.
set(tail:=Seq(allocate_global_bytes(strlit "ssz_offs")64)ssz_after_offsets) in E1.
assert(Floor:allocated_through(w2n hp+32)(globals b)) by(exists(heap_next hp(n2w 32));split;[rewrite G1,!FLOOKUP_UPDATE;reflexivity|lia]).
exists hp;split.
- rewrite(run_keeps_key _ _ length_allocations_keep_chunk (tail,b) (proj1 Mb) eq_refl _ _ E1);change(FLOOKUP(globals b)(strlit "ssz_len_chunk")=Some(ValWord hp));rewrite G1,FLOOKUP_UPDATE;reflexivity.
- exact(credit_check_sound _ (unrelated_heap_floor _) allocator_only (allocator_heap_floor _) tail eq_refl b t _ Mb Floor E1 Logic.I).
Qed.
End Qz7b6.

Module Qz7b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78c Qz78d Qz78e Qz4d1 Qza.
Import Qz78f Qz7b6.
Example length_path_checks:
forallb(entry_ok(strlit "ssz_len_chunk")before_ssz_calls)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_len_chunk")after_ssz_calls)(functions guestAst)=true /\
keeps_key(strlit "ssz_len_chunk")after_ssz_calls after_ssz_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem decoder_length_workspace {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->
decode_mark p=true ->reached Qz1d.entry_call s p u ->length_workspace u.
Proof.
intros M Base Initial Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_decode first_initializer _ entry u p C eq_refl Mark Tail) as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem) C) as Ca.
destruct(skip_before_decode sha_start _ a u p Ca eq_refl Mark T1) as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha) Ca) as Cb.
destruct(skip_before_decode sponge_start _ b u p Cb eq_refl Mark T2) as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) as Cc.
destruct(skip_before_decode ssz_start after_ssz_startup c u p Cc eq_refl Mark T3) as(d & SSZ & T4).
destruct workspace_path_checks as(_ & _ & _ & _ & Ex & NoInit & Marks & Pure);destruct length_path_checks as(Pre & Post & PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(run_keeps_key _ _ Pre (sponge_start,b) Cb eq_refl _ _ Sponge) as Z3.
pose proof(run_keeps_key _ _ Pre (sha_start,a) Ca eq_refl _ _ Sha) as Z2.
pose proof(run_keeps_key _ _ Pre (first_initializer,entry) C eq_refl _ _ Mem) as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as(hp & Hp & Lo & Hi).
assert(Old:length_workspace c) by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n heap_limit);change(2701132496<=w2n hp) in Lo;lia]]).
destruct(ordinary_call_exit _ _ _ _ _ SSZ Logic.I) as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_init")=Some([],(function_body guestFn_ssz_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc Fn Look) as ->.
assert(Mc:mapped c) by(exact(mapped_preserved _ _ _ _ Sponge (mapped_preserved _ _ _ _ Sha (mapped_preserved _ _ _ _ Mem M)))).
destruct(initialized_length_workspace (set_locals ls2(dec_clock c)) z rv Mc Old Run) as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cc) as Cz.
set(d:=set_locals(locals c)z) in T4.
exists scratch;split;[rewrite(proj2(reached_keeps_key _ _ Post after_ssz_startup d p u Cz PostSafe T4));exact Sc|].
refine(runtime_heap_floor after_ssz_startup d (w2n scratch+32) Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_ssz_startup d q y Cz NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz7b7.

Module Qz7b8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Definition padded_chunk (len:exp 64):prog 64:=
Seq(discard "memzero"[loc "out";panLang.Const(n2w 32)])
(Seq(discard "memcpy"[loc "out";loc "p";len])(panLang.Return(panLang.Const(n2w 0)))).
Lemma padded_chunk_frame {F}(s t:state 64 F) len n dst ret:
code s=guest_table ->has_word s(strlit "out")dst ->n<=32 ->w2n dst+32<=dimword 64 ->
(forall u:state 64 F,locals u=locals s ->eval u len=Some(ValWord(n2w n))) ->
evaluate(padded_chunk len,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t(w2n dst)32.
Proof.
intros C Out Small Fit Len E;unfold padded_chunk in E.
destruct(returning_sequence (discard "memzero"[loc "out";panLang.Const(n2w 32)]) _ _ _ _ eq_refl E) as(u & Clear & Tail).
destruct(returning_sequence (discard "memcpy"[loc "out";loc "p";len]) _ _ _ _ eq_refl Tail) as(z & Copy & Ret).
rewrite(return_zero_state _ _ _ Ret).
destruct(dynamic_clear_range s u (loc "out") (panLang.Const(n2w 32)) dst 32 C Out eq_refl ltac:(vm_compute;reflexivity) Fit Clear) as(L & _ & W).
assert(O:has_word u(strlit "out")dst) by(unfold has_word;rewrite L;exact Out).
pose proof(Qz3fa.copy_call_range u z (loc "out") (loc "p") len dst n (eq_trans(evaluate_code_invariant _ _ _ _ Clear)C) O (Len u L)
ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy) as W2.
intros a Sep;change(memory z a=memory s a);rewrite(W2 a) by lia;exact(W a Sep).
Qed.
Theorem htr_u64_output {F}(s t:state 64 F) dst ret:
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_htr_u64_at,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t(w2n dst)32.
Proof. intros C O Fit E;exact(padded_chunk_frame s t (panLang.Const(n2w 8)) 8 dst ret C O ltac:(lia) Fit (fun _ _=>eq_refl) E). Qed.
End Qz7b8.

Module Qz7b9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Fixpoint byte_output_check key width (p:prog 64):bool:=match p with
|Dec k _ _ b=>bool_decide(k<>key) && byte_output_check key width b
|Assign Local k _=>bool_decide(k<>key)
|Seq a b=>byte_output_check key width a && byte_output_check key width b
|StoreByte a _=>match fixed_offset key a with Some off=>off <? width|None=>false end
|panLang.Return _=>true|_=>false end.
Lemma byte_output_sound {F} key width p:byte_output_check key width p=true ->
forall(s t:state 64 F) out r a,has_word s key out ->w2n out+width<=dimword 64 ->
(w2n a+8<=w2n out \/w2n out+width<=w2n a) ->evaluate(p,s)=(r,t) ->
memory t a=memory s a /\(r=None ->has_word t key out).
Proof.
induction p;cbn [byte_output_check];intro Ch;try discriminate Ch;intros st t out r a K Room Sep E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- apply andb_true_iff in Ch as(D & Ch);apply bool_decide_spec in D.
destruct(eval st e) as[val|] eqn:V;[|injection E as <- <-;auto];destruct(bool_decide _) eqn:Sh;[|injection E as <- <-;auto].
destruct(evaluate(p,_)) as[o u] eqn:Run;injection E as <- <-.
assert(B:has_word(set_var m val st)key out) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
destruct(IHp Ch _ _ out o a B Room Sep Run) as(M & W).
split;[exact M|intro Normal;specialize(W Normal);change(FLOOKUP(res_var(locals u)(m,FLOOKUP(locals st)m))key=Some(ValWord out));rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence || exact W].
- destruct v;try discriminate Ch;apply bool_decide_spec in Ch.
destruct(eval st e) as[val|];[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;split;try reflexivity;try solve[auto];intro Done.
unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K.
- destruct(fixed_offset key e) as[off|] eqn:A;[|discriminate Ch];apply N.ltb_lt in Ch.
rewrite(fixed_address _ _ _ _ _ A K) in E;destruct(eval st e0) as[[[w]| | ]|];try solve[injection E as <- <-;auto].
cbn [ValWord] in E;unfold mem_store_byte in E;destruct(memory st(byte_align _));destruct(classical_dec _);injection E as <- <-;split;try solve[auto];try reflexivity.
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as[Eq|];[|reflexivity].
exfalso;subst a;unfold byte_align in Sep;rewrite w2n_align,frame_slot_offset in Sep by lia;change((w2n out+off)/8*8+8<=w2n out \/ w2n out+width<=(w2n out+off)/8*8) in Sep;lia.
- apply andb_true_iff in Ch as(A & B);destruct(evaluate(p1,st)) as[o u] eqn:P.
destruct(IHp1 A _ _ _ o a K Room Sep P) as(M & W);destruct o;[injection E as <- <-;auto|].
destruct(IHp2 B _ _ _ r a (W eq_refl) Room Sep E) as(N & H);split;[congruence|exact H].
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;split;try reflexivity;congruence.
Qed.
Example sha_pair_output_check:byte_output_check(strlit "out")32(function_body guestFn_sha256_pair)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sha_pair_frame {F}(s t:state 64 F) out r:
has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_sha256_pair,s)=(r,t) ->unchanged_around_bytes s t(w2n out)32.
Proof. intros O Room E a Sep;exact(proj1(byte_output_sound _ _ _ sha_pair_output_check s t out r a O Room Sep E)). Qed.
End Qz7b9.

Module Qz7ba.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Definition chunk_guard:=Cmp NotLower (panLang.Const(n2w 32))(loc "n").
Definition long_vector:=match function_body guestFn_htr_bytes_vector with Seq _ q=>q|_=>panLang.Skip end.
Lemma short_vector_output {F}(s t:state 64 F) n out ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<=32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Nw Small Room E.
change(evaluate(Seq(If chunk_guard(padded_chunk(loc "n"))panLang.Skip)long_vector,s)=(Some(panSem.Return ret),t)) in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 1))).
{ cbn [chunk_guard eval loc];rewrite Nw;cbn [ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 32:word 64)) with 32;rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
assert(B:(32 <? n)=false) by(apply N.ltb_ge;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;
cbn [evaluate_body] in E;rewrite Test in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct(evaluate(padded_chunk(loc "n"),s)) as[[r|]u] eqn:P;[injection E as -> <-|exfalso;exact(ends_path_sound (padded_chunk(loc "n")) eq_refl s u P)].
refine(padded_chunk_frame s u (loc "n") n out ret C O Small Room _ P).
intros x L;change(has_word x(strlit "n")(n2w n));unfold has_word;rewrite L;exact Nw.
Qed.
Lemma sha_pair_call_frame {F}(s t:state 64 F) lhs rhs dst out:
code s=guest_table ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "sha256_pair"[lhs;rhs;dst],s)=(None,t) ->unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O in Args;destruct(eval s lhs), (eval s rhs);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "sha256_pair")=Some([(strlit "input_a",One);(strlit "input_b",One);(strlit "out",One)],(function_body guestFn_sha256_pair,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>refine(sha_pair_frame st z out _ _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz7ba.

Module Qz7bb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import asm.
Import Qz7b8 Qz7b9.
Definition scalar_writer f dst value:prog 64:=panLang.Call(Some(None,None)) f [dst;value].
Definition write_range (key:mlstring)(width:N)(p:prog 64):=forall F(s t:state 64 F) dst ret,
code s=guest_table ->has_word s key dst ->w2n dst+width<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t(w2n dst)width.
Lemma scalar_writer_range f key param width body:
FLOOKUP guest_table f=Some([(key,One);(param,One)],(body,One)) ->key<>param ->write_range key width body ->
forall F(s t:state 64 F) dst value base,code s=guest_table ->eval s dst=Some(ValWord base) ->
w2n base+width<=dimword 64 ->evaluate(scalar_writer f dst value,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t(w2n base)width.
Proof.
intros Fn Dist Writer F s t dst value base C D Room E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D in Args;destruct(eval s value);[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|];lazymatch type of Run with evaluate(_,?en)=_=>refine(Writer F en z base ret C _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn [List.rev List.app ALOOKUP];destruct(decide _);[congruence|];destruct(decide _);congruence.
Qed.
Lemma st_le32_range:write_range(strlit "p")4(function_body guestFn_st_le32).
Proof.
intros F s t base ret C D Room E a Sep;apply(proj1(byte_output_sound (strlit "p") 4 (function_body guestFn_st_le32)
ltac:(vm_compute;reflexivity) s t base _ a D Room Sep E)).
Qed.
Definition little_word dst value:=scalar_writer(strlit "st_le32")dst value.
Example little_word_decl:FLOOKUP guest_table(strlit "st_le32")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le32,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem st_le64_range:write_range(strlit "p")8(function_body guestFn_st_le64).
Proof.
intros F s t base ret C D Room E.
lazymatch type of E with evaluate(_,s)=_=>change(evaluate(Seq(little_word(loc "p")(loc "v"))
(Seq(little_word(increment(strlit "p")(n2w 4))(panLang.Shift ast.Lsr(loc "v")(panLang.Const(n2w 32))))
(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t)) in E end.
destruct(returning_sequence (little_word _ _) _ _ _ _ eq_refl E) as(u & Lo & Tail).
destruct(returning_sequence (little_word _ _) _ _ _ _ eq_refl Tail) as(z & Hi & Ret).
pose proof(scalar_writer_range _ _ _ _ _ little_word_decl ltac:(discriminate) st_le32_range) as W.
destruct(W F s u (loc "p") _ base C D ltac:(lia) Lo) as(L & Low).
assert(P:has_word u(strlit "p")base) by(unfold has_word;rewrite L;exact D).
assert(Plus:w2n(base+n2w 4)%w=w2n base+4) by(apply frame_slot_offset;lia).
destruct(W F u z (increment(strlit "p")(n2w 4)) _ (base+n2w 4)%w (eq_trans(evaluate_code_invariant _ _ _ _ Lo)C) (increment_eval _ _ _ _ P)
ltac:(rewrite Plus;lia) Hi) as(_ & High).
rewrite(return_zero_state _ _ _ Ret);intros a Sep;change(memory z a=memory s a);rewrite(High a) by(rewrite Plus;lia);apply Low;lia.
Qed.
End Qz7bb.

Module Qz7bc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz7bb.
Definition length_chunk:exp 64:=Var Global(strlit "ssz_len_chunk").
Definition clear_length:=dynamic_clear length_chunk(panLang.Const(n2w 32)).
Definition store_length:=scalar_writer(strlit "st_le64")length_chunk(loc "len").
Definition hash_length:=discard "sha256_pair"[loc "root";length_chunk;loc "out"].
Theorem mix_length_frame {F}(s t:state 64 F) scratch out ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
has_word s(strlit "out")out ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_mix_in_length,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;change(evaluate(Seq clear_length(Seq store_length(Seq hash_length(panLang.Return(panLang.Const(n2w 0))))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence clear_length _ _ _ _ eq_refl E) as(u & Clear & Tail).
destruct(returning_sequence store_length _ _ _ _ eq_refl Tail) as(v & Store & Last).
destruct(returning_sequence hash_length _ _ _ _ eq_refl Last) as(z & Hash & Ret).
destruct(dynamic_clear_range s u length_chunk (panLang.Const(n2w 32)) scratch 32 C Sc eq_refl ltac:(vm_compute;reflexivity) Fit Clear) as(Lu & Gu & Wu).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le64,One))) by(vm_compute;reflexivity).
assert(Su:eval u length_chunk=Some(ValWord scratch)) by(change(FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch));rewrite Gu;exact Sc).
destruct(scalar_writer_range _ _ _ _ _ Fn ltac:(discriminate) st_le64_range F u v length_chunk (loc "len") scratch Cu Su ltac:(lia) Store) as(Lv & Wv).
assert(Ov:has_word v(strlit "out")out) by(unfold has_word;rewrite Lv,Lu;exact O).
pose proof(sha_pair_call_frame v z (loc "root") length_chunk (loc "out") out (eq_trans(evaluate_code_invariant _ _ _ _ Store)Cu) Ov Room Hash) as Wz.
rewrite(return_zero_state _ _ _ Ret);intros a S D;change(memory z a=memory s a);rewrite(Wz a D),(Wv a) by lia;exact(Wu a S).
Qed.
End Qz7bc.

Module Qz7bd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Lemma normal_guarded_while {F}(P:state 64 F->Prop) g body:
ordinary_with_bytes body=true ->
(forall s t w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(body,dec_clock s)=(None,t) ->P t) ->
forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Step s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t Inv E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb _) eqn:On in E;[|injection E as <-;exact Inv].
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock s=?0) eqn:T;[discriminate E|apply N.eqb_neq in T].
destruct(evaluate(body,dec_clock s)) as[[r|]u] eqn:B in E.
- pose proof(byte_flow_sound body Safe _ _ _ B) as Bad;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B) as Time;change(clock u<=clock s-1) in Time.
exact(IH(clock u) ltac:(lia) u eq_refl t (Step s u w Inv G Nz B) E).
Qed.
Definition merkle_stride k:=indexed_address(strlit "buf")(strlit "j")k.
Definition merkle_right:=Op Add[loc "buf";Panop Mul[loc "j";panLang.Const(n2w 64)];panLang.Const(n2w 32)].
Definition compress_pair:=discard "sha256_pair"[merkle_stride 64;merkle_right;merkle_stride 32].
Definition advance_pair:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition layer_loop:=While(Cmp Less(loc "j")(loc "half"))(Seq compress_pair advance_pair).
Theorem merkle_pair_layer {F}(s t:state 64 F) buf half size:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "j")(n2w 0) ->has_word s(strlit "half")(n2w half) ->
half<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->
evaluate(layer_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n buf)(size*32).
Proof.
intros C Buf J Half Small Cap Room E a Sep.
set(P:=fun u:state 64 F=>code u=guest_table /\has_word u(strlit "buf")buf /\has_word u(strlit "half")(n2w half) /\
memory u a=memory s a /\exists i,i<=half /\has_word u(strlit "j")(n2w i)).
assert(Init:P s) by(unfold P;split;[exact C|];split;[exact Buf|];split;[exact Half|];split;[reflexivity|exists 0;split;[lia|exact J]]).
assert(R:P t).
{ refine(normal_guarded_while P (Cmp Less(loc "j")(loc "half")) (Seq compress_pair advance_pair) eq_refl _ s t Init E).
intros st u w (Code & B & H & Cell & i & I & Ji) G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia]).
assert(Bh:w2n(n2w half:word 64)=half) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia]).
pose proof(small_signed_lt st _ _ _ _ _ Ji H ltac:(rewrite Bi;change(INT_MIN 64) with 9223372036854775808;change(2^58) with 288230376151711744 in Cap;lia) ltac:(rewrite Bh;change(INT_MIN 64) with 9223372036854775808;change(2^58) with 288230376151711744 in Cap;lia) G Nz) as Less;rewrite Bi,Bh in Less.
destruct(seq_done _ _ _ _ Step) as(z & Hash & Inc).
assert(D:eval(dec_clock st)(merkle_stride 32)=Some(ValWord(buf+n2w(i*32))%w)).
{ unfold merkle_stride;rewrite(indexed_eval (dec_clock st) _ _ _ _ 32 B Ji);unfold indexed_word;rewrite word_mul_n2w;reflexivity. }
assert(Offset:w2n(buf+n2w(i*32))%w=w2n buf+i*32) by(apply frame_slot_offset;lia).
pose proof(sha_pair_call_frame (dec_clock st) z _ _ _ _ Code D ltac:(rewrite Offset;lia) Hash) as W.
destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I) as(vs & pc & ls & sh & ret & mid & Args & Look & Run & _ & Eq).
assert(L:locals z=locals st) by(rewrite Eq;reflexivity).
assert(Jz:has_word z(strlit "j")(n2w i)) by(unfold has_word;rewrite L;exact Ji).
rewrite evaluate_eqn in Inc;cbn [advance_pair evaluate_body] in Inc;rewrite(increment_eval z _ _ (n2w 1) Jz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _) in Inc;[injection Inc as <-|discriminate Inc].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code)|];split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact B|].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact H|].
split;[exact(eq_trans(W a ltac:(rewrite Offset;lia))Cell)|exists(i+1);split;[lia|unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2(proj2 R)))).
Qed.
End Qz7bd.

Module Qz7be.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Definition half_count:exp 64:=panLang.Shift ast.Lsr(loc "cur")(panLang.Const(n2w 1)).
Definition halve_layer:prog 64:=Assign Local(strlit "cur")(loc "half").
Definition combine_layer:=Dec(strlit "half")One half_count
(Dec(strlit "j")One(panLang.Const(n2w 0))(Seq layer_loop halve_layer)).
Definition combine_layers:=While(Cmp Less(panLang.Const(n2w 1))(loc "cur"))combine_layer.
Lemma layer_half_eval {F}(s:state 64 F) n:has_word s(strlit "cur")(n2w n) ->n<dimword 64 ->
eval s half_count=Some(ValWord(n2w(n/2))).
Proof.
intros Nw Small;cbn [half_count eval loc];rewrite Nw.
change(Some(ValWord(word_lsr(n2w n:word 64)1))=Some(ValWord(n2w(n/2)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Small;reflexivity.
Qed.
Lemma combine_one_layer {F}(s t:state 64 F) buf n size:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "cur")(n2w n) ->
n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(combine_layer,s)=(None,t) ->
has_word t(strlit "cur")(n2w(n/2)) /\unchanged_around_bytes s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E;destruct(normal_decl _ _ _ _ _ _ E) as(val & fin & V & Body & ->).
rewrite(layer_half_eval s n Nw ltac:(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia)) in V;injection V as <-.
destruct(normal_decl _ _ _ _ _ _ Body) as(val & z & [= <-] & SeqRun & ->).
destruct(seq_done _ _ _ _ SeqRun) as(mid & Inner & Inc).
lazymatch type of Inner with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Half:has_word b(strlit "half")(n2w(n/2))) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:has_word b(strlit "buf")buf) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf).
assert(J:has_word b(strlit "j")(n2w 0)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(merkle_pair_layer b mid buf (n/2) size C B J Half ltac:(lia) Cap Room Inner) as Mem.
assert(Hm:has_word mid(strlit "half")(n2w(n/2))) by(unfold has_word;rewrite(framed_sound (strlit "half") layer_loop eq_refl _ _ _ Inner Logic.I);exact Half).
rewrite evaluate_eqn in Inc;cbn [halve_layer evaluate_body eval loc] in Inc;rewrite Hm in Inc;destruct(is_valid_value _ _ _ _) in Inc;[injection Inc as <-|discriminate Inc].
split;[apply leave_word;[discriminate|];apply leave_word;[discriminate|];apply bind_same|exact Mem].
Qed.
Theorem combine_layers_range {F}(s t:state 64 F) buf n size:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "cur")(n2w n) ->
n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(combine_layers,s)=(None,t) ->
unchanged_around_bytes s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E a Sep.
set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "buf")buf /\ memory x a=memory s a /\
exists i,i<=size /\has_word x(strlit "cur")(n2w i)).
assert(Init:P s) by(unfold P;repeat split;try assumption;exists n;auto).
assert(End:P t).
{ refine(normal_guarded_while P _ combine_layer eq_refl _ s t Init E).
intros x z w (Code & B & Mem & i & I & Curr) _ _ Run.
destruct(combine_one_layer (dec_clock x) z buf i size Code B Curr I Cap Room Run) as(K & W).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold has_word;rewrite(framed_sound (strlit "buf") combine_layer eq_refl _ _ _ Run Logic.I);exact B|].
split;[exact(eq_trans(W a Sep)Mem)|exists(i/2);split;[lia|exact K]]. }
exact(proj1(proj2(proj2 End))).
Qed.
End Qz7be.

Module Qz7bf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Definition next_zero_hash:exp 64:=Op Add[Var Global(strlit "zero_hashes");Panop Mul[loc "d";panLang.Const(n2w 32)]].
Definition extend_root:=discard "sha256_pair"[loc "buf";next_zero_hash;loc "buf"].
Definition advance_depth:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition extend_loop:=While(Cmp Less(loc "d")(loc "target"))(Seq extend_root advance_depth).
Lemma merkle_extend_range {F}(s t:state 64 F) buf:code s=guest_table ->has_word s(strlit "buf")buf ->
w2n buf+32<=dimword 64 ->evaluate(extend_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n buf)32.
Proof.
intros C Buf Fit E a Sep;set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "buf")buf /\memory x a=memory s a).
assert(R:P t).
{ refine(normal_guarded_while P _ (Seq extend_root advance_depth) eq_refl _ s t (conj C(conj Buf eq_refl)) E).
intros x u w (Code & B & M) _ _ Run;destruct(seq_done _ _ _ _ Run) as(z & Hash & D).
pose proof(sha_pair_call_frame (dec_clock x) z (loc "buf") next_zero_hash (loc "buf") buf Code B Fit Hash) as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold has_word;rewrite(framed_sound (strlit "buf") (Seq extend_root advance_depth) eq_refl _ _ _ Run Logic.I);exact B|].
rewrite evaluate_eqn in D;cbn [advance_depth evaluate_body] in D;destruct(eval z _);[destruct(is_valid_value _ _ _ _)|];try discriminate D;injection D as <-.
exact(eq_trans(W a Sep)M). }
exact(proj2(proj2 R)).
Qed.
Definition deliver_root:=discard "memcpy"[loc "out";loc "buf";panLang.Const(n2w 32)].
Definition release_merkle:=discard "heap_release"[loc "mark"].
Definition extension_tail:=Seq extend_loop(Seq deliver_root(Seq release_merkle(panLang.Return(panLang.Const(n2w 0))))).
Theorem merkle_extension_tail {F}(s t:state 64 F) buf out ret:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "out")out ->
w2n buf+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(extension_tail,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/ w2n buf+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B O Fit Room E;destruct(seq_return_after extend_loop _ _ _ _ (fun x z v X=>byte_flow_sound extend_loop eq_refl x z _ X) E) as(u & Loop & Body).
destruct(returning_sequence deliver_root _ _ _ _ eq_refl Body) as(v & Copy & Rest).
destruct(returning_sequence release_merkle _ _ _ _ eq_refl Rest) as(z & Rel & R).
pose proof(merkle_extend_range s u buf C B Fit Loop) as W.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out")extend_loop eq_refl _ _ _ Loop Logic.I);exact O).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) as Cu.
pose proof(Qz3fa.copy_call_range u v (loc "out")(loc "buf")(panLang.Const(n2w 32)) out 32 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Room Copy) as V.
destruct(ordinary_call_exit _ _ _ _ _ Rel Logic.I) as(vs & pc & ls & sh & rv & mid & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) in L;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn L) as ->.
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(last & StorePtr & End).
rewrite(return_zero_state _ _ _ End) in R;rewrite(return_zero_state _ _ _ R).
rewrite evaluate_eqn in StorePtr;cbn [evaluate_body] in StorePtr;destruct(eval _ _) in StorePtr;[destruct(is_valid_value _ _ _ _) in StorePtr|];try discriminate StorePtr;injection StorePtr as <-.
intros a S D;change(memory v a=memory s a);rewrite(V a D);exact(W a S).
Qed.
End Qz7bf.

Module Qz7c0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz37f.
Definition pack_count_expr:exp 64:=panLang.Shift ast.Lsr(increment(strlit "n")(n2w 31))(panLang.Const(n2w 5)).
Definition pack_size_expr:exp 64:=Panop Mul[loc "count";panLang.Const(n2w 32)].
Definition pack_copy:=discard "memcpy"[loc "buf";loc "p";loc "n"].
Definition pack_padding:=dynamic_clear(Op Add[loc "buf";loc "n"])(Op Sub[pack_size_expr;loc "n"]).
Definition pack_result:prog 64:=panLang.Return(panLang.RStruct[loc "buf";loc "count"]).
Lemma pack_count_eval {F}(s:state 64 F) n:has_word s(strlit "n")(n2w n) ->n+31<dimword 64 ->
eval s pack_count_expr=Some(ValWord(n2w((n+31)/32))).
Proof.
intros Nw Fit;cbn [pack_count_expr eval increment extra.OPT_MMAP];rewrite Nw.
change(Some(ValWord(word_lsr((n2w n:word 64)+n2w 31)%w 5))=Some(ValWord(n2w((n+31)/32)))).
rewrite word_add_n2w,word_lsr_n2w_div,w2n_n2w,N.mod_small by lia;reflexivity.
Qed.
Lemma pack_size_eval {F}(s:state 64 F) count:has_word s(strlit "count")(n2w count) ->
eval s pack_size_expr=Some(ValWord(n2w(count*32))).
Proof. intro Count;cbn [pack_size_expr eval loc extra.OPT_MMAP];rewrite Count;change(Some(ValWord((n2w count:word 64)*n2w 32)%w)=Some(ValWord(n2w(count*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition pack_tail:=Seq pack_copy(Seq pack_padding pack_result).
Lemma pack_tail_frame {F}(s t:state 64 F) buf n count ret:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "count")(n2w count) ->
n<=count*32 ->count*32+32<dimword 64 ->w2n buf+count*32<dimword 64 ->
evaluate(pack_tail,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(n2w count)] /\unchanged_around_bytes s t(w2n buf)(count*32).
Proof.
intros C Buf Nw Count Low Fit Room E;destruct(returning_sequence pack_copy _ _ _ _ eq_refl E) as(u & Copy & Rest).
destruct(returning_sequence pack_padding _ _ _ _ eq_refl Rest) as(z & Pad & R).
pose proof(Qz3fa.copy_call_range s u (loc "buf")(loc "p")(loc "n")buf n C Buf Nw ltac:(lia) ltac:(lia) Copy) as W.
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & Run & _ & Eq).
assert(L:locals u=locals s) by(rewrite Eq;reflexivity).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite L;exact Buf).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite L;exact Nw).
assert(Ku:has_word u(strlit "count")(n2w count)) by(unfold has_word;rewrite L;exact Count).
assert(Addr:eval u(Op Add[loc "buf";loc "n"])=Some(ValWord(buf+n2w n)%w)) by(exact(add_locals_eval u "buf" "n" buf (n2w n) Bu Nu)).
assert(Size:eval u(Op Sub[pack_size_expr;loc "n"])=Some(ValWord(n2w(count*32-n)))).
{ cbn [eval extra.OPT_MMAP loc];rewrite(pack_size_eval u count Ku),Nu;rewrite n2w_sub by exact Low;reflexivity. }
assert(End:w2n(buf+n2w n)%w=w2n buf+n) by(apply frame_slot_offset;lia).
destruct(dynamic_clear_range u z _ _ (buf+n2w n)%w (count*32-n) (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) Addr Size
ltac:(lia) ltac:(rewrite End;lia) Pad) as(Lz & _ & P).
assert(Bz:has_word z(strlit "buf")buf) by(unfold has_word;rewrite Lz;exact Bu).
assert(Kz:has_word z(strlit "count")(n2w count)) by(unfold has_word;rewrite Lz;exact Ku).
rewrite evaluate_eqn in R;cbn [pack_result evaluate_body eval loc extra.OPT_MMAP] in R;rewrite Bz,Kz in R.
injection R as <- <-.
split;[reflexivity|];intros a Sep;change(memory z a=memory s a);rewrite(P a) by(rewrite End;lia);apply W;lia.
Qed.
Theorem pack_bytes_output {F}(s t:state 64 F) hp n ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")(n2w n) ->
n+63<dimword 64 ->evaluate(function_body guestFn_pack_bytes,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in ret=panSem.RStruct[ValWord hp;ValWord(n2w count)] /\
w2n hp+count*32<=w2n(heap_next hp(n2w(count*32))) /\w2n(heap_next hp(n2w(count*32)))<=w2n heap_limit /\
unchanged_around_bytes s t(w2n hp)(count*32).
Proof.
intros C H Fit Nw Small E;set(count:=(n+31)/32);cbv zeta;fold count.
change(evaluate(Dec(strlit "count")One pack_count_expr(DecCall(strlit "buf")One(strlit "alloc")[pack_size_expr]pack_tail),s)=(Some(panSem.Return ret),t)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & V & Body & ->).
rewrite(pack_count_eval s n Nw ltac:(lia)) in V;injection V as <-;fold count in Body|-*.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Count:has_word b(strlit "count")(n2w count)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(pack_size_eval b count Count) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(C:code b=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w(count*32)) val C eq_refl Call) as(p & Hp & Room & Ceiling & -> & Mem & _) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Round:n<=count*32<=n+31) by(unfold count;lia).
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x) in * end.
assert(Bu:has_word u(strlit "buf")hp) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
assert(Ku:has_word u(strlit "count")(n2w count)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt(heap_next hp(n2w(count*32)))) as Limit.
destruct(pack_tail_frame u last hp n count ret (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Bu Nu Ku ltac:(lia) ltac:(lia) ltac:(lia) Tail) as(R & W).
split;[exact R|];split;[exact Room|];split;[exact Ceiling|];intros a Sep;change(memory last a=memory s a);rewrite(W a Sep);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qz7c0.

Module Qz7c1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Import Qz7be Qz7bf Qz7c0.
Definition finish_layers:=Dec(strlit "d")One(loc "dn")extension_tail.
Definition fold_layers:=Dec(strlit "cur")One(loc "size")(Seq combine_layers finish_layers).
Lemma merkle_fold_frame {F}(s t:state 64 F) buf out size ret:code s=guest_table ->
has_word s(strlit "buf")buf ->has_word s(strlit "size")(n2w size) ->has_word s(strlit "out")out ->
1<=size<=2^58 ->w2n buf+size*32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(fold_layers,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz O Cap Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as(val & fin & Val & Both & ->).
change(FLOOKUP(locals s)(strlit "size")=Some val) in Val;unfold has_word in Sz;rewrite Sz in Val;injection Val as <-.
destruct(seq_return_after combine_layers _ _ _ _ (fun x z v X=>byte_flow_sound combine_layers eq_refl x z _ X) Both) as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Bb:has_word b(strlit "buf")buf) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(Ob:has_word b(strlit "out")out) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Cur:has_word b(strlit "cur")(n2w size)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(combine_layers_range b u buf size size C Bb Cur ltac:(lia) ltac:(lia) Fit Loop) as W.
destruct(returned_decl _ _ _ _ _ _ _ Finish) as(depth & z & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?x)=_=>set(e:=x) in * end.
assert(Be:has_word e(strlit "buf")buf) by(unfold e,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(framed_sound(strlit "buf")combine_layers eq_refl _ _ _ Loop Logic.I);exact Bb).
assert(Oe:has_word e(strlit "out")out) by(unfold e,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(framed_sound(strlit "out")combine_layers eq_refl _ _ _ Loop Logic.I);exact Ob).
pose proof(merkle_extension_tail e z buf out ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) Be Oe ltac:(lia) Room Tail) as Done.
intros a S D;change(memory z a=memory s a);exact(eq_trans(Done a ltac:(lia) D)(W a S)).
Qed.
Definition scaled_chunk (x:exp 64):=Panop Mul[x;panLang.Const(n2w 32)].
Lemma scaled_chunk_eval {F}(s:state 64 F) x n:eval s x=Some(ValWord(n2w n)) ->
eval s(scaled_chunk x)=Some(ValWord(n2w(n*32))).
Proof. intro X;cbn [scaled_chunk eval extra.OPT_MMAP];rewrite X;change(Some(ValWord((n2w n:word 64)*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition load_chunks:=discard "memcpy"[loc "buf";loc "p";scaled_chunk(loc "n")].
Definition zero_tail:=dynamic_clear(Op Add[loc "buf";scaled_chunk(loc "n")])(scaled_chunk(Op Sub[loc "size";loc "n"])).
Definition fill_then_fold:=Seq load_chunks(Seq zero_tail fold_layers).
Lemma filled_merkle_buffer {F}(s t:state 64 F) buf out n size ret:code s=guest_table ->
has_word s(strlit "buf")buf ->has_word s(strlit "size")(n2w size) ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "out")out ->1<=size<=2^58 ->n<=size ->w2n buf+size*32<dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(fill_then_fold,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz Nw O Cap Small Fit Room E;destruct(returning_sequence load_chunks _ _ _ _ eq_refl E) as(u & Copy & Rest).
destruct(returning_sequence zero_tail _ _ _ _ eq_refl Rest) as(z & Clear & Tail).
assert(Width:size*32+32<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia).
pose proof(Qz3fa.copy_call_range s u (loc "buf")(loc "p")(scaled_chunk(loc "n")) buf (n*32) C B (scaled_chunk_eval s (loc "n") n Nw) ltac:(lia) ltac:(lia) Copy) as W.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) as Cu.
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as(vs & pc & ls & sh & rv & mid & Args & L & Run & _ & Eq).
assert(Lu:locals u=locals s) by(rewrite Eq;reflexivity).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite Lu;exact B).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite Lu;exact Nw).
assert(Su:has_word u(strlit "size")(n2w size)) by(unfold has_word;rewrite Lu;exact Sz).
assert(A:eval u(Op Add[loc "buf";scaled_chunk(loc "n")])=Some(ValWord(buf+n2w(n*32))%w)).
{ change(eval u(indexed_address(strlit "buf")(strlit "n")32)=Some(ValWord(buf+n2w(n*32))%w));rewrite(indexed_eval u _ _ _ _ 32 Bu Nu);unfold indexed_word;rewrite word_mul_n2w;reflexivity. }
assert(Z:eval u(scaled_chunk(Op Sub[loc "size";loc "n"]))=Some(ValWord(n2w((size-n)*32)))).
{ apply scaled_chunk_eval;cbn [eval loc extra.OPT_MMAP];rewrite Su,Nu,n2w_sub by lia;reflexivity. }
assert(Off:w2n(buf+n2w(n*32))%w=w2n buf+n*32) by(apply frame_slot_offset;lia).
destruct(dynamic_clear_range u z _ _ (buf+n2w(n*32))%w ((size-n)*32) Cu A Z ltac:(lia) ltac:(rewrite Off;lia) Clear) as(Lz & _ & V).
assert(Bz:has_word z(strlit "buf")buf) by(unfold has_word;rewrite Lz,Lu;exact B).
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite Lz,Lu;exact O).
assert(SzZ:has_word z(strlit "size")(n2w size)) by(unfold has_word;rewrite Lz,Lu;exact Sz).
pose proof(merkle_fold_frame z t buf out size ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cu) Bz SzZ Oz Cap ltac:(lia) Room Tail) as Done.
intros a S D;rewrite(Done a S D),(V a) by(rewrite Off;lia);apply W;lia.
Qed.
End Qz7c1.

Module Qz7c2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Definition tree_power:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "d").
Definition tree_guard:=Cmp Lower tree_power(loc "n").
Definition tree_step:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition tree_loop:=While tree_guard tree_step.
Lemma tree_power_value {F}(s:state 64 F) i:has_word s(strlit "d")(n2w i) ->i<64 ->
eval s tree_power=Some(ValWord(n2w(2^i))).
Proof.
intros D Fit;cbn [tree_power loc eval];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w i:word 64)))=Some(ValWord(n2w(2^i)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?i)=false) by(apply N.leb_gt;exact Fit).
rewrite B,Bool.andb_false_r;unfold word_lsl;assert(S:(dimindex 64-1 <? i)=false) by(apply N.ltb_ge;change( i<=63);lia);rewrite S;change(Some(ValWord(n2w(1*2^i):word 64))=Some(ValWord(n2w(2^i))));rewrite N.mul_1_l;reflexivity.
Qed.
Lemma tree_guard_value {F}(s:state 64 F) n i:n<=2^58 ->i<=58 ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "d")(n2w i) ->
eval s tree_guard=Some(ValWord(if 2^i <? n then n2w 1 else n2w 0)).
Proof.
intros Bound I Nw D;cbn [tree_guard eval loc];rewrite(tree_power_value s i D ltac:(lia)),Nw.
cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w.
assert(P:2^i<=2^58) by(apply N.pow_le_mono_r;lia).
rewrite !N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in *;lia);reflexivity.
Qed.
Lemma tree_width_loop {F}(s t:state 64 F) n i:n<=2^58 ->i<=58 ->(i=0 \/ 2^(i-1)<n) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "d")(n2w i) ->evaluate(tree_loop,s)=(None,t) ->
exists d,has_word t(strlit "d")(n2w d) /\d<=58 /\n<=2^d /\(d=0 \/2^(d-1)<n).
Proof.
intros Bound;remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> I Min Nw D E;rewrite evaluate_eqn in E;cbn [tree_loop evaluate_body] in E;rewrite(tree_guard_value s n i Bound I Nw D) in E.
destruct(N.ltb_spec (2^i)n) as[Less|Done].
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;injection E as <-;exists i;auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E;destruct(clock s=?0) eqn:T;[discriminate E|apply N.eqb_neq in T];rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn tree_step) in E;cbn [tree_step evaluate_body] in E;rewrite(increment_eval (dec_clock s) _ _ (n2w 1) D),word_add_n2w in E.
destruct(is_valid_value _ _ _ _) in E;[|discriminate E].
change(evaluate(tree_loop,set_kvar Local(strlit "d")(ValWord(n2w(i+1)))(dec_clock s))=(None,t)) in E.
lazymatch type of E with evaluate(_,?x)=_=>set(u:=x) in * end.
apply(IH(clock u) ltac:(change(clock s-1<clock s);lia) u t (i+1) eq_refl);[destruct(N.eq_dec i 58);subst;lia|right;replace(i+1-1) with i by lia;exact Less| | |exact E].
- unfold u,has_word;cbn [set_kvar set_var set_locals set_clock dec_clock locals];rewrite FLOOKUP_UPDATE;exact Nw.
- unfold u,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem merkle_log_width {F}(s t:state 64 F) n ret:n<=2^58 ->has_word s(strlit "n")(n2w n) ->
evaluate(function_body guestFn_ceil_log2,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord(n2w d) /\d<=58 /\n<=2^d /\(d=0 \/2^(d-1)<n).
Proof.
intros Fit Nw E;destruct(returned_decl _ _ _ _ _ _ _ E) as(val & fin & [= <-] & Body & ->).
destruct(seq_return_after tree_loop _ _ _ _ (fun a b v X=>byte_flow_sound tree_loop eq_refl a b _ X) Body) as(u & Loop & R).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "d")(n2w 0)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(tree_width_loop b u n 0 Fit ltac:(lia) (or_introl eq_refl) Nb Db Loop) as(d & Du & Top & Size & Min).
rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;rewrite Du in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
exists d;auto.
Qed.
End Qz7c2.

Module Qz7c3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Import Qz7c1 Qz7c2 Qz7c0.
Definition width_power:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "dn").
Definition allocate_chunks:=DecCall(strlit "buf")One(strlit "alloc")[scaled_chunk(loc "size")]fill_then_fold.
Definition reserve_layers:=Dec(strlit "size")One width_power allocate_chunks.
Definition new_merkle_frame {F}(s t:state 64 F)(hp out:word 64):=forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Lemma reserve_merkle_frame {F}(s t:state 64 F) hp out n d ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->
w2n out+32<=dimword 64 ->evaluate(reserve_layers,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Size & Body & ->).
assert(Pow:eval s width_power=Some(ValWord(n2w(2^d)))).
{ cbn [width_power eval loc];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w d:word 64)))=Some(ValWord(n2w(2^d)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?d)=false) by(apply N.leb_gt;change(d<64);lia).
rewrite B,Bool.andb_false_r,WORD_MUL_LSL,word_mul_n2w,N.mul_1_r;reflexivity. }
rewrite Pow in Size;injection Size as <-;set(size:=2^d) in *.
assert(Cap:1<=size<=2^58) by(unfold size;split;[pose proof(N.pow_nonzero 2 d ltac:(discriminate));lia|apply N.pow_le_mono_r;lia]).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Sz:has_word b(strlit "size")(n2w size)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(scaled_chunk_eval b (loc "size")size Sz) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(C:code b=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w(size*32)) val C eq_refl Call) as(base & Ptr & Space & Limit & -> & Mem & _) end.
change(heap_ptr_at s base) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia).
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x) in * end.
assert(Bu:has_word u(strlit "buf")hp) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Su:has_word u(strlit "size")(n2w size)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ou:has_word u(strlit "out")out) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
pose proof(w2n_lt(heap_next hp(n2w(size*32)))) as Dim.
pose proof(filled_merkle_buffer u last hp out n size ret (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Bu Su Nu Ou Cap Nfit ltac:(lia) Room Tail) as Kept.
intros a P Q;change(memory last a=memory s a);rewrite(Kept a (or_introl P) Q);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qz7c3.

Module Qz7c4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Import Qz7c1 Qz7c2 Qz7c0.
Import Qz7c3.
Lemma returning_read_binding {F}(s t:state 64 F) k f args tail ret (post:panSem.v 64->Prop):
code s=guest_table ->arithmetic_reader 2 f=true ->
(forall vs pc ls sh result z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->post result) ->
evaluate(DecCall k One f args tail,s)=(Some(panSem.Return ret),t) ->
exists val (b fin:state 64 F),post val /\code b=guest_table /\locals b=locals s |+(k,val) /\
memory_globals b=memory_globals s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros C Read CallSpec E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & L & Call & Tail & ->).
rewrite C in L;pose proof(CallSpec vs pc ls sh val z Args L Call) as P.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 2 f Read vs pc ls sh L en z _ C Call) as Data end.
lazymatch type of Tail with evaluate(_,?b)=_=>exists val,b,fin end.
split;[exact P|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|];split;[reflexivity|];split;[exact Data|];split;[exact Tail|reflexivity].
Qed.
Definition merkle_n_guard:=Cmp Equal(loc "n")(panLang.Const(n2w 0)).
Definition copy_zero_hash:=discard "memcpy"[loc "out";Op Add[Var Global(strlit "zero_hashes");scaled_chunk(loc "target")];panLang.Const(n2w 32)].
Definition zero_root:=Seq copy_zero_hash(panLang.Return(panLang.Const(n2w 0))).
Definition mark_layers:=DecCall(strlit "mark")One(strlit "heap_mark")[]reserve_layers.
Definition choose_merkle:=Seq(If merkle_n_guard zero_root panLang.Skip) mark_layers.
Lemma chosen_merkle_frame {F}(s t:state 64 F) hp out n d ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->
w2n out+32<=dimword 64 ->evaluate(choose_merkle,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(return_path_split _ zero_root _ s t ret eq_refl E) as[Copy|Mark].
- destruct(returning_sequence copy_zero_hash _ _ _ _ eq_refl Copy) as(u & W & R).
rewrite(return_zero_state _ _ _ R);intros a _ Outside;refine(Qz3fa.copy_call_range s u (loc "out") _ (panLang.Const(n2w 32)) out 32 C O eq_refl ltac:(vm_compute;reflexivity) Room W a Outside).
- destruct(returning_read_binding s t (strlit "mark")(strlit "heap_mark")[] reserve_layers ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) Mark) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(reserve_merkle_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Nfit Top Room Tail) as W.
intros a Gap Outside;rewrite End,(W a Gap Outside),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End Qz7c4.

Module Qz7c5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Import Qz7c1 Qz7c2 Qz7c0.
Import Qz7c3.
Import Qz7c4.
Definition choose_capacity:=DecCall(strlit "target")One(strlit "max")[loc "dl";loc "dn"]choose_merkle.
Definition leaf_depth:=DecCall(strlit "dn")One(strlit "ceil_log2")[loc "n"]choose_capacity.
Definition count_depth n (v:panSem.v 64):=exists d,v=ValWord(n2w d) /\d<=58 /\n<=2^d.
Lemma depth_call {F}(s:state 64 F) n vs pc ls sh ret z:code s=guest_table ->
has_word s(strlit "n")(n2w n) ->n<=2^58 ->extra.OPT_MMAP(eval s)[loc "n"]=Some vs ->
lookup_code guest_table(strlit "ceil_log2")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->count_depth n ret.
Proof.
intros C Nw Cap Args L Run;cbn [extra.OPT_MMAP eval loc] in Args;rewrite Nw in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ceil_log2")=Some([(strlit "n",One)],(function_body guestFn_ceil_log2,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(merkle_log_width en z n ret Cap eq_refl Run) as(d & Val & Size & Low & _) end.
exists d;auto.
Qed.
Lemma merkle_capacity_frame {F}(s t:state 64 F) hp out n d ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->
n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(choose_capacity,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Low Top Room E.
destruct(returning_read_binding s t (strlit "target")(strlit "max")[loc "dl";loc "dn"] choose_merkle ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) E) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(chosen_merkle_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Lemma merkle_leaf_depth_frame {F}(s t:state 64 F) hp out n ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(leaf_depth,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(returning_read_binding s t (strlit "dn")(strlit "ceil_log2")[loc "n"] choose_capacity ret (count_depth n) C
ltac:(vm_compute;reflexivity) (fun vs pc ls sh v z=>depth_call s n vs pc ls sh v z C Nw Bound) E) as(v & b & fin & (d & -> & Top & Low) & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(merkle_capacity_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Theorem merkleize_output_frame {F}(s t:state 64 F) hp out n ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<=2^58 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_merkleize,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(returning_read_binding s t (strlit "dl")(strlit "ceil_log2")[loc "limit"] leaf_depth ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) E) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
pose proof(merkle_leaf_depth_frame b fin hp out n ret Cb Hb Fit Ob Nb Bound Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End Qz7c5.

Module Qz7c6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
End Qz7c6.

Module Qz7c7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b7 Qz7b6 Qz78f Qzb1 Qz7bc.
Import Qz7c5 Qz7c3 Qz43c Qz5da Qz4d1 Qz7c6.
Definition merkle_site:=invokes_name(strlit "merkleize").
Example merkle_outside_heap_writers:forallb(excluded_entry merkle_site Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma merkle_call_frame {F}(s t:state 64 F) data count limit dest hp out n:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->
eval s count=Some(ValWord(n2w n)) ->n<=2^58 ->w2n out+32<=dimword 64 ->
evaluate(discard "merkleize"[data;count;limit;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s limit);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(function_body guestFn_merkleize,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(merkleize_output_frame en z hp out n rv C H Fit _ _ Bound Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz7c7.

Module Qz7c8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call verify_call.
End Qz7c8.

Module Qz7c9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302.
Import Qz1b Qz1c Qz7bd Qz37f.
Definition progressive_position {F}(s:state 64 F) base n k x:=
fields s base(n2w k)(n2w(4^k)) /\has_word s off(n2w x) /\has_word s(strlit "n")(n2w n) /\
4^k=3*x+1 /\ k<=17 /\ x<=4*n+1.
Lemma progressive_active n k x:n<=2^32 ->4^k=3*x+1 ->x<n -> k<17.
Proof.
intros Cap Eq X;destruct(N.lt_ge_cases k 17) as[L|H];[exact L|].
assert(P:4^17<=4^k) by(apply N.pow_le_mono_r;lia).
change(4^17) with 17179869184 in P;change(2^32) with 4294967296 in Cap;lia.
Qed.
Lemma bump_position {F}(s t:state 64 F) base n k x:n<=2^32 ->x<n ->progressive_position s base n k x ->
evaluate(bump,s)=(None,t) ->progressive_position t base n (k+1)(x+4^k).
Proof.
intros Cap Inside (Fields & Off & Nw & Rel & Top & Bound) E;pose proof(bump_fields s t _ _ _ Fields E) as New.
assert(K:k<17) by(exact(progressive_active n k x Cap Rel Inside)).
destruct Fields as(B & Key & Size).
assert(Sh:word_lsl(n2w(4^k):word 64)2=n2w(4^(k+1))).
{ rewrite WORD_MUL_LSL,word_mul_n2w,N.pow_add_r;change(2^2) with 4;change(4^1) with 4;rewrite N.mul_comm;reflexivity. }
rewrite word_add_n2w,Sh in New.
change(evaluate(Seq(Assign Local off (Op Add[Var Local off;Var Local szname]))(Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname)(panLang.Const(n2w 2))))(Assign Local kname(increment kname(n2w 1)))),s)=(None,t)) in E.
destruct(seq_done _ _ _ _ E) as(a & First & Tail);destruct(local_assignment _ _ _ _ First) as(val & V & L).
change(eval s(add_locals "off" "size")=Some val) in V;rewrite(add_locals_eval s "off" "size" (n2w x)(n2w(4^k)) Off Size),word_add_n2w in V;injection V as <-.
split;[exact New|];split.
- unfold has_word;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(framed_sound off p eq_refl _ _ _ Tail Logic.I) end;rewrite L,FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "n") p eq_refl _ _ _ Tail Logic.I) end;rewrite L,FLOOKUP_UPDATE;exact Nw|].
rewrite N.pow_add_r;change(4^1) with 4;repeat split;lia.
Qed.
Lemma progressive_position_locals {F}(s t:state 64 F) base n k x:
(forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
progressive_position s base n k x ->progressive_position t base n k x.
Proof.
intros L(Fs & X & Nw & Rest);split;[exact(fields_at_lookup _ _ _ _ _ L Fs)|];unfold has_word;rewrite !L by discriminate;auto.
Qed.
Lemma count_within_remaining {F}(s t:state 64 F) width rem:
has_word s szname(n2w width) ->has_word s cnt(n2w rem) ->width<dimword 64 ->rem<dimword 64 ->
evaluate(count_guard,s)=(None,t) ->exists take,has_word t cnt(n2w take) /\take<=rem.
Proof.
intros S C Fit Small E;change(evaluate(If(Cmp Lower (Var Local szname)(Var Local cnt))(Assign Local cnt(Var Local szname))panLang.Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite S,C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec width rem) as[L|H].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct(local_assignment _ _ _ _ E) as(v & V & Bind);change(has_word s szname(n2w width)) in S.
change(FLOOKUP(locals s)szname=Some v) in V;unfold has_word in S;rewrite S in V;injection V as <-.
exists width;split;[unfold has_word;rewrite Bind,FLOOKUP_UPDATE;reflexivity|lia].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;rewrite evaluate_eqn in E;injection E as <-;exists rem;split;[exact C|lia].
Qed.
End Qz7c9.

Module Qz7ca.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b7 Qz7b6 Qz78f Qzb1 Qz7bc.
Import Qz7c5 Qz7c3 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Lemma build_loop_merkle_floor {F}(s u:state 64 F) low:
code s=guest_table ->allocated_through low(globals s) ->reached build_loop s subtree u ->allocated_through low(globals u).
Proof.
intros C Floor Path;refine(runtime_heap_floor build_loop s low C _ merkle_site merkle_outside_heap_writers eq_refl eq_refl Floor subtree u Path eq_refl).
intros q z args Site Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) build_loop s q z C eq_refl Site) as No.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate No.
Qed.
Lemma subtree_build_frame {F}(origin s t:state 64 F) rootsbuf n k x a:
mapped origin ->allocated_through(w2n a+8)(globals origin) ->reached build_loop origin build_body s ->
n<=2^32 ->x<n ->progressive_position s rootsbuf n k x ->
w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->
evaluate(build_body,s)=(None,t) ->
progressive_position t rootsbuf n (k+1)(x+4^k) /\memory t a=memory s a.
Proof.
intros M Floor Site Cap Inside Pos Old Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct Pos as(Fs & X & Nw & Rel & Top & Bound);pose proof(progressive_active n k x Cap Rel Inside) as Active.
assert(NatFit:n<dimword 64 /\x<dimword 64 /\4^k<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
rewrite build_shape in E,Site;destruct(normal_decl _ _ _ _ _ _ E) as(count & fin & Val & Run & ->).
assert(cntval:count=ValWord(n2w(n-x))).
{ change(eval s(Op Sub[loc "n";loc "off"])=Some count) in Val;cbn [eval loc extra.OPT_MMAP] in Val;unfold off in X;rewrite Nw,X in Val.
change(Some(ValWord((n2w n:word 64)-n2w x)%w)=Some count) in Val;rewrite <-n2w_sub in Val by lia;congruence. }
subst count;set(b:=set_var cnt(ValWord(n2w(n-x)))s) in *.
assert(At:reached build_loop origin (Seq count_guard(Seq subtree bump)) b) by(eapply reached_child;[exact Site|apply dec_run;[exact Val|reflexivity]]).
destruct(seq_done _ _ _ _ Run) as(u & Guard & Pair);destruct(seq_done _ _ _ _ Pair) as(v & Merkle & Bump).
assert(Bpos:progressive_position b rootsbuf n k x).
{ apply(progressive_position_locals s);[intros key Ne;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Fs(conj X(conj Nw(conj Rel(conj Top Bound)))))]. }
assert(Kc:has_word b cnt(n2w(n-x))) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clamp_count b u Guard) as(sz & _ & Keep & _);pose proof(progressive_position_locals b u _ _ _ _ Keep Bpos) as Upos.
destruct(count_within_remaining b u (4^k)(n-x) (proj2(proj2(proj1 Bpos))) Kc ltac:(lia) ltac:(lia) Guard) as(take & Take & Fits).
assert(Here:reached build_loop origin subtree u) by(eapply reached_child;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Guard)]|apply seq_left_run]).
destruct(build_loop_merkle_floor origin u _ (proj1 M) Floor Here) as(hp & Heap & Low & High).
assert(Addr:eval u slot_expr=Some(ValWord(rootsbuf+n2w(k*32))%w)).
{ change(eval u(indexed_address roots kname 32)=Some(ValWord(rootsbuf+n2w(k*32))%w));rewrite(indexed_eval u _ _ _ _ 32 (proj1(proj1 Upos))(proj1(proj2(proj1 Upos))));unfold indexed_word;rewrite word_mul_n2w;reflexivity. }
assert(Slot:w2n(rootsbuf+n2w(k*32))%w=w2n rootsbuf+k*32) by(apply frame_slot_offset;lia).
pose proof(merkle_call_frame u v build_ptr (Var Local cnt)(Var Local szname)slot_expr hp (rootsbuf+n2w(k*32))%w take (path_code _ _ (proj1 M) _ _ Here)
Heap High Addr Take ltac:(change(2^58) with 288230376151711744;change(2^32) with 4294967296 in Cap;lia) ltac:(rewrite Slot;lia) Merkle) as MerkleFrame.
pose proof(proj1(discard_done _ _ _ _ Merkle)) as Lu.
assert(Vpos:progressive_position v rootsbuf n k x) by(apply(progressive_position_locals u);[intros;rewrite Lu;reflexivity|exact Upos]).
pose proof(bump_position v fin rootsbuf n k x Cap Inside Vpos Bump) as Final.
split.
- eapply(progressive_position_locals fin);[intros key Ne;apply leave_other_local;congruence|exact Final].
- change(memory fin a=memory s a).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) bump eq_refl v fin _ (eq_trans(evaluate_code_invariant _ _ _ _ Merkle)(path_code _ _ (proj1 M) _ _ Here)) Bump) as Db.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) count_guard eq_refl b u _ (proj1 Ms) Guard) as Dg.
assert(Below:w2n a+8<=w2n(rootsbuf+n2w(k*32))%w) by(rewrite Slot;lia).
rewrite(f_equal fst Db:memory fin=memory v),(MerkleFrame a Low (or_introl Below)),(f_equal fst Dg:memory u=memory b);reflexivity.
Qed.
End Qz7ca.

Module Qz7cb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b7 Qz7b6 Qz78f Qzb1 Qz7bc.
Import Qz7c5 Qz7c3 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7ca.
Theorem progressive_build_frame {F}(s t:state 64 F) rootsbuf n a:
mapped s ->allocated_through(w2n a+8)(globals s) ->n<=2^32 ->progressive_position s rootsbuf n 0 0 ->
w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(build_loop,s)=(None,t) ->
memory t a=memory s a /\exists k x,progressive_position t rootsbuf n k x.
Proof.
intros M Floor Bound Init Old Room Run.
assert(A:forall fuel st k x,clock st=fuel ->reached build_loop s build_loop st ->progressive_position st rootsbuf n k x ->
evaluate(build_loop,st)=(None,t) ->memory t a=memory st a /\exists k2 x2,progressive_position t rootsbuf n k2 x2).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st k x <- Site Inv E.
change(evaluate(While outer_guard build_body,st)=(None,t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st outer_guard) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On.
2:{ injection E as <-;split;[reflexivity|exists k,x;exact Inv]. }
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(build_body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound build_body eq_refl _ _ _ Step) as Dec;destruct r;try discriminate;contradiction.
- destruct(lower_true st off (loc "n") w G Nz) as(i & hi & X & Nw & Less).
destruct Inv as(Fs & Ix & Nn & Equation & K & B).
unfold has_word in X,Ix;rewrite Ix in X;injection X as <-.
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord hi)) in Nw;unfold has_word in Nn;rewrite Nn in Nw;injection Nw as <-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Bound;lia).
assert(BodyAt:reached build_loop s build_body(dec_clock st)) by(eapply reached_child;[exact Site|apply(while_body_run outer_guard build_body st w G Nz Time)]).
assert(Pos:progressive_position (dec_clock st) rootsbuf n k x) by(exact(conj Fs(conj Ix(conj Nn(conj Equation(conj K B)))))).
destruct(subtree_build_frame s (dec_clock st) z rootsbuf n k x a M Floor BodyAt Bound Less Pos Old Room Step) as(Next & Cell).
assert(Back:reached build_loop s build_loop z) by(eapply reached_child;[exact Site|apply(while_next_run outer_guard build_body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
destruct(IH(clock z) ltac:(lia) z (k+1)(x+4^k) eq_refl Back Next E) as(End & Final);split;[exact(eq_trans End Cell)|exact Final]. }
exact(A (clock s) s 0 0 eq_refl (reached_root _ _) Init Run).
Qed.
End Qz7cb.

Module Qz7cc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b7 Qz7b6 Qz78f Qzb1 Qz7bc.
Import Qz7c5 Qz7c3 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Definition payload_root_merge:=discard "merkleize"[loc "ch";panLang.Const(n2w 4);panLang.Const(n2w 4);loc "out"].
Definition release_payload_mark:=discard "heap_release"[loc "mark"].
Definition finish_payload_root:=Seq payload_root_merge(Seq release_payload_mark(panLang.Return(panLang.Const(n2w 0)))).


Lemma release_mark_memory {F}(s t:state 64 F):code s=guest_table ->
evaluate(release_payload_mark,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
rewrite C in L;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn L) as ->.
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(u & Store & Ret).
rewrite(return_zero_state _ _ _ Ret);rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;destruct(eval _ _) in Store;[destruct(is_valid_value _ _ _ _) in Store|];try discriminate Store;injection Store as <-;reflexivity.
Qed.
End Qz7cc.

Module Qz7cd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz6f2 Qz302 Qz37f.

Import Qz7c1 Qz7c2 Qz7c0.
Import Qz7c3.
Import Qz13 Qz1c Qz7ba Qz7bd Qz7cc.
Definition accumulator_fold:=discard "sha256_pair"[slot_expr;loc "acc";loc "acc"].
Definition accumulator_clear:=dynamic_clear(loc "acc")(panLang.Const(n2w 32)).
Definition accumulator_copy:=discard "memcpy"[loc "out";loc "acc";panLang.Const(n2w 32)].
Lemma accumulator_fold_range {F}(s t:state 64 F) acc:code s=guest_table ->has_word s(strlit "acc")acc ->
w2n acc+32<=dimword 64 ->evaluate(fold_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n acc)32.
Proof.
intros Code Ac Room E a Sep;set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "acc")acc /\memory x a=memory s a).
assert(R:P t).
{ refine(normal_guarded_while P fold_guard (Seq(subtract_one kname) accumulator_fold) eq_refl _ s t (conj Code(conj Ac eq_refl)) E).
intros x u w (C & A & M) _ _ Run;destruct(seq_done _ _ _ _ Run) as(z & Dec & Hash).
assert(Az:has_word z(strlit "acc")acc) by(unfold has_word;rewrite(framed_sound(strlit "acc")(subtract_one kname)eq_refl _ _ _ Dec Logic.I);exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Dec)C) as Cz.
pose proof(sha_pair_call_frame z u slot_expr (loc "acc")(loc "acc") acc Cz Az Room Hash) as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)|].
split;[unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Az|].
rewrite(W a Sep);pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(subtract_one kname)eq_refl (dec_clock x) z None C Dec) as Data;
exact(eq_trans(f_equal(fun m=>m a)(f_equal fst Data))M). }
exact(proj2(proj2 R)).
Qed.
Theorem progressive_finish_frame {F}(s t:state 64 F) acc out ret:code s=guest_table ->
has_word s(strlit "acc")acc ->has_word s(strlit "out")out ->w2n acc+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(finish_tree,s)=(Some(panSem.Return ret),t) ->forall a,
(w2n a+8<=w2n acc \/w2n acc+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C A O Fit Room E.
destruct(returning_sequence accumulator_clear _ _ _ _ eq_refl E) as(u & Clear & R1).
destruct(seq_return_after fold_loop _ _ _ _ (fun x z v X=>byte_flow_sound fold_loop eq_refl x z _ X) R1) as(v & Fold & R2).
destruct(returning_sequence accumulator_copy _ _ _ _ eq_refl R2) as(z & Copy & R3).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl R3) as(end_ & Rel & R).
destruct(dynamic_clear_range s u (loc "acc")(panLang.Const(n2w 32)) acc 32 C A eq_refl ltac:(vm_compute;reflexivity) Fit Clear) as(L & _ & W1).
assert(Au:has_word u(strlit "acc")acc) by(unfold has_word;rewrite L;exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Fold)Cu) as Cv.
pose proof(accumulator_fold_range u v acc Cu Au Fit Fold) as W2.
assert(Ov:has_word v(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out") fold_loop eq_refl _ _ _ Fold Logic.I),L;exact O).
pose proof(Qz3fa.copy_call_range v z (loc "out")(loc "acc")(panLang.Const(n2w 32))out 32 Cv Ov eq_refl ltac:(vm_compute;reflexivity) Room Copy) as W3.
intros a S D;rewrite(return_zero_state _ _ _ R);change(memory end_ a=memory s a);rewrite(release_mark_memory z end_ (eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cv) Rel),(W3 a D),(W2 a S);exact(W1 a S).
Qed.
End Qz7cd.

Module Qz7ce.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Import Qz7c1 Qz7c2 Qz7c0.
Import Qz7c3.
Lemma hash_allocate_binding {F}(s t:state 64 F) key e tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp(n2w n)) /\w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma hash_mark_binding {F}(s t:state 64 F) tail hp ret:
mapped s ->heap_ptr_at s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(strlit "mark",ValWord hp) /\memory_globals b=memory_globals s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(mapped_preserved _ _ _ _ Call M) as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z)) in Call.
rewrite evaluate_eqn in Call;cbn [evaluate_body eval set_locals dec_clock set_clock globals] in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_) in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End Qz7ce.

Module Qz7cf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b7 Qz7b6 Qz78f Qzb1 Qz7bc.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cb Qz7cd Qz7ce Qz7c3.
Definition start_progressive:=Dec kname One(panLang.Const(n2w 0))(Dec off One(panLang.Const(n2w 0))
(Dec szname One(panLang.Const(n2w 1))(Seq build_loop finish_tree))).
Lemma progressive_initialized_frame {F}(s t:state 64 F) rootsbuf acc out hp n ret:
mapped s ->has_word s roots rootsbuf ->has_word s(strlit "acc")acc ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<=2^32 ->
w2n rootsbuf+768<=w2n acc ->w2n acc+32<=w2n hp ->w2n out+32<=dimword 64 ->
evaluate(start_progressive,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t rootsbuf out.
Proof.
intros M B A O Nw Heap Limit Cap Roots Acc Room E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v1 & f1 & [= <-] & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(v2 & f2 & [= <-] & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as(v3 & f3 & [= <-] & R3 & ->).
destruct(seq_return_after build_loop _ _ _ _ (fun x z v X=>byte_flow_sound build_loop eq_refl x z _ X) R3) as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Init:progressive_position b rootsbuf n 0 0).
{ unfold progressive_position,fields;repeat split;try lia;unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact B ||exact Nw ||reflexivity. }
assert(Au:has_word u(strlit "acc")acc) by(unfold has_word;rewrite(framed_sound(strlit "acc")build_loop eq_refl _ _ _ Loop Logic.I);unfold b;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A).
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out")build_loop eq_refl _ _ _ Loop Logic.I);unfold b;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
pose proof(w2n_lt hp) as Dim.
pose proof(progressive_finish_frame u f3 acc out ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M)) Au Ou ltac:(lia) Room Finish) as Done.
intros a Old Outside.
assert(Floor:allocated_through(w2n a+8)(globals b)) by(exists hp;split;[exact Heap|lia]).
destruct(progressive_build_frame b u rootsbuf n a M Floor Cap Init Old ltac:(lia) Loop) as(Keep & _).
assert(Below:w2n a+8<=w2n acc) by lia;change(memory f3 a=memory s a);rewrite(Done a (or_introl Below) Outside);exact Keep.
Qed.
Definition allocate_acc:=DecCall(strlit "acc") One(strlit "alloc")[panLang.Const(n2w 32)]start_progressive.
Definition roots_bytes:exp 64:=Panop Mul[panLang.Const(n2w 24);panLang.Const(n2w 32)].
Definition allocate_roots:=DecCall roots One(strlit "alloc")[roots_bytes]allocate_acc.
Theorem progressive_output_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_merkleize_progressive,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(hash_mark_binding s t allocate_roots hp ret M H E) as(b & fin & Mb & Lb & Db & B & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(hash_allocate_binding b fin roots roots_bytes allocate_acc 768 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl B)
as(c & f & Mc & Lc & MemC & Hc & Size & Lim & Body & EndC).
set(acc:=heap_next hp(n2w 768)) in *.
destruct(hash_allocate_binding c f (strlit "acc")(panLang.Const(n2w 32))start_progressive 32 acc ret Mc Hc Lim ltac:(vm_compute;reflexivity) eq_refl Body)
as(d & last & Md & Ld & MemD & Hd & AcRoom & Hi & Tail & EndD).
assert(Rd:has_word d roots hp) by(unfold has_word;rewrite Ld,Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Ad:has_word d(strlit "acc")acc) by(unfold has_word;rewrite Ld,FLOOKUP_UPDATE;reflexivity).
assert(Od:has_word d(strlit "out")out) by(unfold has_word;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Nd:has_word d(strlit "n")(n2w n)) by(unfold has_word;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
pose proof(progressive_initialized_frame d last hp acc out (heap_next acc(n2w 32)) n ret Md Rd Ad Od Nd Hd Hi Cap Size AcRoom Room Tail) as W.
intros a Old Outside;rewrite End,EndC,EndD,(W a Old Outside),MemD,MemC,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End Qz7cf.

Module Qz7d0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qzb1 Qz7bc.
Import Qz7c5 Qz7c3 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7c0 Qz774 Qz7b6 Qz7b7 Qz78f.
Definition bind_packed tail:=DecCall(strlit "pk")(Comb[One;One])(strlit "pack_bytes")[loc "p";loc "n"]tail.
Lemma returned_packed_chunks {F}(s t:state 64 F) tail hp n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")(n2w n) ->n<=2^32 ->evaluate(bind_packed tail,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in exists (b fin:state 64 F),mapped b /\
locals b=locals s |+(strlit "pk",panSem.RStruct[ValWord hp;ValWord(n2w count)]) /\
allocated_through(w2n hp)(globals b) /\FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
unchanged_around_bytes s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw Cap E;cbv zeta;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & L & Run & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "n")=Some(ValWord(n2w n))) in Nw;rewrite Nw in Args;destruct(eval s(loc "p"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_pack_bytes,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ne:has_word en(strlit "n")(n2w n)) by(unfold en,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(pack_bytes_output en z hp n val (proj1 M) H Fit Ne ltac:(change(2^32) with 4294967296 in Cap;change(dimword 64) with 18446744073709551616;lia) Run) as(-> & _ & _ & W).
lazymatch type of Tail with evaluate(_,?x)=_=>exists x,fin end;split;[exact(mapped_preserved _ _ _ _ Run M)|];split;[reflexivity|];split.
- refine(credit_check_sound _ (unrelated_heap_floor _) decoder_heap_leaf (decoder_heap_leaf_sound _) (function_body guestFn_pack_bytes) ltac:(vm_compute;reflexivity) en z _ M _ Run Logic.I).
exists hp;split;[exact H|lia].
- split;[|exact(conj W(conj Tail eq_refl))].
destruct length_path_checks as(_ & Entries & _);exact(run_keeps_key _ _ Entries (function_body guestFn_pack_bytes,en)(proj1 M) eq_refl _ _ Run).
Qed.
End Qz7d0.

Module Qz7d1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qzb1 Qz7bc.
Import Qz7c5 Qz7c3 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7c0 Qz774 Qz7b6 Qz7b7 Qz78f.
Import Qz7d0 Qz7ce.
Definition marked_pack tail:=DecCall(strlit "mark")One(strlit "heap_mark")[](bind_packed tail).
Definition packed_part i:exp 64:=RField i(loc "pk").
Lemma marked_pack_prefix {F}(s t:state 64 F) tail hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "out")out ->n<=2^32 ->
evaluate(marked_pack tail,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in exists (b fin:state 64 F) next,mapped b /\w2n hp<=w2n next<=w2n heap_limit /\heap_ptr_at b next /\
eval b(packed_part 1)=Some(ValWord(n2w count)) /\has_word b(strlit "out")out /\has_word b(strlit "n")(n2w n) /\
FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
unchanged_around_bytes s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw O Cap E;cbv zeta.
destruct(hash_mark_binding s t (bind_packed tail) hp ret M H E) as(c & last & Mc & L & Data & Pack & End).
assert(Hc:heap_ptr_at c hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals c=globals s);exact H).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
destruct(returned_packed_chunks c last tail hp n ret Mc Hc Fit Nc Cap Pack) as(b & fin & Mb & Lb & (next & Hn & Size) & Sc & W & Body & End2).
exists b,fin,next;split;[exact Mb|];split;[exact Size|];split;[exact Hn|];split.
- cbn [packed_part eval loc];rewrite Lb,FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;rewrite Lb,L,!FLOOKUP_UPDATE;exact O|];split;[unfold has_word;rewrite Lb,FLOOKUP_UPDATE;exact Nc|].
split;[rewrite Sc,(f_equal snd Data:globals c=globals s);reflexivity|];split;[intros a Sep;rewrite(W a Sep),(f_equal fst Data:memory c=memory s);reflexivity|].
exact(conj Body(eq_trans End End2)).
Qed.
End Qz7d1.

Module Qz7d2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7c3 Qz7bc Qz7b7.
Import Qz7b8 Qz7d1 Qz7d0 Qz7ba Qz7cc.
Definition packed_merge limit:=discard "merkleize"[packed_part 0;packed_part 1;limit;loc "out"].
Definition release_return:=Seq release_payload_mark(panLang.Return(panLang.Const(n2w 0))).
Lemma packed_merge_frame {F}(s t:state 64 F) limit tail hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(marked_pack(Seq(packed_merge limit)tail),s)=(Some(panSem.Return ret),t) ->
exists (u fin:state 64 F),mapped u /\has_word u(strlit "out")out /\has_word u(strlit "n")(n2w n) /\
FLOOKUP(globals u)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
new_merkle_frame s u hp out /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap Room E;destruct(marked_pack_prefix s t _ hp out n ret M H Fit Nw O Cap E)
as(b & fin & next & Mb & Range & Hn & Count & Ob & Nb & Sc & Tmp & Body & End).
destruct(returning_sequence (packed_merge limit) _ _ _ _ eq_refl Body) as(u & Merge & Tail).
pose proof(merkle_call_frame b u (packed_part 0)(packed_part 1)limit(loc "out") next out ((n+31)/32)
(proj1 Mb) Hn (proj2 Range) Ob Count ltac:(change(2^32) with 4294967296 in Cap;change(2^58) with 288230376151711744;lia) Room Merge) as W.
pose proof(proj1(discard_done _ _ _ _ Merge)) as L.
exists u,fin;split;[exact(mapped_preserved _ _ _ _ Merge Mb)|];split;[unfold has_word;rewrite L;exact Ob|];split;[unfold has_word;rewrite L;exact Nb|].
split;[destruct length_path_checks as(_ & Entries & _);rewrite(run_keeps_key _ _ Entries (packed_merge limit,b)(proj1 Mb) eq_refl _ _ Merge);exact Sc|].
split;[intros a Old Outside;rewrite(W a ltac:(lia) Outside);apply Tmp;left;exact Old|exact(conj Tail End)].
Qed.
Theorem byte_vector_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(N.le_gt_cases n 32) as[Small|Large].
- intros a _ Outside;exact(short_vector_output s t n out ret (proj1 M) O Nw Small Room E a Outside).
- change(evaluate(Seq(If chunk_guard(padded_chunk(loc "n"))panLang.Skip)long_vector,s)=(Some(panSem.Return ret),t)) in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 0))).
{ cbn [chunk_guard eval loc];rewrite Nw;cbn [ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 32:word 64)) with 32.
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
assert(B:(32 <? n)=true) by(apply N.ltb_lt;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
rewrite Test in E;change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
destruct(packed_merge_frame s t (packed_part 1) release_return hp out n ret M H Fit O Nw Cap Room E) as(u & fin & Mu & _ & _ & _ & W & Tail & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail) as(z & Rel & R).
intros a Old Outside;rewrite End,(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (proj1 Mu) Rel);exact(W a Old Outside).
Qed.
End Qz7d2.

Module Qz7d3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7d2 Qz7ba Qz7c3.
Lemma hash_u64_call {F}(s t:state 64 F) src dest out:code s=guest_table ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "htr_u64_at"[src;dest],s)=(None,t) ->unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_u64_at")=Some([(strlit "p",One);(strlit "out",One)],(function_body guestFn_htr_u64_at,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(htr_u64_output en z out rv C _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma hash_vector_call {F}(s t:state 64 F) src byte_count dest hp out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s byte_count=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_bytes_vector"[src;byte_count;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_bytes_vector")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_bytes_vector,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(byte_vector_frame en z hp out n rv M H Fit _ _ Cap Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition chunk_offset (width:N)(dst:exp 64):=match fixed_offset(strlit "ch")dst with Some off=>off+32<=?width |None=>false end.
Lemma chunk_address {F}(s:state 64 F) (ptr a:word 64) width e:has_word s(strlit "ch")ptr ->w2n ptr+width<=dimword 64 ->
w2n a+8<=w2n ptr ->chunk_offset width e=true ->exists dst,eval s e=Some(ValWord dst) /\w2n a+8<=w2n dst /\w2n dst+32<=dimword 64.
Proof.
intros Ch Room Old;unfold chunk_offset;destruct(fixed_offset _ _) as[k|] eqn:K;[|discriminate];intro Test;apply N.leb_le in Test.
exists(ptr+n2w k)%w;split;[exact(fixed_address _ _ _ _ _ K Ch)|rewrite frame_slot_offset by lia;lia].
Qed.
End Qz7d3.

Module Qz7d4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Inductive hash_field:=WordField (src dst:exp 64)|VectorField(src:exp 64)(len:word 64)(dst:exp 64)|CopyField(src dst:exp 64).
Definition emit_field op:=match op with
|WordField src dst=>discard "htr_u64_at"[src;dst]
|VectorField src len dst=>discard "htr_bytes_vector"[src;panLang.Const len;dst]
|CopyField src dst=>discard "memcpy"[dst;src;panLang.Const(n2w 32)] end.
Definition field_fits width op:=match op with
|WordField _ dst|CopyField _ dst=>chunk_offset width dst
|VectorField _ len dst=>(w2n len<=?2^32) &&chunk_offset width dst end.
Definition fixed_field_mark p:=invokes_name(strlit "htr_u64_at")p || invokes_name(strlit "htr_bytes_vector")p ||
invokes_name(strlit "memcpy")p || merkle_site p.
Example field_writers_excluded:forallb(excluded_entry fixed_field_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example field_observed op:fixed_field_mark(emit_field op)=true.
Proof. destruct op;reflexivity. Qed.
Lemma field_frame {F}(s t:state 64 F) hp ch a width op:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
has_word s(strlit "ch")ch ->w2n ch+width<=dimword 64 ->w2n a+8<=w2n ch ->
field_fits width op=true ->evaluate(emit_field op,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M H Limit Heap Ch Room Old;destruct op as[src dst|src len dst|src dst];cbn [field_fits];intros Good E.
- destruct(chunk_address s ch a width dst Ch Room Old Good) as(p & D & Below & Fit);exact(hash_u64_call s t src dst p (proj1 M) D Fit E a (or_introl Below)).
- apply andb_true_iff in Good as(Cap & Offset);apply N.leb_le in Cap;destruct(chunk_address s ch a width dst Ch Room Old Offset) as(p & D & Below & Fit).
exact(hash_vector_call s t src (panLang.Const len) dst hp p (w2n len) M H Limit D ltac:(rewrite n2w_w2n;reflexivity) Cap Fit E a Heap (or_introl Below)).
- destruct(chunk_address s ch a width dst Ch Room Old Good) as(p & D & Below & Fit).
exact(Qz3fa.copy_call_range s t dst src (panLang.Const(n2w 32)) p 32 (proj1 M) D eq_refl ltac:(vm_compute;reflexivity) Fit E a (or_introl Below)).
Qed.
Definition fixed_record_merge slots:=discard "merkleize"[loc "ch";panLang.Const(n2w slots);panLang.Const(n2w slots);loc "out"].
Fixpoint emit_fields slots (ops:list hash_field):prog 64:=match ops with
|[]=>Seq(fixed_record_merge slots)release_return|op::xs=>Seq(emit_field op)(emit_fields slots xs) end.
Fixpoint quote_fields(p:prog 64):list hash_field:=match p with
|Seq(panLang.Call _ f args)q=>
if bool_decide(f=strlit "htr_u64_at") then match args with [src;dst]=>WordField src dst::quote_fields q|_=>[] end else
if bool_decide(f=strlit "htr_bytes_vector") then match args with [src;panLang.Const len;dst]=>VectorField src len dst::quote_fields q|_=>[] end else
if bool_decide(f=strlit "memcpy") then match args with [dst;src;_]=>CopyField src dst::quote_fields q|_=>[] end else []
|_=>[] end.
Definition fixed_record_program slots ops:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)]](emit_fields slots ops)).
Definition installed_fields(p:prog 64):=match p with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>quote_fields q|_=>[] end.
Definition fixed_record_checked slots p:=let ops:=installed_fields p in
p=fixed_record_program slots ops /\forallb(field_fits(slots*32))ops=true /\
check_marks [] p=true /\writes_other_heap p=true /\excludes_site mem_init_mark after_memory_init p=true.
End Qz7d4.

Module Qz7d5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Import Qz7c1 Qz7c2 Qz7c0.
Import Qz7c3.
Definition reserve_hash_record key (size:exp 64)(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[size]tail).
Lemma reached_hash_buffer {F}(s t:state 64 F) key size tail hp out bytes ret:key<>strlit "out" ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(reserve_hash_record key size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record key size tail)s tail b /\has_word b key hp /\has_word b(strlit "out")out /\
w2n hp+bytes<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros Ne M H Fit O Small Size E;set(p:=reserve_hash_record key size tail).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite(Size c) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w bytes) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w bytes))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence || exact O.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End Qz7d5.

Module Qz7d6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Lemma checked_fields_frame {F} root(start:state 64 F) a ch out slots:
mapped start ->slots<=2^58 ->w2n ch+slots*32<=dimword 64 ->w2n a+8<=w2n ch ->
w2n out+32<=dimword 64 ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall call s,reached root start call s ->fixed_field_mark call=true ->allocated_through(w2n a+8)(globals s)) ->
forall ops,forallb(field_fits(slots*32))ops=true ->forall s t ret,has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->
reached root start(emit_fields slots ops)s ->evaluate(emit_fields slots ops,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Cap Room Old Fit Outside Floors ops;induction ops as[|op ops IH];intros Good s t ret Ch O Site E.
- destruct(returning_sequence (fixed_record_merge slots) _ _ _ _ eq_refl E) as(u & Merge & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(z & Rel & R).
assert(Here:reached root start(fixed_record_merge slots)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ s Here eq_refl) as(hp & H & Low & Hi);pose proof(path_code _ _ (proj1 M) _ _ Here) as C.
pose proof(merkle_call_frame s u (loc "ch")(panLang.Const(n2w slots))(panLang.Const(n2w slots))(loc "out") hp out slots C H Hi O eq_refl Cap Fit Merge) as W.
rewrite(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ Merge)C) Rel);exact(W a Low Outside).
- apply Bool.andb_true_iff in Good as(Test & Next).
assert(Fall:Qz131.falls_through(emit_field op)=true) by(destruct op;reflexivity).
destruct(returning_sequence (emit_field op) _ _ _ _ Fall E) as(u & Field & Tail).
assert(Here:reached root start(emit_field op)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ _ Here (field_observed op)) as(hp & H & Low & Hi).
pose proof(field_frame s u hp ch a (slots*32) op (path_mapped _ _ _ _ M Here) H Hi Low Ch Room Old Test Field) as W.
assert(L:locals u=locals s) by(destruct op;exact(proj1(discard_done _ _ _ _ Field))).
assert(At:reached root start(emit_fields slots ops)u) by(eapply reached_child;[exact Site|apply seq_right_run;exact Field]).
rewrite(IH Next u t ret ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact O) At Tail);exact W.
Qed.
Definition record_hash_contract (p:prog 64):=forall F(s t:state 64 F) hp out ret,mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Theorem checked_record_sound slots p:slots<=2^58 ->fixed_record_checked slots p ->record_hash_contract p.
Proof.
intros Cap (Shape & Fields & Marks & Pure & NoInit) F s t hp out ret M H Fit O Room E;set(ops:=installed_fields p) in *.
assert(Size:forall b:state 64 F,eval b(Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)])=Some(ValWord(n2w(slots*32)))).
{ intro b;change(Some(ValWord((n2w slots:word 64)*n2w 32)%w)=Some(ValWord(n2w(slots*32))));rewrite word_mul_n2w;reflexivity. }
rewrite Shape in E;destruct(reached_hash_buffer s t (strlit "ch") _ (emit_fields slots ops) hp out (slots*32) ret ltac:(discriminate) M H Fit O
ltac:(change(2^58) with 288230376151711744 in Cap;change(dimword 64) with 18446744073709551616;lia) Size E) as(b & fin & Site & Ch & Ob & CellsFit & Mem & Tail & End).
change(reached(fixed_record_program slots ops)s(emit_fields slots ops)b) in Site;rewrite <-Shape in Site.
intros a Old Outside;assert(Floor:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact H|lia]).
assert(All:forall call st,reached p s call st ->fixed_field_mark call=true ->allocated_through(w2n a+8)(globals st)).
{ intros call st Path Mark;refine(runtime_heap_floor p s _ (proj1 M) _ fixed_field_mark field_writers_excluded Marks Pure Floor call st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) p s q y (proj1 M) NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
rewrite End,(checked_fields_frame p s a hp out slots M Cap CellsFit Old Room Outside All ops Fields b fin ret Ch Ob Site Tail),Mem;reflexivity.
Qed.
End Qz7d6.

Module Qz7d7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Theorem withdrawal_hash_frame:record_hash_contract(function_body guestFn_htr_withdrawal).
Proof. apply(checked_record_sound 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem deposit_hash_frame:record_hash_contract(function_body guestFn_htr_deposit).
Proof. apply(checked_record_sound 5);[change(5<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem wdreq_hash_frame:record_hash_contract(function_body guestFn_htr_wdreq).
Proof. apply(checked_record_sound 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem cons_hash_frame:record_hash_contract(function_body guestFn_htr_cons).
Proof. apply(checked_record_sound 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem bdep_hash_frame:record_hash_contract(function_body guestFn_htr_bdep).
Proof. apply(checked_record_sound 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem bexit_hash_frame:record_hash_contract(function_body guestFn_htr_bexit).
Proof. apply(checked_record_sound 2);[change(2<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
End Qz7d7.

Module Qz7d8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Lemma checked_record_call {F}(s t:state 64 F) f key body src dst hp out:
FLOOKUP guest_table(strlit f)=Some([(key,One);(strlit "out",One)],(body,One)) ->
record_hash_contract body ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros Fn Frame M H Fit D Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Frame F en z hp out rv M H Fit _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma installed_record_call {F}(s t:state 64 F) f src dst hp out:
List.In f ["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"] ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- apply(checked_record_call s t _ (strlit "w") (function_body guestFn_htr_withdrawal) src dst hp out);[vm_compute;reflexivity|exact withdrawal_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_deposit) src dst hp out);[vm_compute;reflexivity|exact deposit_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_wdreq) src dst hp out);[vm_compute;reflexivity|exact wdreq_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_cons) src dst hp out);[vm_compute;reflexivity|exact cons_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_bdep) src dst hp out);[vm_compute;reflexivity|exact bdep_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_bexit) src dst hp out);[vm_compute;reflexivity|exact bexit_hash_frame].
Qed.
End Qz7d8.

Module Qz7d9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Definition request_source:exp 64:=Op Add[loc "p";Panop Mul[loc "i";loc "sz"]].
Definition request_destination:=indexed_address(strlit "roots")(strlit "i")32.
Definition request_choice (c:N*string):prog 64:=If(Cmp Equal(loc "kind")(panLang.Const(n2w(fst c))))
(discard(snd c)[request_source;request_destination])panLang.Skip.
Definition request_choices:list (N*string):=[(0,"htr_deposit");(1,"htr_wdreq");(2,"htr_cons");(3,"htr_bdep");(4,"htr_bexit")].
Definition request_increment:prog 64:=Assign Local(strlit "i")(Op Add[loc "i";panLang.Const(n2w 1)]).
Fixpoint request_dispatch cs:=match cs with []=>request_increment|c::rest=>Seq(request_choice c)(request_dispatch rest) end.
Definition request_guard:exp 64:=Cmp Less(loc "i")(loc "n").
Definition request_hash_loop:=While request_guard(request_dispatch request_choices).


Definition request_choice_site(p:prog 64):=existsb(fun c=>bool_decide(p=request_choice c))request_choices.
Lemma request_choice_observed c:In c request_choices ->request_choice_site(request_choice c)=true.
Proof. intro H;apply existsb_exists;exists c;split;[exact H|apply bool_decide_spec;reflexivity]. Qed.
Lemma request_choice_frame {F}(s t:state 64 F) c roots i n hp a:
In c request_choices ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")i ->w2n i<n ->w2n roots+32*n<=dimword 64 ->
w2n a+8<=w2n roots ->evaluate(request_choice c,s)=(None,t) ->locals t=locals s /\memory t a=memory s a.
Proof.
intros Member M H Hi Old R I Less Room Below E;destruct(if_normal_side _ _ _ _ _ E) as[Call|Skip].
- assert(Name:List.In(snd c)["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto. }
assert(Addr:w2n(indexed_word roots i 32)=w2n roots+32*w2n i).
{ unfold indexed_word,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64)) with 32;rewrite (N.mod_small(w2n i*32)) by lia;rewrite N.mod_small by lia;lia. }
split;[exact(proj1(discard_done _ _ _ _ Call))|].
apply(installed_record_call s t (snd c) request_source request_destination hp (indexed_word roots i 32) Name M H Hi
(indexed_eval _ _ _ _ _ _ R I) ltac:(rewrite Addr;lia) Call a Old);left;rewrite Addr;lia.
- rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;auto.
Qed.
Lemma request_dispatch_frame {F} root(start:state 64 F) a roots i n:
mapped start ->w2n i<n ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p s,reached root start p s ->request_choice_site p=true ->allocated_through(w2n a+8)(globals s)) ->
forall cs, incl cs request_choices ->forall s t, reached root start(request_dispatch cs)s ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")i ->evaluate(request_dispatch cs,s)=(None,t) ->
exists u,reached root start request_increment u /\locals u=locals s /\memory u a=memory s a /\evaluate(request_increment,u)=(None,t).
Proof.
intros M Less Room Below Floors cs;induction cs as[|c rest IH];intros Sub s t Site R I E.
- exists s;auto.
- destruct(seq_done _ _ _ _ E) as(u & Choice & Tail).
assert(At:reached root start(request_choice c)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Member:In c request_choices) by(apply Sub;left;reflexivity).
destruct(Floors _ _ At(request_choice_observed _ Member)) as(hp & H & Old & Hi).
destruct(request_choice_frame s u c roots i n hp a Member (path_mapped _ _ _ _ M At) H Hi Old R I Less Room Below Choice) as(L & W).
destruct(IH ltac:(intros x X;apply Sub;right;exact X) u t ltac:(eapply reached_child;[exact Site|apply seq_right_run;exact Choice])
ltac:(unfold has_word;rewrite L;exact R) ltac:(unfold has_word;rewrite L;exact I) Tail) as(v & Last & Ls & Cell & Run).
exists v;split;[exact Last|rewrite Ls,L,Cell,W;auto].
Qed.
End Qz7d9.

Module Qz7da.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Lemma request_guard_bound {F}(s:state 64 F) j n w:j<=n ->n<=2^32 ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit "n")(n2w n) ->eval s request_guard=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn [request_guard loc eval];rewrite I,N;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec (Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros [= <-] NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold signed_index in *;
change(INT_MIN 64) with 9223372036854775808 in *;change(2^32) with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia;lia.
Qed.
Theorem request_hash_loop_frame {F} root(start s t:state 64 F) roots n a:
mapped start ->reached root start request_hash_loop s ->n<=2^32 ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p st,reached root start p st ->request_choice_site p=true ->allocated_through(w2n a+8)(globals st)) ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map Site Bound R I Nw Room Old Floor Run.
assert(A:forall fuel st j,clock st=fuel ->j<=n ->reached root start request_hash_loop st ->
has_word st(strlit "roots")roots ->has_word st(strlit "i")(n2w j) ->has_word st(strlit "n")(n2w n) ->
evaluate(request_hash_loop,st)=(None,t) ->memory t a=memory st a).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st j <- Le At Rs Is Ns E.
unfold request_hash_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st request_guard) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On;[|injection E as <-;reflexivity].
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
set(body:=request_dispatch request_choices) in *;destruct(evaluate(body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound body eq_refl _ _ _ Step) as Q;destruct r;try discriminate;contradiction.
- pose proof(request_guard_bound st j n w Le Bound Is Ns G Nz) as Less.
assert(Here:reached root start body(dec_clock st)) by(eapply reached_child;[exact At|apply(while_body_run request_guard body st w G Nz Time)]).
assert(Bits:w2n(n2w j:word 64)=j) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Bound;lia]).
destruct(request_dispatch_frame root start a roots (n2w j) n Map ltac:(rewrite Bits;exact Less) Room Old Floor request_choices
(fun _ P=>P) (dec_clock st) z Here Rs Is Step) as(u & _ & _ & Cell & Bump).
destruct(assignment_state _ _ _ _ Bump) as(x & V & Z);assert(W:memory z a=memory st a) by(rewrite Z;exact Cell).
assert(Back:reached root start request_hash_loop z) by(eapply reached_child;[exact At|apply(while_next_run request_guard body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
pose proof(nested_stride_sound(strlit "roots")body 0 eq_refl (dec_clock st) roots Rs) as R2;
pose proof(nested_stride_sound(strlit "n")body 0 eq_refl (dec_clock st) (n2w n) Ns) as N2;
pose proof(nested_stride_sound(strlit "i")body 1 eq_refl (dec_clock st) (n2w j) Is) as I2;
rewrite Step,(proj1 WORD_ADD_0) in R2,N2;rewrite Step,word_add_n2w in I2.
exact(eq_trans(IH(clock z) ltac:(lia) z (j+1) eq_refl ltac:(lia) Back R2 I2 N2 E)W). }
exact(A(clock s)s 0 eq_refl ltac:(lia) Site R I Nw Run).
Qed.
End Qz7da.

Module Qz7db.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7da.
Definition guarded_record_site(p:prog 64):=match p with
|If _ (panLang.Call _ f _) _=>existsb(fun c=>bool_decide(f=strlit(snd c)))request_choices
|_=>false end.
Lemma guarded_record_observed p:request_choice_site p=true ->guarded_record_site p=true.
Proof. intros Check;apply existsb_exists in Check as(c & Member & Eq);apply bool_decide_spec in Eq;subst p;
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. Qed.
Example request_choice_writers:forallb(excluded_entry guarded_record_site Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem installed_request_loop_preserves {F}(s t:state 64 F) roots n a:
mapped s ->allocated_through(w2n a+8)(globals s) ->n<=2^32 ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Floor Cap R I Nw Room Old E;refine(request_hash_loop_frame request_hash_loop s s t roots n a M (reached_root _ _) Cap R I Nw Room Old _ E).
intros p st Path Mark;refine(runtime_heap_floor request_hash_loop s _ (proj1 M) _ guarded_record_site request_choice_writers
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Floor p st Path (guarded_record_observed p Mark)).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_hash_loop s q y (proj1 M)
ltac:(vm_compute;reflexivity) Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz7db.

Module Qz7dc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7d5.
Definition request_buffer_size:exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Lemma request_buffer_size_eval {F}(s:state 64 F) n:
has_word s(strlit "n")(n2w n) ->eval s request_buffer_size=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn [request_buffer_size eval loc extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma reached_request_buffer {F}(s t:state 64 F) tail hp out n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
evaluate(reserve_hash_record(strlit "roots") request_buffer_size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record(strlit "roots")request_buffer_size tail)s tail b /\
has_word b(strlit "roots")hp /\has_word b(strlit "out")out /\has_word b(strlit "n")(n2w n) /\
w2n hp+(n*32+32)<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap E;set(p:=reserve_hash_record(strlit "roots")request_buffer_size tail).
assert(Small:n*32+32<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
cbn [extra.OPT_MMAP] in A;rewrite(request_buffer_size_eval c n Nc) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w(n*32+32)) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w(n*32+32)))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
- split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nc|];split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End Qz7dc.

Module Qz7dd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7c3 Qz7bc Qz7b7.
Lemma progressive_call_frame {F}(s t:state 64 F) data count dest hp out n:mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize_progressive"[data;count;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Bound Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_merkleize_progressive,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_output_frame en z hp out n rv M H Fit _ _ Bound Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition build_list_digest:=discard "merkleize_progressive"[loc "roots";loc "n";loc "out"].
Definition mix_list_length:=discard "mix_in_length"[loc "out";loc "len";loc "out"].
Definition prior_hash_cell {F}(s t:state 64 F) (hp scratch out:word 64):=forall a,
w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Theorem chunk_list_hash_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_plist_chunks,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc ScratchFit O Nw Bound Room E.
destruct(returning_sequence build_list_digest _ _ _ _ eq_refl E) as(u & Build & Tail).
destruct(returning_sequence mix_list_length _ _ _ _ eq_refl Tail) as(v & Mix & R).
pose proof(progressive_call_frame s u (loc "roots")(loc "n")(loc "out") hp out n M H Fit O Nw Bound Room Build) as W.
pose proof(proj1(discard_done _ _ _ _ Build)) as Lu.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact O).
assert(Su:FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_ & Entries & _);rewrite(run_keeps_key _ _ Entries (build_list_digest,s)(proj1 M) eq_refl _ _ Build);exact Sc. }
destruct(ordinary_call_exit _ _ _ _ _ Mix Logic.I) as(args & pc & ls & sh & rv & last & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[loc "out";loc "len";loc "out"]=Some args) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval u(loc "out")=Some(ValWord out)) in Ou;rewrite Ou in Args;destruct(eval u(loc "len"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_mix_in_length,One))) by(vm_compute;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Build)(proj1 M)) as Cu;unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(mix_length_frame en last scratch out rv Cu Su ltac:(unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ScratchFit Room Run) as Wm end.
intros a Old S D;rewrite(return_zero_state _ _ _ R);change(memory last a=memory s a);exact(eq_trans(Wm a S D)(W a Old D)).
Qed.
End Qz7dd.

Module Qz7de.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7c3 Qz7bc Qz7b7.
Import Qz7dd Qz7d1 Qz7d0 Qz7cc Qz7d2.
Lemma chunk_list_call_frame {F}(s t:state 64 F) data count len dest hp scratch out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_plist_chunks"[data;count;len;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s len);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_htr_plist_chunks,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(chunk_list_hash_frame en z hp scratch out n rv M H Fit Sc Safe _ _ Cap Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition progressive_packed_call:=discard "htr_plist_chunks"[packed_part 0;packed_part 1;loc "n";loc "out"].
Theorem progressive_bytes_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_pbytes,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(marked_pack_prefix s t (Seq progressive_packed_call release_return) hp out n ret M H Fit Nw O Cap E)
as(b & fin & next & Mb & Range & Hn & Count & Ob & _ & Sb & Tmp & Body & End).
destruct(returning_sequence progressive_packed_call _ _ _ _ eq_refl Body) as(u & ListRun & Rest).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Rest) as(z & Rel & R).
pose proof(chunk_list_call_frame b u (packed_part 0)(packed_part 1)(loc "n")(loc "out") next scratch out ((n+31)/32) Mb Hn (proj2 Range)
(eq_trans Sb Sc) Ob Count ltac:(change(2^32) with 4294967296 in Cap|-*;lia) Safe Room ListRun) as W.
intros a Old S D;rewrite End,(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ ListRun)(proj1 Mb)) Rel).
rewrite(W a ltac:(lia) S D);apply Tmp;left;exact Old.
Qed.
End Qz7de.

Module Qz7df.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Definition request_list_hash:=function_body guestFn_htr_request_list.
Definition hash_request_roots:=discard "htr_plist_chunks"[loc "roots";loc "n";loc "n";loc "out"].
Definition request_loop_tail:=Seq request_hash_loop(Seq hash_request_roots release_return).
Definition request_list_sites(p:prog 64):=match p with While _ (Seq h _)=>guarded_record_site h
|_=>invokes_name(strlit "htr_plist_chunks")p end.
Example request_list_writers:forallb(excluded_entry request_list_sites Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem request_list_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(request_list_hash,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(reached_request_buffer s t (Dec(strlit "i")One(panLang.Const(n2w 0))request_loop_tail) hp out n ret M H Fit O Nw Cap E)
as(b & fin & Site & Roots & Ob & Nb & Space & Before & Decl & End).
change(reached request_list_hash s (Dec(strlit "i")One(panLang.Const(n2w 0))request_loop_tail) b) in Site.
destruct(declared_return_view _ _ _ _ request_list_hash s b fin ret Site Decl) as(v & f & Zero & Inside & Body & End2).
injection Zero as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(c:=st) in * end.
destruct(Qz8c.seq_return_after request_hash_loop _ _ _ _ (fun x z v X=>byte_flow_sound request_hash_loop eq_refl x z _ X) Body) as(u & Loop & Tail).
destruct(returning_sequence hash_request_roots _ _ _ _ eq_refl Tail) as(y & Hash & Close).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Close) as(z & Release & Done).
assert(At:reached request_list_hash s request_hash_loop c) by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Final:reached request_list_hash s hash_request_roots u) by(eapply reached_child;[eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(Rc:has_word c(strlit "roots")hp) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Roots).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Oc:has_word c(strlit "out")out) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ob).
pose proof(nested_stride_sound(strlit "out")request_hash_loop 0 eq_refl c out Oc) as Ou;
pose proof(nested_stride_sound(strlit "n")request_hash_loop 0 eq_refl c (n2w n) Nc) as Nu;rewrite Loop,(proj1 WORD_ADD_0) in Ou,Nu.
destruct length_path_checks as(_ & K & _);pose proof(proj2(reached_keeps_key _ _ K request_list_hash s _ _ (proj1 M) eq_refl Final)) as Key.
intros a Old Sep D;assert(Floor:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact H|lia]).
assert(Floors:forall p st,reached request_list_hash s p st ->request_list_sites p=true ->allocated_through(w2n a+8)(globals st)).
{ intros p st Path Mark;refine(runtime_heap_floor request_list_hash s _ (proj1 M) _ request_list_sites request_list_writers eq_refl eq_refl Floor p st Path Mark).
intros q y0 args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_list_hash s q y0 (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
pose proof(installed_request_loop_preserves c u hp n a (path_mapped _ _ _ _ M At)(Floors _ _ At eq_refl) Cap Rc (bind_same _ _ _) Nc ltac:(lia) Old Loop) as W.
destruct(Floors _ _ Final eq_refl) as(next & Hn & Low & Hi).
pose proof(chunk_list_call_frame u y (loc "roots")(loc "n")(loc "n")(loc "out") next scratch out n (path_mapped _ _ _ _ M Final) Hn Hi (eq_trans Key Sc) Ou Nu Cap Safe Room Hash a Low Sep D) as V.
rewrite End,End2,(return_zero_state _ _ _ Done);change(memory z a=memory s a);
rewrite(release_mark_memory y z (eq_trans(evaluate_code_invariant _ _ _ _ Hash)(path_code _ _ (proj1 M) _ _ Final)) Release),V,W;change(memory b a=memory s a);rewrite Before;reflexivity.
Qed.
End Qz7df.

Module Qz7e0.
Import Base.
Import words.
Import lemmas.
Import Qz80.
Open Scope N_scope.

Import Qz33e.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r :=
exists hi,q=hi*2^i /\ a/2^i=d*hi+r /\ r<d.
Lemma division_initial a : a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r : prefix_division a (N.succ j) q r ->
let v:=next_remainder a j r in
if v <? d then prefix_division a j q v
else prefix_division a j (N.lor q (2^j)) (v-d).
Proof.
intros (hi & -> & Prefix & Small) v.
pose proof(prefix_halving a j) as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v) by (unfold v,next_remainder;nia).
pose proof(N.mod_lt (a/2^j) 2 ltac:(discriminate)) as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d) as [Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor (hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace (hi*(2*2^j)) with ((2*hi)*2^j) by ring.
replace (2^j) with (1*2^j) at 2 by ring.
rewrite <-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change (N.lor (2*hi) 1*2^j=(2*hi+1)*2^j).
replace (2*hi) with (hi*2) by ring;change (N.lor (hi*2^1) 1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change (2^1) with 2;ring. }
exists (2*hi+1);repeat split;try assumption;unfold v,next_remainder in *;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d /\r=a mod d.
Proof.
intros (hi & Q & A & R);change(2^0) with 1 in *;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End Qz7e0.

Module Qz7e1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qz33d Qz33e Qz3 Qz1 Qz13 Qzdd Qz60 Qz5 Qz80 Qz2fe.
Open Scope N_scope.

Import Qz33f Qz1b Qz3c.
Local Opaque evaluate.
Import Qz7e0.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Definition division_state {F} (s:state 64 F) a (i:N):=exists iw q r,
has_word s (strlit "a") a /\has_word s (strlit "b") (n2w d) /\
has_word s (strlit "i") iw /\has_word s (strlit "q") q /\has_word s (strlit "r") r /\
w2n iw=i /\ prefix_division d (w2n a) i (w2n q) (w2n r).
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals] in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F) a j :
j<64 -> division_state s a (N.succ j) ->evaluate(division_step,s)=(None,t) ->division_state t a j.
Proof.
intros Bits (iw & q & r & A & B & I & Q & R & Index & Inv) Run.
destruct(seq_done _ _ _ _ Run) as (u & Dec & Tail).
destruct(assignment_state _ _ _ _ Dec) as (iv & V & ->).
cbn [eval extra.OPT_MMAP] in V;rewrite I in V;injection V as <-.
set (jw:=(iw-n2w 1)%w);set (u:=set_var(strlit "i")(ValWord jw)s) in *.
assert(J:w2n jw=j) by (unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(seq_done _ _ _ _ Tail) as (z & Shift & Branch).
destruct(assignment_state _ _ _ _ Shift) as (rv & V & ->).
assert(Low:w2n r<d) by (destruct Inv as (? & _ & _ & L);exact L).
change(eval u shift_remainder=Some rv) in V.
rewrite (shift_input u a jw r ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(lia) ltac:(lia)),J in V.
injection V as <-;set (v:=next_remainder(w2n a) j (w2n r)) in *.
set (z:=set_var(strlit "r")(ValWord(n2w v))u) in *.
assert(Fit:v<dimword 64) by (unfold v,next_remainder;pose proof(N.mod_lt (w2n a/2^j) 2 ltac:(discriminate));change(dimword 64) with 18446744073709551616;lia).
assert(Zr:has_word z (strlit "r")(n2w v)) by (unfold z;slots).
assert(Zb:has_word z (strlit "b")(n2w d)) by (unfold z,u;slots).
pose proof(division_bit d (proj1 width) _ _ _ _ Inv) as Step;cbv zeta in Step;fold v in Step.
change(evaluate(reduce_remainder,z)=(None,t)) in Branch.
rewrite evaluate_eqn in Branch;cbn [reduce_remainder evaluate_body eval Qz2fe.local_arg] in Branch;rewrite Zr,Zb in Branch.
cbn [ValWord word_cmp] in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct (v<?d) eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t)) in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try (unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(seq_done _ _ _ _ Branch) as (y & Sub & Write).
destruct(assignment_state _ _ _ _ Sub) as (rv & V & ->).
cbn [eval Qz2fe.local_arg extra.OPT_MMAP] in V;rewrite Zr,Zb in V;injection V as <-.
set (rw:=(n2w v-n2w d)%w:word 64);set (y:=set_var(strlit "r")(ValWord rw)z) in *.
destruct(assignment_state _ _ _ _ Write) as (val & V & ->).
change(eval y q_update=Some val) in V.
rewrite(set_quotient_bit y q jw ltac:(unfold y,z,u;slots) ltac:(unfold y,z,u;slots) ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try (unfold y,z,u;slots);try exact J.
assert(High:d<=v) by (apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply or_fits;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End Qz7e1.

Module Qz7e2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qz33d Qz33e Qz3 Qz1 Qz13 Qzdd Qz60 Qz5 Qz80 Qz2fe.
Open Scope N_scope.

Import Qz33f Qz1b Qz3c.
Import Qz340 Qze6 Qz49.
Local Opaque evaluate.
Import Qz341 Qz7e0 Qz7e1.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Lemma division_loop_exit {F} (s t:state 64 F) a i:
i<=64 ->division_state d s a i ->evaluate(division_loop,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using (well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as (iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn [division_loop evaluate_body] in E;rewrite fix_clock_evaluate in E.
cbn [countdown_guard eval] in E;rewrite I in E;cbn [ValWord word_cmp] in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64) with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64)) with 0%Z in E.
destruct(Z.ltb_spec 0 (Z.of_N i)) as [Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(division_step,dec_clock s)) as [res u] eqn:Body.
destruct(assignment_outcomes division_step eq_refl _ _ _ Body) as [Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1)) by lia.
apply(H (i-1) ltac:(lia) u ltac:(lia));[|exact E].
apply(division_iteration d width (dec_clock s) u a (i-1) ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0) by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition quotient_result (a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w d) ->
evaluate(initialize_division,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E) as (q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2) as (i0 & t3 & Init & B3 & _);injection Init as <-.
set (entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq division_loop qr_result,entry)=(Some(panSem.Return val),t3)) in B3.
rewrite evaluate_eqn in B3;cbn [evaluate_body] in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(division_loop,entry)) as [[res|] u] eqn:L.
{ injection B3 as -> ->;exfalso;exact(all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e X;discriminate X) division_loop eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try (unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia) Init L) as (iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer d _ _ _ D) as (Qu & Re).
rewrite evaluate_eqn in B3;cbn [qr_result evaluate_body eval local_arg extra.OPT_MMAP] in B3;rewrite Q,R in B3.
cbn [option.OPTION_BIND option_map] in B3;destruct(_<=?_) in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w d) ->
evaluate(function_body guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0) by(intro Eq;rewrite Eq in Dw;change(0=d) in Dw;lia).
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
cbn [ValWord word_cmp];destruct(bool_decide ((n2w d:word 64)=n2w 0)) eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s (Cmp Lower (local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn [local_arg eval];rewrite A,B;cbn [ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite (evaluate_eqn short_dividend_guard s) in E.
change short_dividend_guard with (If (Cmp Lower (local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"])) panLang.Skip) in E.
cbn [evaluate_body] in E;rewrite Cond in E;destruct(N.ltb_spec (w2n a) d) as [Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval local_arg extra.OPT_MMAP] in E;rewrite A in E.
cbn [option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite (evaluate_eqn panLang.Skip s) in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End Qz7e2.

Module Qz7e3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Definition ssz_count_guard(p:prog 64):=match p with Seq g _=>g|_=>panLang.Skip end.
Definition ssz_count_rest(p:prog 64):=match p with Seq _ q=>q|_=>panLang.Skip end.
Lemma count_guard_locals {F}(s t:state 64 F) g arg:evaluate(If g(discard "ssz_fail"[arg])panLang.Skip,s)=(None,t) ->locals t=locals s.
Proof. intro E;destruct(if_normal_side _ _ _ _ _ E) as[Call|Skip];[exact(proj1(discard_done _ _ _ _ Call))|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity]. Qed.
Theorem fixed_list_count_answer {F}(s t:state 64 F) bytes stride ret:
code s=guest_table ->has_word s(strlit "len")bytes ->has_word s(strlit "sz")(n2w stride) ->0<stride<=192 ->
evaluate(function_body guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(w2n bytes/stride)).
Proof.
intros C Len Size Width E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(guest_divide_fixed_width stride Width en z bytes val eq_refl eq_refl Body) as -> end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
destruct(returning_sequence (ssz_count_guard fixed_count_tail) _ _ _ _ eq_refl Tail) as(u & G1 & Suffix).
destruct(returning_sequence (ssz_count_guard(ssz_count_rest fixed_count_tail)) _ _ _ _ eq_refl Suffix) as(y & G2 & End).
assert(L:locals y=locals b) by(exact(eq_trans(count_guard_locals u y _ _ G2)(count_guard_locals b u _ _ G1))).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End.
unfold b in End;cbn [set_var set_locals locals] in End;rewrite FLOOKUP_UPDATE in End.
change((if size_of_sh_with_ctxt (structs y) One<=?32 then (Some(panSem.Return(ValWord(n2w(w2n bytes/stride):word 64))),empty_locals y) else (Some Error,y))=(Some(panSem.Return ret),last)) in End;destruct(_<=?_) in End;[injection End as <- _;reflexivity|discriminate].
Qed.
End Qz7e3.

Module Qz7e4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Definition prior_offset_addr:exp 64:=Op Sub[indexed_address(strlit "offs")(strlit "i")8;panLang.Const(n2w 8)].
Lemma checked_adjacent_offsets {F}(s t:state 64 F) offs j:
code s=guest_table ->has_word s(strlit "offs")offs ->has_word s(strlit "i")(n2w(j+1)) ->j<1073741824 ->
evaluate(offset_step,s)=(None,t) ->exists prev cur,
memory s(indexed_word offs(n2w j)8)=panSem.Word prev /\memory s(indexed_word offs(n2w(j+1))8)=panSem.Word cur /\w2n prev<=w2n cur.
Proof.
intros C O I Small E;change(evaluate(Dec(strlit "o") One (panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If range_guard(discard "ssz_fail"[panLang.Const(n2w 10)]) panLang.Skip)after_offset_range),s)=(None,t)) in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Run & _);destruct(scalar_load_word _ _ _ Read) as(cur & ->).
destruct(seq_done _ _ _ _ Run) as(u & Gate & Rest);set(en:=set_var(strlit "o")(ValWord cur)s) in *.
pose proof(normal_ssz_failure_guard en u range_guard (n2w 10) C Gate) as Pass.
rewrite evaluate_eqn in Gate;cbn [evaluate_body] in Gate;rewrite Pass in Gate;change(evaluate(panLang.Skip,en)=(None,u)) in Gate;
rewrite evaluate_eqn in Gate;cbn [evaluate_body] in Gate;injection Gate as <-.
destruct(seq_done _ _ _ _ Rest) as(y & Guard & Bump).
assert(Id:has_word en(strlit "i")(n2w(j+1))) by(apply bind_other;[discriminate|exact I]).
assert(Base:has_word en(strlit "offs")offs) by(apply bind_other;[discriminate|exact O]).
assert(Positive:eval en(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1))).
{ cbn [loc eval];rewrite Id;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64)) with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia);change(INT_MIN 64) with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808 (j+1));[lia|];destruct(Z.ltb_spec 0 (Z.of_N(j+1)));[reflexivity|lia]. }
change(evaluate(If(Cmp Less(panLang.Const(n2w 0))(loc "i"))(If(Cmp Lower(loc "o")(panLang.Load One prior_offset_addr))
(discard "ssz_fail"[panLang.Const(n2w 11)])panLang.Skip)panLang.Skip,en)=(None,y)) in Guard.
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Positive in Guard.
pose proof(normal_ssz_failure_guard en y _ (n2w 11) C Guard) as Good.
assert(Cur:has_word en(strlit "o")cur) by apply bind_same.
change(match eval en(loc "o"),eval en(panLang.Load One prior_offset_addr) with
|Some(Val(Word x)),Some(Val(Word z))=>Some(ValWord(if (x<+z)%w then (n2w 1:word 64) else n2w 0))|_,_=>None end=Some(ValWord(n2w 0))) in Good.
change(eval en(loc "o")=Some(ValWord cur)) in Cur;rewrite Cur in Good.
destruct(eval en(panLang.Load One prior_offset_addr)) as[[[prev]| | ]|] eqn:P;try discriminate Good.
cbn [ValWord] in Good.
rewrite word_lo_w2n in Good;destruct(N.ltb_spec(w2n cur)(w2n prev));[discriminate Good|].
assert(Addr:eval en prior_offset_addr=Some(ValWord(indexed_word offs(n2w j)8))).
{ unfold prior_offset_addr;cbn [eval extra.OPT_MMAP];fold(eval en(indexed_address(strlit "offs")(strlit "i")8)).
rewrite(indexed_eval _ _ _ _ _ _ Base Id);change(Some(ValWord(indexed_word offs(n2w(j+1))8-n2w 8)%w)=Some(ValWord(indexed_word offs(n2w j)8)));unfold indexed_word;rewrite <-word_add_n2w;do 2 f_equal;stack_removeProof.wring. }
exists prev,cur;split;[exact(read_cell_word en _ _ _ Addr P)|split;[exact(read_cell_word s _ _ _ (indexed_eval _ _ _ _ _ _ O I) Read)|lia]].
Qed.
End Qz7e4.

Module Qz7e5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Definition ordered_offset_pair {F}(s:state 64 F) offs k:=exists prev cur,
memory s(indexed_word offs(n2w k)8)=panSem.Word prev /\memory s(indexed_word offs(n2w(k+1))8)=panSem.Word cur /\w2n prev<=w2n cur.
Theorem offset_loop_order {F} offs fixed len n k:forall j(s t:state 64 F),code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w j) ->j<=k+1<n ->n<1073741824 ->evaluate(checked_offset_loop,s)=(None,t) ->ordered_offset_pair s offs k.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t C O Fix L N I Bounds Small Run.
unfold checked_offset_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(offset_guard_value s j n I N ltac:(lia) Small),(proj2(N.ltb_lt j n) ltac:(lia)) in Run.
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(offset_step,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(ordinary_or_raise_sound offset_step eq_refl _ _ _ Row) as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j (k+1)) as[->|Later];[exact(checked_adjacent_offsets (dec_clock s) u offs k C O I ltac:(lia) Row)|].
assert(Stay:forall key,Qz3e.framed key offset_step=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) by(intros key Q;exact(Qz3e.framed_sound _ _ Q _ _ _ Row Logic.I)).
assert(Id:has_word u(strlit "i")(n2w(j+1))) by(pose proof(nested_stride_sound (strlit "i") offset_step 1 eq_refl (dec_clock s) _ I) as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row) C)).
assert(Transfer:forall key w,Qz3e.framed key offset_step=true ->has_word s key w ->has_word u key w) by(intros key w Frame;unfold has_word;rewrite(Stay key Frame);auto).
destruct(IH(clock u) ltac:(lia) (j+1) u eq_refl t Cu (Transfer (strlit "offs") _ eq_refl O) (Transfer (strlit "fixed") _ eq_refl Fix) (Transfer (strlit "len") _ eq_refl L) (Transfer (strlit "n") _ eq_refl N) Id ltac:(lia) Small Run) as(prev & cur & Prev & Cur & Order).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) offset_step eq_refl (dec_clock s) u _ C Row) as D;exists prev,cur;rewrite <-(f_equal fst D:memory u=memory s);auto.
Qed.
Theorem installed_ssz_offset_order {F}(s t:state 64 F) offs fixed len n k ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->k+1<n ->n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->ordered_offset_pair s offs k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0) in Eq;lia).
change(evaluate(Seq offset_prefix (Dec(strlit "i") One(panLang.Const(n2w 0))(Seq checked_offset_loop offset_end)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(offset_prefix,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn [evaluate_body eval loc];rewrite N;cbn [word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & Init & Run & _).
set(en:=set_var(strlit "i") v s) in Run.
assert(No:@return_spec F (fun _=>False) checked_offset_loop) by(apply while_return_spec;intros a b w R;exact(ordinary_or_raise_sound offset_step eq_refl _ _ _ R)).
destruct(seq_return_after _ _ _ _ _ No Run) as(u & Loop & Tail).
injection Init as <-.
assert(Pass:forall key w,key<>strlit "i" ->has_word s key w ->has_word (set_var(strlit "i")(ValWord(n2w 0))s) key w) by(intros key w Ne H;apply bind_other;congruence).
exact(offset_loop_order offs fixed len n k 0 en u C (Pass (strlit "offs") offs ltac:(discriminate) O) (Pass (strlit "fixed") fixed ltac:(discriminate) Fix) (Pass (strlit "len") len ltac:(discriminate) L) (Pass (strlit "n") (n2w n) ltac:(discriminate) N) ltac:(apply bind_same) ltac:(lia) Small Loop).
Qed.
End Qz7e5.

Module Qz7e6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766 Qz7e3.
Import Qz37f Qz4c Qz771.
Definition request_keys:list(string*string):=[("o0","n0");("o1","n1");("o2","n2");("o3","n3");("o4","n4")].
Fixpoint emit_request_rows off (keys:list(string*string)):prog 64:=match keys with
|[]=>panLang.Return(loc "rq")
|(o,n)::xs=>Seq(panLang.Store(increment(strlit "rq")(n2w off))(add_locals "p" o))
(Seq(panLang.Store(increment(strlit "rq")(n2w(off+8)))(loc n))(emit_request_rows(off+16)xs)) end.
Definition installed_request_stores:=match find_binding(strlit "n4")(function_body guestFn_decode_requests) with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example installed_request_rows:installed_request_stores=emit_request_rows 0 request_keys.
Proof. reflexivity. Qed.
Fixpoint request_rows_layout (mem:word 64->word_lab 64) rq base off (keys:list(string*string)) (v:string->word 64):Prop:=
match keys with []=>True|(o,n)::xs=>mem(rq+n2w off)%w=panSem.Word(base+v o)%w /\
mem(rq+n2w(off+8))%w=panSem.Word(v n) /\request_rows_layout mem rq base (off+16) xs v end.
Lemma emitted_request_rows_sound {F} keys:forall off (s t:state 64 F) rq base v ret,
has_word s(strlit "rq")rq ->has_word s(strlit "p")base ->
(forall o n,In(o,n)keys ->has_word s(strlit o)(v o) /\has_word s(strlit n)(v n)) ->
w2n rq+off+16*N.of_nat(List.length keys)<dimword 64 ->
evaluate(emit_request_rows off keys,s)=(Some(panSem.Return ret),t) ->
ret=ValWord rq /\request_rows_layout(memory t)rq base off keys v /\
forall a,w2n a<w2n rq+off ->memory t a=memory s a.
Proof.
induction keys as[|[o n] rest IH];intros off s t rq base v ret R P Values Fit Run.
- rewrite evaluate_eqn in Run;cbn [emit_request_rows loc evaluate_body eval] in Run;rewrite R in Run;destruct(_<=?_) in Run;[injection Run as <- <-;repeat split;auto|discriminate].
- destruct(return_after_store _ _ _ _ _ _ Run) as(u & Ptr & Tail);destruct(return_after_store _ _ _ _ _ _ Tail) as(z & Count & Rest).
destruct(Values o n (or_introl eq_refl)) as(O & Nw).
pose proof(proj1(store_keeps_bindings _ _ _ _ Ptr)) as L1;pose proof(proj1(store_keeps_bindings _ _ _ _ Count)) as L2.
assert(Ru:has_word u(strlit "rq")rq) by(unfold has_word;rewrite L1;exact R).
assert(Nu:has_word u(strlit n)(v n)) by(unfold has_word;rewrite L1;exact Nw).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ R) (add_locals_eval s "p" o base (v o) P O) Ptr) as(_ & A & Other1).
destruct(stored_word u z _ (loc n) _ (v n) (increment_eval _ _ _ _ Ru) Nu Count) as(_ & B & Other2).
cbn [List.length] in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+16) z t rq base v ret ltac:(unfold has_word;rewrite L2,L1;exact R) ltac:(unfold has_word;rewrite L2,L1;exact P)
ltac:(intros x y InTail;unfold has_word;rewrite L2,L1;apply Values;right;exact InTail) ltac:(lia) Rest) as(Ret & Layout & Prior).
assert(X:w2n(rq+n2w off)%w=w2n rq+off) by(apply frame_slot_offset;lia).
assert(Y:w2n(rq+n2w(off+8))%w=w2n rq+(off+8)) by(apply frame_slot_offset;lia).
assert(D:(rq+n2w off)%w<>(rq+n2w(off+8))%w) by(intro Eq;apply(f_equal w2n) in Eq;lia).
split;[exact Ret|];split.
+ cbn [request_rows_layout];rewrite !Prior by lia;rewrite Other2 by exact D;auto.
+ intros a Lt;rewrite Prior by lia;rewrite Other2,Other1 by(intro Eq;apply(f_equal w2n) in Eq;lia);reflexivity.
Qed.
End Qz7e6.

Module Qz7e7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Record count_binding:={lower_key:string;upper_key:string;count_key:string;record_width:N}.
Definition request_count_bindings:=[Build_count_binding "o0" "o1" "n0" 192;Build_count_binding "o1" "o2" "n1" 76;
Build_count_binding "o2" "o3" "n2" 116;Build_count_binding "o3" "o4" "n3" 184;Build_count_binding "o4" "len" "n4" 68].
Definition interval_bytes op:exp 64:=Op Sub[loc(upper_key op);loc(lower_key op)].
Definition bind_count op tail:=DecCall(strlit(count_key op))One(strlit "ssz_fixed_list_count")
[interval_bytes op;panLang.Const(n2w(record_width op));panLang.Const(n2w 9223372036854775807)]tail.
Fixpoint bind_counts ops tail:=match ops with []=>tail|op::xs=>bind_count op(bind_counts xs tail) end.
Definition request_count_stage:=match find_binding(strlit "n0")(function_body guestFn_decode_requests) with Some p=>p|None=>panLang.Skip end.
Example installed_request_counts:request_count_stage=bind_counts request_count_bindings installed_request_stores.
Proof. reflexivity. Qed.
Definition count_locals {F}(s:state 64 F) ready (v:string->word 64):=forall key,In key ready ->has_word s(strlit key)(v key).
Definition count_value (v:string->word 64) op:word 64:=n2w(w2n(v(upper_key op)-v(lower_key op))%w/record_width op).
Fixpoint count_checks ready (v:string->word 64) ops:Prop:=match ops with []=>True|op::xs=>
In(lower_key op)ready /\In(upper_key op)ready /\0<record_width op<=192 /\v(count_key op)=count_value v op /\
count_checks(count_key op::ready)v xs end.
Fixpoint bound_keys ready ops:=match ops with []=>ready|op::xs=>bound_keys(count_key op::ready)xs end.
Theorem bound_counts_sound {F} ops:forall ready v tail (s t:state 64 F) ret,
code s=guest_table ->count_locals s ready v ->count_checks ready v ops ->
evaluate(bind_counts ops tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),code b=guest_table /\count_locals b(bound_keys ready ops)v /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction ops as[|op xs IH];intros ready v tail s t ret C Locals Tests E.
- exists s,t;auto.
- destruct Tests as(Lo & Hi & Width & Ans & Next).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(V:eval s(interval_bytes op)=Some(ValWord(v(upper_key op)-v(lower_key op))%w)).
{ cbn [interval_bytes loc eval extra.OPT_MMAP];rewrite(Locals _ Hi),(Locals _ Lo);reflexivity. }
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(fixed_list_count_answer en z _ (record_width op) val C eq_refl eq_refl Width Call) as A end.
change(val=ValWord(count_value v op)) in A;rewrite <-Ans in A;subst val.
lazymatch type of Run with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(L:count_locals b(count_key op::ready)v).
{ intros key [<-|K];[apply bind_same|];destruct(decide(key=count_key op)) as[->|Ne];[apply bind_same|].
apply bind_other;[intro Eq;injection Eq;congruence|exact(Locals _ K)]. }
exact(IH _ _ _ b last ret (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) L Next Run).
Qed.
End Qz7e7.

Module Qz7e8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Definition offset_locals:list string:=["rq";"p";"len";"o0";"o1";"o2";"o3";"o4"].
Definition counted_values (v:string->word 64) k:=match List.find(fun op=>bool_decide(k=count_key op))request_count_bindings with
|Some op=>count_value v op|None=>v k end.
Lemma count_environment_ready v:count_checks offset_locals (counted_values v) request_count_bindings.
Proof. cbn [count_checks request_count_bindings];repeat split;try reflexivity;try (cbn [offset_locals lower_key upper_key count_key List.In];tauto);try (cbn [record_width];lia). Qed.
Lemma retained_offset_values v k:In k offset_locals ->counted_values v k=v k.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];reflexivity. Qed.
Theorem installed_request_table {F}(s t:state 64 F) v ret:
code s=guest_table ->count_locals s offset_locals v ->w2n(v "rq")+80<dimword 64 ->
evaluate(request_count_stage,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(counted_values v).
Proof.
intros C L Room E;rewrite installed_request_counts in E.
destruct(bound_counts_sound request_count_bindings offset_locals (counted_values v) installed_request_stores s t ret C
ltac:(intros key K;rewrite(retained_offset_values v key K);exact(L key K)) (count_environment_ready v) E)
as(b & fin & _ & Loc & Stores & Mem);rewrite installed_request_rows in Stores.
assert(R:has_word b(strlit "rq")(v "rq")) by(apply (Loc "rq");cbn;tauto).
assert(P:has_word b(strlit "p")(v "p")) by(apply (Loc "p");cbn;tauto).
assert(Fields:forall o n,In(o,n)request_keys ->has_word b(strlit o)(counted_values v o) /\has_word b(strlit n)(counted_values v n)).
{ intros o n Member;destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;split;apply Loc;cbn;tauto. }
destruct(emitted_request_rows_sound request_keys 0 b fin (v "rq") (v "p") (counted_values v) ret R P Fields
ltac:(change(w2n(v "rq")+0+80<dimword 64);lia) Stores) as(Answer & Table & _);rewrite <-Mem;exact(conj Answer Table).
Qed.
Lemma count_lookup_in_layout mem rq base off keys v:request_rows_layout mem rq base off keys v ->
forall k o n,List.nth_error keys k=Some(o,n) ->
mem(rq+n2w(off+16*N.of_nat k+8))%w=panSem.Word(v n).
Proof.
revert off;induction keys as[|[o0 n0] tail IH];intros off Table [|k] o n At;try discriminate At.
- injection At as <- <-;replace(off+16*N.of_nat O+8) with(off+8) by (change(N.of_nat O) with 0;lia);exact(proj1(proj2 Table)).
- rewrite Nat2N.inj_succ;replace(off+16*N.succ(N.of_nat k)+8) with(off+16+16*N.of_nat k+8) by lia;
exact(IH _ (proj2(proj2 Table)) _ _ _ At).
Qed.
End Qz7e8.

Module Qz7e9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Definition offset_rows:list(string*N):=[("o0",0);("o1",8);("o2",16);("o3",24);("o4",32)].
Definition scratch_field off:exp 64:=if off=?0 then Var Global(strlit "ssz_offs") else
Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Fixpoint bind_request_offsets rows tail:prog 64:=match rows with []=>tail|(k,off)::xs=>
Dec(strlit k)One(panLang.Load One(scratch_field off))(bind_request_offsets xs tail) end.
Example installed_offset_bindings:request_record_fields=bind_request_offsets offset_rows request_count_stage.
Proof. reflexivity. Qed.
Lemma scratch_field_address {F}(s:state 64 F) scratch off:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
eval s(scratch_field off)=Some(ValWord(scratch+n2w off)%w).
Proof. intro G;unfold scratch_field;destruct(N.eqb_spec off 0) as[->|Ne].
- rewrite(proj1 WORD_ADD_0);exact G.
- cbn [eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Fixpoint offset_keys ready (rows:list(string*N)):=match rows with []=>ready|(k,_)::xs=>offset_keys(k::ready)xs end.
Lemma bind_offsets_sound {F} rows:forall ready v tail (s t:state 64 F) scratch ret,
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->count_locals s ready v ->
(forall k off,In(k,off)rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->
evaluate(bind_request_offsets rows tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),code b=guest_table /\count_locals b(offset_keys ready rows)v /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction rows as[|[k off] xs IH];intros ready v tail s t scratch ret C G L Cells E.
- exists s,t;auto.
- destruct(returned_decl _ _ _ _ _ _ _ E) as(val & z & Read & Tail & ->).
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (scratch_field_address s scratch off G) Read) as Cell.
rewrite(Cells k off (or_introl eq_refl)) in Cell;injection Cell as <-.
set(b:=set_var(strlit k)(ValWord(v k))s).
assert(Lb:count_locals b(k::ready)v).
{ intros key [<-|K];[apply bind_same|];destruct(decide(key=k)) as[->|Ne];[apply bind_same|apply bind_other;[intro Eq;injection Eq;congruence|exact(L _ K)]]. }
exact(IH (k::ready) v tail b z scratch ret C G Lb (fun name d InTail=>Cells name d (or_intror InTail)) Tail).
Qed.
Theorem returned_request_fields {F}(s t:state 64 F) scratch v ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->count_locals s ["rq";"p";"len"] v ->
(forall k off,In(k,off)offset_rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->w2n(v "rq")+80<dimword 64 ->
evaluate(request_record_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(counted_values v).
Proof.
intros C G L Cells Room E;rewrite installed_offset_bindings in E.
destruct(bind_offsets_sound offset_rows ["rq";"p";"len"] v request_count_stage s t scratch ret C G L Cells E) as(b & fin & Cb & Vars & Body & End).
rewrite <-End;refine(installed_request_table b fin v ret Cb _ Room Body).
intros k M;apply Vars;cbn [offset_keys offset_rows offset_locals List.In] in *;tauto.
Qed.
End Qz7e9.

Module Qz7ea.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766 Qz7e3.
Definition request_strides:list N:=[192;76;116;184;68].
Definition request_interval {F}(s:state 64 F) offs (len:word 64) k lo hi:=
memory s(indexed_word offs(n2w k)8)=panSem.Word lo /\
(if k=?4 then hi=len else memory s(indexed_word offs(n2w(k+1))8)=panSem.Word hi).
Theorem validated_request_intervals {F}(s t:state 64 F) offs len ret:
code s=guest_table ->has_word s(strlit "offs")offs ->has_word s(strlit "fixed")(n2w 20) ->has_word s(strlit "len")len ->
has_word s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
forall k,k<5 ->exists lo hi,request_interval s offs len k lo hi /\w2n lo<=w2n hi<=w2n len /\
w2n(hi-lo)%w=w2n hi-w2n lo.
Proof.
intros C O X L N E k K.
destruct(installed_ssz_offset_range s t offs (n2w 20) len 5 k ret C O X L N K ltac:(lia) E) as(lo & Read & Lo).
destruct(N.eqb_spec k 4) as[->|NE].
- exists lo,len;split;[exact(conj Read eq_refl)|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
- destruct(installed_ssz_offset_order s t offs (n2w 20) len 5 k ret C O X L N ltac:(lia) ltac:(lia) E) as(prev & hi & P & H & Ordered).
rewrite Read in P;injection P as <-.
destruct(installed_ssz_offset_range s t offs (n2w 20) len 5 (k+1) ret C O X L N ltac:(lia) ltac:(lia) E) as(last & R & Range);rewrite H in R;injection R as <-.
exists lo,hi;split;[unfold request_interval;rewrite(proj2(N.eqb_neq k 4) NE);auto|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
Qed.
End Qz7ea.

Module Qz7eb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Definition request_word(mem:word 64->word_lab 64)(scratch:word 64) k:=match mem(indexed_word scratch(n2w k)8) with panSem.Word w=>w end.
Definition request_inputs mem scratch (rq base len:word 64)(key:string):word 64:=
if bool_decide(key="rq") then rq else if bool_decide(key="p") then base else if bool_decide(key="len") then len else
if bool_decide(key="o0") then request_word mem scratch 0 else if bool_decide(key="o1") then request_word mem scratch 1 else
if bool_decide(key="o2") then request_word mem scratch 2 else if bool_decide(key="o3") then request_word mem scratch 3 else request_word mem scratch 4.
Definition valid_request_workspace(mem:word 64->word_lab 64) scratch (len:word 64):=forall k,k<5 ->
let lo:=request_word mem scratch k in let hi:=if k=?4 then len else request_word mem scratch(k+1) in
mem(indexed_word scratch(n2w k)8)=panSem.Word lo /\w2n lo<=w2n hi<=w2n len.
Lemma checked_request_workspace {F}(s t:state 64 F) scratch len ret:code s=guest_table ->
has_word s(strlit "offs")scratch ->has_word s(strlit "fixed")(n2w 20) ->has_word s(strlit "len")len ->
has_word s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->valid_request_workspace(memory s)scratch len.
Proof.
intros C O X L N E k K;destruct(validated_request_intervals s t scratch len ret C O X L N E k K) as(lo & hi & (Read & Last) & Range & _).
unfold request_word;rewrite Read;destruct(k=?4);[rewrite Last in Range|rewrite Last];auto.
Qed.
Lemma workspace_fields mem scratch rq base len:valid_request_workspace mem scratch len ->
forall k off,In(k,off)offset_rows ->mem(scratch+n2w off)%w=panSem.Word(request_inputs mem scratch rq base len k).
Proof. intros Valid key off H;destruct H as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-.
- exact(proj1(Valid 0 ltac:(lia))).
- exact(proj1(Valid 1 ltac:(lia))).
- exact(proj1(Valid 2 ltac:(lia))).
- exact(proj1(Valid 3 ltac:(lia))).
- exact(proj1(Valid 4 ltac:(lia))).
Qed.
Definition bounded_request_table(mem:word 64->word_lab 64)(rq:word 64):=forall k width,
List.nth_error request_strides k=Some width ->exists n,mem(rq+n2w(16*N.of_nat k+8))%w=panSem.Word(n2w n) /\n<=2^32/width.
Lemma request_quotient_range (lo hi len:word 64) width:w2n lo<=w2n hi<=w2n len ->w2n len<=2^32 ->
w2n(hi-lo)%w/width<=2^32/width.
Proof. intros B C;rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.Div0.div_le_mono;lia. Qed.
Lemma layout_counts_bounded mem scratch rq base len final:valid_request_workspace mem scratch len ->w2n len<=2^32 ->
request_rows_layout final rq base 0 request_keys(counted_values(request_inputs mem scratch rq base len)) ->bounded_request_table final rq.
Proof.
intros Valid Cap Table [|[|[|[|[|k]]]]] width W;try (destruct k;discriminate W);injection W as <-.
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 0%nat "o0" "n0" eq_refl) as Cell.
exists(w2n(request_word mem scratch 1-request_word mem scratch 0)%w/192);split;[exact Cell|exact(request_quotient_range _ _ len 192 (proj2(Valid 0 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 1%nat "o1" "n1" eq_refl) as Cell.
exists(w2n(request_word mem scratch 2-request_word mem scratch 1)%w/76);split;[exact Cell|exact(request_quotient_range _ _ len 76 (proj2(Valid 1 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 2%nat "o2" "n2" eq_refl) as Cell.
exists(w2n(request_word mem scratch 3-request_word mem scratch 2)%w/116);split;[exact Cell|exact(request_quotient_range _ _ len 116 (proj2(Valid 2 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 3%nat "o3" "n3" eq_refl) as Cell.
exists(w2n(request_word mem scratch 4-request_word mem scratch 3)%w/184);split;[exact Cell|exact(request_quotient_range _ _ len 184 (proj2(Valid 3 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 4%nat "o4" "n4" eq_refl) as Cell.
exists(w2n(len-request_word mem scratch 4)%w/68);split;[exact Cell|exact(request_quotient_range _ _ len 68 (proj2(Valid 4 ltac:(lia))) Cap)].
Qed.
End Qz7eb.

Module Qz7ec.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Lemma request_check_validates {F}(s t:state 64 F) scratch len:code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "len")len ->
evaluate(request_offsets_call,s)=(None,t) ->valid_request_workspace(memory s)scratch len.
Proof.
intros C G Len E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Len,G in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>exact(checked_request_workspace en z scratch len rv C eq_refl eq_refl eq_refl eq_refl Body) end.
Qed.
Lemma allocated_request_counts {F}(s t:state 64 F) scratch hp base len ret:mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->valid_request_workspace(memory s)scratch len ->
evaluate(allocate_requests,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\bounded_request_table(memory t)hp.
Proof.
intros M Hp Fit Sc P Len Cap Valid E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 80) val (proj1 M) eq_refl Alloc) as(ptr & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s ptr) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit);change(w2n hp+80<=w2n(heap_next hp(n2w 80))) in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
set(v:=request_inputs(memory s)scratch hp base len).
assert(B:memory b=memory s) by exact Mem.
assert(Sb:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)) by(unfold b;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;exact Sc).
assert(Vars:count_locals b ["rq";"p";"len"] v).
{ intros k [<-|[<-|[<-|[]]]];unfold b;[apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact Len]]. }
destruct(returned_request_fields b last scratch v ret (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)) Sb Vars
ltac:(rewrite B;apply workspace_fields;exact Valid) ltac:(change(w2n hp+80<dimword 64);pose proof(w2n_lt(heap_next hp(n2w 80)));lia) Tail) as(Answer & Layout).
split;[exact Answer|exact(layout_counts_bounded (memory s)scratch hp base len (memory last) Valid Cap Layout)].
Qed.
End Qz7ec.

Module Qz7ed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Lemma request_list_call_frame {F}(s t:state 64 F) kind src count stride dest hp scratch out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_request_list"[kind;src;count;stride;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s kind),(eval s src),(eval s stride);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_request_list")=Some([(strlit "kind",One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(request_list_hash,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(request_list_frame en z hp scratch out n rv M H Fit _ _ Cap Sc Safe Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz7ed.

Module Qz7ee.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Definition active_guard:=Cmp Less(loc "i")(loc "n").
Definition active_index:=panLang.Shift ast.Lsr(loc "i")(panLang.Const(n2w 3)).
Definition active_address:=Op Add[loc "act";active_index].
Definition active_value:=Op Or[LoadByte active_address;panLang.Shift ast.Lsl(panLang.Const(n2w 1))(Op And[loc "i";panLang.Const(n2w 7)])].
Definition set_active:=StoreByte active_address active_value.
Definition next_active:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition active_loop:=While active_guard(Seq set_active next_active).
Lemma active_byte_eval {F}(s:state 64 F) base i:has_word s(strlit "act")base ->has_word s(strlit "i")(n2w i) ->
i<dimword 64 ->eval s active_address=Some(ValWord(base+n2w(i/8))%w).
Proof.
intros A I Fit;assert(V:eval s active_index=Some(ValWord(n2w(i/8)))).
{ cbn [active_index eval loc];rewrite I;change(Some(ValWord(word_lsr(n2w i:word 64)3))=Some(ValWord(n2w(i/8)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
cbn [active_address eval extra.OPT_MMAP loc];rewrite A,V;change(Some(ValWord(base+(n2w(i/8)+n2w 0))%w)=Some(ValWord(base+n2w(i/8))%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem active_mask_range {F}(s t:state 64 F) base n:has_word s(strlit "act")base ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->n<=256 ->
w2n base+32<=dimword 64 ->evaluate(active_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n base)32.
Proof.
intros A I Nw Cap Fit E a Sep;set(P:=fun x:state 64 F=>has_word x(strlit "act")base /\has_word x(strlit "n")(n2w n) /\
memory x a=memory s a /\exists i,i<=n /\has_word x(strlit "i")(n2w i)).
assert(S:P s) by(unfold P;split;[exact A|];split;[exact Nw|];split;[reflexivity|exists 0;split;[lia|exact I]]).
assert(T:P t).
{ refine(normal_guarded_while P active_guard (Seq set_active next_active) eq_refl _ s t S E).
intros x u w (Ax & Nx & Old & i & Small & Ix) G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(Bn:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
pose proof(small_signed_lt x _ _ _ _ _ Ix Nx ltac:(rewrite Bi;change(INT_MIN 64) with 9223372036854775808;lia) ltac:(rewrite Bn;change(INT_MIN 64) with 9223372036854775808;lia) G Nz) as Less;rewrite Bi,Bn in Less.
destruct(seq_done _ _ _ _ Step) as(z & Store & Inc).
destruct(byte_write_range active_address active_value (dec_clock x) z (base+n2w(i/8))%w (w2n base) 32
(active_byte_eval (dec_clock x) base i Ax Ix ltac:(change(dimword 64) with 18446744073709551616;lia))
ltac:(rewrite frame_slot_offset by lia;lia) Store) as(L & _ & W).
assert(Iz:has_word z(strlit "i")(n2w i)) by(unfold has_word;rewrite L;exact Ix).
rewrite evaluate_eqn in Inc;cbn [next_active evaluate_body] in Inc;rewrite(increment_eval z _ _ (n2w 1) Iz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _) in Inc;[injection Inc as <-|discriminate Inc].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Ax|].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Nx|].
split;[exact(eq_trans(W a Sep)Old)|exists(i+1);split;[lia|unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2 T))).
Qed.
End Qz7ee.

Module Qz7ef.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz6f2 Qz302 Qz37f.

Import Qz7c1 Qz7c2 Qz7c0.

Import Qz13 Qz1c Qz7ba Qz7bd Qz7cc.
Import Qz7ee Qz7cf Qz7dd Qz7ce Qz7c3 Qz7d2.
Definition combine_active:=discard "sha256_pair"[loc "tmp";loc "act";loc "out"].
Definition write_active:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq active_loop(Seq combine_active release_return)).
Definition active_tail:=Dec(strlit "act")One(increment(strlit "tmp")(n2w 32))
(Seq(dynamic_clear(loc "act")(panLang.Const(n2w 32)))write_active).
Lemma container_active_frame {F}(s t:state 64 F) tmp out n ret:code s=guest_table ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=256 ->w2n tmp+64<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(active_tail,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t tmp out.
Proof.
intros C Tmp O Nw Cap Fit Room E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Val & Body & ->);rewrite(increment_eval s _ _ (n2w 32) Tmp) in Val;injection Val as <-.
set(act:=(tmp+n2w 32)%w) in *;assert(Off:w2n act=w2n tmp+32) by(unfold act;apply frame_slot_offset;lia).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Ab:has_word b(strlit "act")act) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (dynamic_clear(loc "act")(panLang.Const(n2w 32))) _ _ _ _ eq_refl Body) as(u & Clear & Next).
destruct(dynamic_clear_range b u (loc "act")(panLang.Const(n2w 32)) act 32 C Ab eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear) as(Lu & _ & W0).
destruct(returned_decl _ _ _ _ _ _ _ Next) as(i & last & [= <-] & Runs & ->).
destruct(seq_return_after active_loop _ _ _ _ (fun x z v X=>byte_flow_sound active_loop eq_refl x z _ X) Runs) as(z & Loop & Rest).
lazymatch type of Loop with evaluate(_,?x)=_=>set(entry:=x) in * end.
assert(Ae:has_word entry(strlit "act")act) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Ab).
assert(Ne:has_word entry(strlit "n")(n2w n)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Oe:has_word entry(strlit "out")out) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Ie:has_word entry(strlit "i")(n2w 0)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(active_mask_range entry z act n Ae Ie Ne Cap ltac:(lia) Loop) as W1.
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite(checkpoint_slot_sound (strlit "out")active_loop eq_refl _ _ _ Loop Logic.I);exact Oe).
destruct(returning_sequence combine_active _ _ _ _ eq_refl Rest) as(y & Hash & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(v & Rel & R).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)) as Cz.
pose proof(sha_pair_call_frame z y (loc "tmp")(loc "act")(loc "out")out Cz Oz Room Hash) as W2.
intros a Old D;assert(S:w2n a+8<=w2n act) by lia.
change(memory last a=memory s a);rewrite(return_zero_state _ _ _ R);change(memory v a=memory s a).
rewrite(release_mark_memory y v (eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz) Rel),(W2 a D),(W1 a (or_introl S));exact(W0 a (or_introl S)).
Qed.
Definition container_chunks:=discard "merkleize_progressive"[loc "ch";loc "n";loc "tmp"].
Definition container_allocation:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 64)](Seq container_chunks active_tail).
Theorem progressive_container_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=256 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_pcontainer,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(hash_mark_binding s t container_allocation hp ret M H E) as(b & fin & Mb & Lb & Db & B & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(hash_allocate_binding b fin (strlit "tmp")(panLang.Const(n2w 64)) _ 64 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl B)
as(c & last & Mc & Lc & Mem & Hc & TempRoom & Limit & Body & End2).
assert(Tc:has_word c(strlit "tmp")hp) by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
assert(Oc:has_word c(strlit "out")out) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
destruct(returning_sequence container_chunks _ _ _ _ eq_refl Body) as(u & Chunks & Tail).
pose proof(w2n_lt(heap_next hp(n2w 64))) as Size.
pose proof(progressive_call_frame c u (loc "ch")(loc "n")(loc "tmp") _ hp n Mc Hc Limit Tc Nc ltac:(change(2^32) with 4294967296;lia) ltac:(lia) Chunks) as W.
pose proof(proj1(discard_done _ _ _ _ Chunks)) as L.
assert(Tu:has_word u(strlit "tmp")hp) by(unfold has_word;rewrite L;exact Tc).
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite L;exact Oc).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite L;exact Nc).
pose proof(container_active_frame u last hp out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Chunks)(proj1 Mc)) Tu Ou Nu Cap ltac:(lia) Room Tail) as Fm.
intros a Old D;rewrite End,End2,(Fm a Old D),(W a ltac:(lia) (or_introl Old)),Mem,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End Qz7ef.

Module Qz7f0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Definition request_read off:=panLang.Load One(increment(strlit "rq")(n2w off)).
Definition request_slot k:exp 64:=if k=?0 then loc "ch" else increment(strlit "ch")(n2w(32*k)).
Definition request_hash_row k width:=discard "htr_request_list"[panLang.Const(n2w k);request_read(16*k);
request_read(16*k+8);panLang.Const(n2w width);request_slot k].
Fixpoint request_hash_rows k widths tail:=match widths with []=>tail|w::ws=>Seq(request_hash_row k w)(request_hash_rows(k+1)ws tail) end.
Definition finish_requests:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 5);loc "out"].
Definition request_hash_program:=function_body guestFn_htr_requests.
Example request_hash_shape:request_hash_program=reserve_hash_record(strlit "ch")(Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)])
(request_hash_rows 0 request_strides(Seq finish_requests release_return)).
Proof. reflexivity. Qed.
Lemma request_stride_index k w:List.nth_error request_strides k=Some w ->N.of_nat k<5 /\0<w.
Proof. intros S;destruct k as[|[|[|[|[|k]]]]];try (destruct k;discriminate S);injection S as <-;vm_compute;auto. Qed.
Lemma request_slot_value {F}(s:state 64 F) k ch:has_word s(strlit "ch")ch ->
eval s(request_slot k)=Some(ValWord(ch+n2w(32*k))%w).
Proof. intro H;unfold request_slot;destruct(N.eqb_spec k 0) as[->|NZ];[change(32*0) with 0;rewrite(proj1 WORD_ADD_0);exact H|apply increment_eval;exact H]. Qed.
Lemma request_hash_row_frame {F}(s t:state 64 F) k width hp rq ch scratch:
List.nth_error request_strides k=Some width ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
has_word s(strlit "ch")ch ->has_word s(strlit "rq")rq ->w2n rq+80<=w2n ch ->w2n rq+80<=w2n hp ->
w2n ch+160<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(request_hash_row(N.of_nat k)width,s)=(None,t) ->
bounded_request_table(memory t)rq /\prior_hash_cell s t hp scratch (ch+n2w(32*N.of_nat k))%w.
Proof.
intros Width M H Hi Sc Low Ch R Slots Heap Fit Table Run.
destruct(request_stride_index k width Width) as(K & Pos);destruct(Table k width Width) as(n & Cell & Bound).
set(j:=N.of_nat k) in *;set(addr:=increment(strlit "rq")(n2w(16*j+8))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & _).
cbn [extra.OPT_MMAP] in Args;change(request_read(16*j+8)) with (panLang.Load One addr) in Args.
destruct(eval s(panLang.Const(n2w j))), (eval s(request_read(16*j))), (eval s(panLang.Load One addr)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(16*j+8)) R) Read) as Actual.
rewrite Cell in Actual;injection Actual as <-.
assert(Dest:w2n(ch+n2w(32*j))%w=w2n ch+32*j) by(apply frame_slot_offset;lia).
assert(Cap:n<=2^32) by(pose proof(N.div_le_upper_bound (2^32) width (2^32) ltac:(lia) ltac:(nia));lia).
pose proof(request_list_call_frame s t _ _ _ _ _ hp scratch (ch+n2w(32*j))%w n M H Hi Sc (request_slot_value s j ch Ch) Read Cap
ltac:(pose proof(w2n_lt rq);lia) ltac:(lia) Run) as Frame;split;[|exact Frame].
intros idx stride Sel;destruct(Table idx stride Sel) as(m & V & Small);destruct(request_stride_index idx stride Sel) as(Ix & _).
assert(A:w2n(rq+n2w(16*N.of_nat idx+8))%w=w2n rq+(16*N.of_nat idx+8)) by(apply frame_slot_offset;lia).
exists m;rewrite(Frame (rq+n2w(16*N.of_nat idx+8))%w ltac:(lia) ltac:(right;lia) ltac:(left;lia));auto.
Qed.
End Qz7f0.

Module Qz7f1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Definition request_digest_site p:=invokes_name(strlit "htr_request_list")p || invokes_name(strlit "htr_pcontainer")p.
Example request_digest_writers:forallb(excluded_entry request_digest_site Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_requests_frame {F}(s t:state 64 F) hp out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(finish_requests,s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "out")=Some(ValWord out)) in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pcontainer,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_container_frame en z hp out 5 rv M H Fit _ _ ltac:(lia) Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma request_rows_frame {F} root(start:state 64 F) rq ch out scratch a:
mapped start ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n ch ->w2n ch+160<=dimword 64 ->w2n out+32<=dimword 64 ->
w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall p st,reached root start p st ->request_digest_site p=true ->
allocated_through(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)) ->
forall ws k,(forall i width,List.nth_error ws i=Some width ->List.nth_error request_strides(k+i)%nat=Some width) ->
forall s t ret,has_word s(strlit "rq")rq ->has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->bounded_request_table(memory s)rq ->
reached root start(request_hash_rows(N.of_nat k)ws(Seq finish_requests release_return))s ->
evaluate(request_hash_rows(N.of_nat k)ws(Seq finish_requests release_return),s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Scratch Layout Fit Room Old Sep Outside Observe ws;induction ws as[|width ws IH];intros k Sel s t ret R Ch O Table At E.
- destruct(returning_sequence finish_requests _ _ _ _ eq_refl E) as(u & Hash & End);
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(z & Release & Done).
assert(Here:reached root start finish_requests s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl) as((hp & H & Low & Hi) & Sc).
pose proof(finish_requests_frame s u hp out(path_mapped _ _ _ _ M Here) H Hi O Room Hash a ltac:(lia) Outside) as W.
rewrite(return_zero_state _ _ _ Done);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ Hash)(path_code _ _ (proj1 M) _ _ Here)) Release);exact W.
- set(row:=request_hash_row(N.of_nat k)width).
destruct(returning_sequence row _ _ _ _ eq_refl E) as(u & Call & Tail).
assert(Here:reached root start row s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl) as((hp & H & Low & Hi) & Sc).
assert(Wid:List.nth_error request_strides k=Some width) by(pose proof(Sel 0%nat width eq_refl) as W;rewrite Nat.add_0_r in W;exact W).
destruct(request_hash_row_frame s u k width hp rq ch scratch Wid (path_mapped _ _ _ _ M Here) H Hi Sc Scratch Ch R Layout ltac:(lia) Fit Table Call) as(Tu & Frame).
pose proof(proj1(discard_done _ _ _ _ Call)) as L.
replace (N.of_nat k+1) with (N.of_nat(S k)) in Tail by lia.
assert(Next:reached root start(request_hash_rows(N.of_nat(S k))ws(Seq finish_requests release_return))u).
{ replace (N.of_nat(S k)) with(N.of_nat k+1) by lia;eapply reached_child;[exact At|apply seq_right_run;exact Call]. }
rewrite(IH (S k) ltac:(intros i w W;replace(S k+i)%nat with(k+S i)%nat by lia;apply Sel;exact W) u t ret
ltac:(unfold has_word;rewrite L;exact R) ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact O) Tu Next Tail).
apply(Frame a ltac:(lia) Sep);left;rewrite frame_slot_offset;destruct(request_stride_index k width Wid);lia.
Qed.
End Qz7f1.

Module Qz7f2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Import Qz7c1 Qz7c2 Qz7c0.
Import Qz7c3.
Import Qz7d5.
Lemma allocated_record_locals {F}(s t:state 64 F) key size tail hp bytes ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(reserve_hash_record key size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record key size tail)s tail b /\has_word b key hp /\(forall x w,key<>x ->strlit "mark"<>x ->has_word s x w ->has_word b x w) /\
w2n hp+bytes<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small Size E;set(p:=reserve_hash_record key size tail).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite(Size c) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w bytes) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w bytes))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- intros x w Ne1 Ne2 X;unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact X.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End Qz7f2.

Module Qz7f3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Theorem installed_requests_frame {F}(s t:state 64 F) hp rq out scratch ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "rq")rq ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(request_hash_program,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;rewrite request_hash_shape in E.
destruct(allocated_record_locals s t (strlit "ch") (Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)]) (request_hash_rows 0 request_strides(Seq finish_requests release_return)) hp 160 ret M H Hi ltac:(vm_compute;reflexivity)
ltac:(intro;reflexivity) E) as(b & fin & At & Ch & Vars & Fit & Mem & Tail & End).
rewrite <-request_hash_shape in At;intros a Old Sep Outside.
assert(Floor:allocated_through(N.max(w2n a+8)(w2n rq+80))(globals s)) by(exists hp;split;[exact H|lia]).
assert(Obs:forall p st,reached request_hash_program s p st ->request_digest_site p=true ->
allocated_through(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros p st Path Mark;split.
- refine(runtime_heap_floor request_hash_program s _ (proj1 M) _ request_digest_site request_digest_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_hash_program s q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
- destruct length_path_checks as(_ & Keys & _);rewrite(proj2(reached_keeps_key _ _ Keys request_hash_program s p st (proj1 M) eq_refl Path));exact Sc. }
rewrite End,(request_rows_frame request_hash_program s rq hp out scratch a M Scratch Layout Fit Room Old Sep Outside Obs request_strides 0%nat
ltac:(intros;assumption) b fin ret (Vars (strlit "rq") rq ltac:(discriminate) ltac:(discriminate) R) Ch (Vars (strlit "out") out ltac:(discriminate) ltac:(discriminate) O)
ltac:(rewrite Mem;exact Table) At Tail),Mem;reflexivity.
Qed.
End Qz7f3.

Module Qz7f4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Lemma requests_call_frame {F}(s t:state 64 F) src dest hp rq out scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s src=Some(ValWord rq) ->eval s dest=Some(ValWord out) ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(discard "htr_requests"[src;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite R,O in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_requests")=Some([(strlit "rq",One);(strlit "out",One)],(request_hash_program,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>refine(installed_requests_frame en z hp rq out scratch rv M H Hi _ _ Sc Scratch Layout Room Table Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma bounded_table_transport (m m':word 64->word_lab 64) rq:
bounded_request_table m rq ->(forall off,In off [8;24;40;56;72] ->m'(rq+n2w off)%w=m(rq+n2w off)%w) ->
bounded_request_table m' rq.
Proof.
intros T Cells k width W;destruct(T k width W) as(n & V & Bound);exists n;split;[|exact Bound];rewrite Cells;[exact V|].
destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate W);cbn;tauto.
Qed.
Lemma digest_keeps_request_table {F}(s t:state 64 F) hp scratch out rq:
bounded_request_table(memory s)rq ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->
(w2n rq+80<=w2n out \/w2n out+32<=w2n rq) ->prior_hash_cell s t hp scratch out ->bounded_request_table(memory t)rq.
Proof.
intros Table Low Hi Outside Frame;apply(bounded_table_transport _ _ _ Table);intros off Row.
assert(Span:off+8<=80) by(destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
assert(A:w2n(rq+n2w off)%w=w2n rq+off) by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
apply Frame;[lia|right;lia|destruct Outside;[left|right];lia].
Qed.
End Qz7f4.

Module Qz7f5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Definition input_field off:=panLang.Load One(increment(strlit "si")(n2w off)).
Definition hash_chunk off:=increment(strlit "ch")(n2w off).
Definition versioned_hashes_call:=discard "htr_plist_chunks"[input_field 8;input_field 16;input_field 16;hash_chunk 32].
Definition parent_root_copy:=discard "memcpy"[hash_chunk 64;input_field 24;panLang.Const(n2w 32)].
Definition decoded_requests_hash:=discard "htr_requests"[input_field 32;hash_chunk 96].
Definition after_payload_hash:=Seq versioned_hashes_call(Seq parent_root_copy(Seq decoded_requests_hash finish_payload_root)).
Definition payload_field_hash:=discard "htr_payload"[input_field 0;loc "ch"].
Definition full_request_hash:=function_body guestFn_htr_new_payload_request.
Example full_request_hash_shape:full_request_hash=reserve_hash_record(strlit "ch")(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])
(Seq payload_field_hash after_payload_hash).
Proof. reflexivity. Qed.
Lemma returned_field_value {F}(s:state 64 F) si off v w:
has_word s(strlit "si")si ->memory s(si+n2w off)%w=panSem.Word w ->eval s(input_field off)=Some v ->v=ValWord w.
Proof.
intros Si Mem Read;destruct(scalar_load_word _ _ _ Read) as(x & ->);
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off) Si) Read) as Cell;rewrite Mem in Cell;injection Cell as <-;reflexivity.
Qed.
Lemma versioned_hashes_frame {F}(s t:state 64 F) si ch hp scratch n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
w2n scratch+32<=dimword 64 ->w2n ch+128<=dimword 64 ->evaluate(versioned_hashes_call,s)=(None,t) ->
prior_hash_cell s t hp scratch (ch+n2w 32)%w.
Proof.
intros M H Hi Sc Si Ch Mem Cap Safe Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & b & ls & rt & rv & z & A & _).
cbn [extra.OPT_MMAP] in A;destruct(eval s(input_field 8)),(eval s(input_field 16)) as[val|] eqn:Read;try discriminate A.
rewrite(returned_field_value s si 16 val _ Si Mem Read) in Read.
exact(chunk_list_call_frame s t _ _ _ _ hp scratch _ n M H Hi Sc (increment_eval _ _ _ (n2w 32) Ch) Read Cap Safe ltac:(rewrite frame_slot_offset;lia) Run).
Qed.
Lemma request_field_hash_frame {F}(s t:state 64 F) si ch hp rq scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->memory s(si+n2w 32)%w=panSem.Word rq ->
w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->w2n ch+128<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(decoded_requests_hash,s)=(None,t) ->prior_hash_cell s t hp scratch (ch+n2w 96)%w.
Proof.
intros M H Hi Sc Si Ch Mem Safe Layout Fit Table Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & b & ls & rt & rv & z & A & _).
cbn [extra.OPT_MMAP] in A;destruct(eval s(input_field 32)) as[val|] eqn:Read;[|discriminate A].
rewrite(returned_field_value s si 32 val _ Si Mem Read) in Read.
exact(requests_call_frame s t _ _ hp rq _ scratch M H Hi Read (increment_eval _ _ _ (n2w 96) Ch) Sc Safe Layout ltac:(rewrite frame_slot_offset;lia) Table Run).
Qed.
End Qz7f5.

Module Qz7f6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Definition payload_hash_body:=function_body guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k (p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops (tail:prog 64):prog 64:=match ops with []=>tail|op::rest=>Seq(emit_field op)(emit_field_prefix rest tail) end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage /\
forallb(field_fits 608)payload_static_fields=true /\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_prefix_frame {F} root(start:state 64 F) ch width:
mapped start ->w2n ch+width<=dimword 64 ->
(forall p st,reached root start p st ->fixed_field_mark p=true ->allocated_through(w2n ch)(globals st)) ->
forall ops,forallb(field_fits width)ops=true ->forall tail(s t:state 64 F) ret,has_word s(strlit "ch")ch ->
reached root start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s t ret Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G & Next);
destruct(returning_sequence (emit_field op) _ _ _ _ ltac:(destruct op;reflexivity) E) as(b & Call & Tail).
assert(Site:reached root start(emit_field op)s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site (field_observed op)) as(hp & H & Floor & High).
assert(L:locals b=locals s) by(destruct op;exact(proj1(discard_done _ _ _ _ Call))).
destruct(IH Next tail b t ret ltac:(unfold has_word;rewrite L;exact Ch)
ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call]) Tail) as(u & Here & End & Lu & W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op (path_mapped _ _ _ _ M Site) H High ltac:(lia) Ch Fit Old G Call).
Qed.
Theorem payload_static_prefix {F}(start s t:state 64 F) ch ret:
mapped start ->allocated_through(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->
has_word s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->evaluate(payload_chunks_body,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start payload_extra_stage u /\evaluate(payload_extra_stage,u)=(Some(panSem.Return ret),t) /\
locals u=locals s /\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape & Fits & _);rewrite Shape in At,E.
refine(field_prefix_frame payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s t ret Ch At E).
intros p st Path Mark;refine(runtime_heap_floor payload_hash_body start _ (proj1 M) _ fixed_field_mark field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) payload_hash_body start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz7f6.

Module Qz7f7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c7 Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7c3 Qz7bc Qz7b7.
Import Qz7d2 Qz7d1 Qz7d0 Qz7cc Qz7dd.
Definition mix_bytes:=discard "mix_in_length"[loc "out";loc "n";loc "out"].
Lemma mix_digest_call {F}(s t:state 64 F) src len dst scratch out:code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->eval s dst=Some(ValWord out) ->
w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "mix_in_length"[src;len;dst],s)=(None,t) ->forall a,
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O in Args;destruct(eval s src),(eval s len);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_mix_in_length,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(mix_length_frame en z scratch out rv C Sc _ Fit Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition release_mix:=Seq release_payload_mark(Seq mix_bytes(panLang.Return(panLang.Const(n2w 0)))).
Theorem byte_list_hash_frame {F}(s t:state 64 F) hp out scratch n ret:mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_bytes_list,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E;destruct(packed_merge_frame s t (loc "limit_chunks")release_mix hp out n ret M H Fit O Nw Cap Room E)
as(u & fin & Mu & Ou & Nu & Su & W & Tail & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail) as(z & Rel & R2).
destruct(returning_sequence mix_bytes _ _ _ _ eq_refl R2) as(v & Mix & R).
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Rel));exact Ou).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_ & Entries & _);exact(eq_trans(run_keeps_key _ _ Entries (release_payload_mark,u)(proj1 Mu) eq_refl _ _ Rel)(eq_trans Su Sc)). }
pose proof(mix_digest_call z v (loc "out")(loc "n")(loc "out") scratch out (eq_trans(evaluate_code_invariant _ _ _ _ Rel)(proj1 Mu)) Sz Oz Safe Room Mix) as MixFrame.
intros a Old S D;rewrite End,(return_zero_state _ _ _ R);change(memory v a=memory s a);rewrite(MixFrame a S D),(release_mark_memory u z (proj1 Mu) Rel);exact(W a Old D).
Qed.
End Qz7f7.

Module Qz7f8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Definition payload_member off:=panLang.Load One(increment(strlit "pl")(n2w off)).
Definition extra_data_call:=discard "htr_bytes_list"[payload_member 16;payload_member 24;panLang.Const(n2w 1);hash_chunk 320].
Definition payload_tx_stage:=skip_fields 3 payload_extra_stage.
Definition payload_block_fields:=quote_fields(skip_fields 1 payload_extra_stage).
Example payload_extra_checked:payload_extra_stage=Seq extra_data_call(emit_field_prefix payload_block_fields payload_tx_stage) /\
forallb(field_fits 608)payload_block_fields=true /\List.length payload_block_fields=2%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition payload_dynamic_site p:=fixed_field_mark p || invokes_name(strlit "htr_bytes_list")p ||
invokes_name(strlit "htr_pbytes")p || invokes_name(strlit "htr_withdrawal")p || invokes_name(strlit "htr_plist_chunks")p ||
invokes_name(strlit "htr_pcontainer")p.
Example payload_dynamic_writers:forallb(excluded_entry payload_dynamic_site Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap_at {F}(start:state 64 F) low:mapped start ->allocated_through low(globals start) ->
forall p st,reached payload_hash_body start p st ->payload_dynamic_site p=true ->allocated_through low(globals st).
Proof.
intros M Floor p st Path Mark;refine(runtime_heap_floor payload_hash_body start _ (proj1 M) _ payload_dynamic_site payload_dynamic_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) payload_hash_body start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
Lemma extra_data_frame {F}(s t:state 64 F) hp ch pl n scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "pl")pl ->has_word s(strlit "ch")ch ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->evaluate(extra_data_call,s)=(None,t) ->prior_hash_cell s t hp scratch (ch+n2w 320)%w.
Proof.
intros M H Hi P Ch Len Cap Sc Safe Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(hash_chunk 320) with (increment(strlit "ch")(n2w 320)) in Args;rewrite(increment_eval _ _ _ (n2w 320) Ch) in Args;destruct(eval s(payload_member 16)),(eval s(payload_member 24)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 24) P) Read) as C;rewrite Len in C;injection C as <-;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_bytes_list")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit_chunks",One);(strlit "out",One)],(function_body guestFn_htr_bytes_list,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>refine(byte_list_hash_frame en z hp (ch+n2w 320)%w scratch n rv M H Hi _ _ Cap Sc Safe ltac:(rewrite frame_slot_offset;lia) Body) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem payload_extra_prefix {F}(start s t:state 64 F) ch pl scratch n ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->has_word s(strlit "ch")ch ->has_word s(strlit "pl")pl ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->
evaluate(payload_extra_stage,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start payload_tx_stage u /\evaluate(payload_tx_stage,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape & Good & _);rewrite Shape in At,E.
destruct(returning_sequence extra_data_call _ _ _ _ eq_refl E) as(z & Call & End).
assert(Here:reached payload_hash_body start extra_data_call s) by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(payload_heap_at start _ M Floor) as Obs;destruct(Obs _ _ Here eq_refl) as(hp & H & Low & Hi).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
pose proof(extra_data_frame s z hp ch pl n scratch (path_mapped _ _ _ _ M Here) H Hi P Ch Len Bound (eq_trans Key Sc) Safe Fit Call) as W.
pose proof(proj1(discard_done _ _ _ _ Call)) as L.
destruct(field_prefix_frame payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold payload_dynamic_site;rewrite Mark;reflexivity)
payload_block_fields Good payload_tx_stage z t ret ltac:(unfold has_word;rewrite L;exact Ch) ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call]) End)
as(u & Next & Body & Lu & Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia) Sep);left;rewrite frame_slot_offset;lia.
Qed.
End Qz7f8.

Module Qz7f9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Import Qz7f8.
Import Qz7da Qz7d9 Qz7b Qzc Qz10.
Inductive payload_list:=Transactions|Withdrawals.
Definition payload_count_name which:=match which with Transactions=>"ntx"|Withdrawals=>"nwd" end.
Definition payload_count_guard key:exp 64:=Cmp Less(loc "i")(loc key).
Definition tx_address:exp 64:=indexed_address(strlit "txs")(strlit "i")16.
Definition tx_len_addr:exp 64:=Op Add[loc "txs";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Definition payload_item_call which:=match which with
|Transactions=>discard "htr_pbytes"[panLang.Load One tx_address;panLang.Load One tx_len_addr;request_destination]
|Withdrawals=>discard "htr_withdrawal"[indexed_address(strlit "wd")(strlit "i")44;request_destination] end.
Definition payload_item which:=Seq(payload_item_call which)request_increment.
Definition payload_items_loop which:=While(payload_count_guard(payload_count_name which))(payload_item which).
Fixpoint find_count_loop key(p:prog 64):option(prog 64):=match p with
|While (Cmp Less _ (Var Local n)) _=>if bool_decide(n=strlit key) then Some p else None
|Dec _ _ _ q|DecCall _ _ _ _ q=>find_count_loop key q
|Seq l r=>match find_count_loop key l with Some q=>Some q|None=>find_count_loop key r end
|_=>None end.


Lemma payload_guard_bound {F}(s:state 64 F) key j n w:j<=n ->n<=2^32 ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit key)(n2w n) ->eval s (payload_count_guard key)=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn [payload_count_guard loc eval];rewrite I,N;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec (Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros [= <-] NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold signed_index in *;
change(INT_MIN 64) with 9223372036854775808 in *;change(2^32) with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia;lia.
Qed.
End Qz7f9.

Module Qz7fa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Import Qz7f8.
Import Qz7da Qz7d9 Qz7b Qzc Qz10.
Import Qz7f9 Qz7d8.
Definition prior_payload_cells {F}(s t:state 64 F)(roots scratch:word 64):=forall a,w2n a+8<=w2n roots ->
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory t a=memory s a.
Definition tx_length_cell (txs:word 64) j:=(txs+n2w(16*j+8))%w.
Definition tx_lengths (mem:word 64->word_lab 64) txs n:=forall j,j<n ->exists bytes,bytes<=2^32 /\mem(tx_length_cell txs j)=panSem.Word(n2w bytes).
Lemma tx_len_address {F}(s:state 64 F) txs j:has_word s(strlit "txs")txs ->has_word s(strlit "i")(n2w j) ->
eval s tx_len_addr=Some(ValWord(tx_length_cell txs j)).
Proof.
intros T I;cbn [tx_len_addr loc eval extra.OPT_MMAP];rewrite T,I;
change(Some(ValWord(txs+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(tx_length_cell txs j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold tx_length_cell;rewrite N.mul_comm;reflexivity.
Qed.
Lemma pbytes_call_frame {F}(s t:state 64 F) src len dest hp out n scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_pbytes"[src;len;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi O Nw Cap Sc Safe Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pbytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_bytes_frame en z hp scratch out n rv M H Hi _ _ Cap Sc Safe Fit Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma payload_item_frame {F} which(s t:state 64 F) roots hp scratch j n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n roots<=w2n hp ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w j) ->j<n ->w2n roots+32*n<=dimword 64 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
(which=Transactions ->exists txs,has_word s(strlit "txs")txs /\tx_lengths(memory s)txs n) ->
evaluate(payload_item_call which,s)=(None,t) ->prior_payload_cells s t roots scratch.
Proof.
intros M H Hi Base R I Less Room Sc Safe Tx Run;set(dest:=indexed_word roots(n2w j)32).
assert(D:w2n dest=w2n roots+32*j).
{ unfold dest,indexed_word;rewrite word_mul_n2w,frame_slot_offset by lia;lia. }
assert(De:eval s request_destination=Some(ValWord dest)) by(exact(indexed_eval _ _ _ _ _ _ R I)).
intros a Old Sep;destruct which.
- destruct(Tx eq_refl) as(txs & T & Lengths);destruct(Lengths j Less) as(bytes & Bound & Cell).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One tx_address)),(eval s(panLang.Load One tx_len_addr)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (tx_len_address s txs j T I) Read) as A;rewrite Cell in A;injection A as <-.
apply(pbytes_call_frame s t _ _ _ hp dest bytes scratch M H Hi De Read Bound Sc Safe ltac:(lia) Run a ltac:(lia) Sep);left;lia.
- apply(installed_record_call s t "htr_withdrawal" _ _ hp dest ltac:(left;reflexivity) M H Hi De ltac:(lia) Run a ltac:(lia));left;lia.
Qed.
End Qz7fa.

Module Qz7fb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Import Qz7f8.
Import Qz7da Qz7d9 Qz7b Qzc Qz10.
Import Qz7f9 Qz7d8.
Import Qz7fa.
Definition tx_loop_inputs {F} which(s:state 64 F) (roots scratch:word 64) n:=which=Transactions ->
exists txs,has_word s(strlit "txs")txs /\w2n scratch+32<=w2n txs /\w2n txs+16*n<=w2n roots /\tx_lengths(memory s)txs n.
Lemma tx_lengths_preserved {F}(s t:state 64 F) roots scratch n txs:
w2n scratch+32<=w2n txs ->w2n txs+16*n<=w2n roots ->tx_lengths(memory s)txs n ->
prior_payload_cells s t roots scratch ->tx_lengths(memory t)txs n.
Proof.
intros Low High Sizes Frame j Less;destruct(Sizes j Less) as(bytes & Cap & Cell).
assert(A:w2n(tx_length_cell txs j)=w2n txs+(16*j+8)) by(unfold tx_length_cell;apply frame_slot_offset;pose proof(w2n_lt roots);lia).
exists bytes;split;[exact Cap|rewrite(Frame (tx_length_cell txs j) ltac:(lia) ltac:(right;lia));exact Cell].
Qed.
Theorem payload_loop_preserves {F} which(s t:state 64 F) roots scratch n:
mapped s ->allocated_through(w2n roots)(globals s) ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->n<=2^32 ->w2n roots+32*n<=dimword 64 ->
has_word s(strlit "roots")roots ->has_word s(strlit(payload_count_name which))(n2w n) ->has_word s(strlit "i")(n2w 0) ->
tx_loop_inputs which s roots scratch n ->evaluate(payload_items_loop which,s)=(None,t) ->prior_payload_cells s t roots scratch.
Proof.
intros M Floor Sc Safe Cap Room R Nw I Tx Run;set(loop:=payload_items_loop which).
assert(Obs:forall st,reached loop s (payload_item_call which)st ->allocated_through(w2n roots)(globals st) /\
FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros st Path;split.
- refine(runtime_heap_floor loop s _ (proj1 M) _ payload_dynamic_site payload_dynamic_writers ltac:(destruct which;reflexivity)
ltac:(destruct which;reflexivity) Floor _ st Path ltac:(destruct which;reflexivity)).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) loop s q y (proj1 M) ltac:(destruct which;reflexivity) Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
- destruct length_path_checks as(_ & Entries & _);rewrite(proj2(reached_keeps_key _ _ Entries loop s _ _ (proj1 M) ltac:(destruct which;reflexivity) Path));exact Sc. }
assert(A:forall fuel st j,clock st=fuel ->reached loop s loop st ->j<=n ->
has_word st(strlit "roots")roots ->has_word st(strlit(payload_count_name which))(n2w n) ->has_word st(strlit "i")(n2w j) ->
tx_loop_inputs which st roots scratch n ->evaluate(loop,st)=(None,t) ->prior_payload_cells st t roots scratch).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st j <- Site Le Rs Ns Is Ts E.
set(g:=payload_count_guard(payload_count_name which));set(body:=payload_item which);
change(evaluate(While g body,st)=(None,t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st g) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On;[|injection E as <-;intros a Old Sep;reflexivity].
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound body ltac:(destruct which;reflexivity) _ _ _ Step) as Q;destruct r;try discriminate;contradiction.
- pose proof(payload_guard_bound st _ j n w Le Cap Is Ns G Nz) as Less.
destruct(seq_done _ _ _ _ Step) as(u & Call & Increment).
assert(Here:reached loop s(payload_item_call which)(dec_clock st)) by(eapply reached_child;[eapply reached_child;[exact Site|apply(while_body_run g body st w G Nz Time)]|apply seq_left_run]).
destruct(Obs _ Here) as((hp & H & Low & High) & Scratch).
pose proof(payload_item_frame which(dec_clock st)u roots hp scratch j n (path_mapped _ _ _ _ M Here) H High Low Rs Is Less Room Scratch Safe
ltac:(intro T;destruct(Ts T) as(ts & K & _ & _ & Sizes);exists ts;exact(conj K Sizes)) Call) as Frame.
destruct(assignment_state _ _ _ _ Increment) as(x & V & Z);assert(Fz:prior_payload_cells st z roots scratch) by(rewrite Z;exact Frame).
pose proof(nested_stride_sound(strlit "i")body 1 ltac:(destruct which;reflexivity) (dec_clock st)(n2w j) Is) as Inc.
pose proof(nested_stride_sound(strlit(payload_count_name which))body 0 ltac:(destruct which;reflexivity) (dec_clock st)(n2w n) Ns) as Count.
pose proof(nested_stride_sound(strlit "roots")body 0 ltac:(destruct which;reflexivity) (dec_clock st)roots Rs) as Roots.
rewrite Step,word_add_n2w in Inc;rewrite Step,(proj1 WORD_ADD_0) in Count,Roots.
assert(Tz:tx_loop_inputs which z roots scratch n).
{ intro T;destruct(Ts T) as(ts & K & Lo & Hi & Sizes);exists ts;split.
- pose proof(nested_stride_sound(strlit "txs")body 0 ltac:(destruct which;reflexivity) (dec_clock st)ts K) as B;rewrite Step,(proj1 WORD_ADD_0) in B;exact B.
- split;[exact Lo|split;[exact Hi|exact(tx_lengths_preserved st z roots scratch n ts Lo Hi Sizes Fz)]]. }
assert(Back:reached loop s loop z) by(eapply reached_child;[exact Site|apply(while_next_run g body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
pose proof(IH(clock z) ltac:(lia) z (j+1) eq_refl Back ltac:(lia) Roots Count Inc Tz E) as Tail.
intros a Old Sep;exact(eq_trans(Tail a Old Sep)(Fz a Old Sep)). }
exact(A(clock s)s 0 eq_refl (reached_root _ _) ltac:(lia) R Nw I Tx Run).
Qed.
End Qz7fb.

Module Qz7fc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz43c Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz19f Qz3fa.
Import alignment.
Import Qz7b8 Qz7b9.
Import Qz7ba Qz6f2 Qz302 Qz37f.
Import Qz7bd.
Import Qz7c1 Qz7c2 Qz7c0.
Import Qz7c3.
Lemma reached_payload_allocation {F}root(start s t:state 64 F) key e tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
reached root start(DecCall key One(strlit "alloc")[e]tail)s ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp(n2w n)) /\w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V At E;destruct(tail_binding_view _ _ _ _ _ root start s t ret At E) as(vs & pc & ls & sh & val & z & fin & Args & Look & _ & Call & _ & Here & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end;split;[exact Here|].
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma reached_payload_mark {F}root(start s t:state 64 F) key tail hp ret:
mapped s ->heap_ptr_at s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->evaluate(DecCall(key)One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory_globals b=memory_globals s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H At E;destruct(tail_binding_view _ _ _ _ _ root start s t ret At E) as(vs & pc & ls & sh & val & z & fin & Args & Look & _ & Call & _ & Here & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(mapped_preserved _ _ _ _ Call M) as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z)) in Call.
rewrite evaluate_eqn in Call;cbn [evaluate_body eval set_locals dec_clock set_clock globals] in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_) in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End Qz7fc.

Module Qz7fd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Import Qz7f8.
Import Qz7da Qz7d9 Qz7b Qzc Qz10.
Import Qz7f9 Qz7d8.
Import Qz7fa.
Import Qz7fb Qz7fc.
Definition roots_size key:exp 64:=Op Add[Panop Mul[loc key;panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Definition tx_after_loop:=match payload_tx_stage with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq _ q)))))=>q|_=>panLang.Skip end.
Definition tx_loop_stage:=Seq(payload_items_loop Transactions)tx_after_loop.
Definition tx_index_stage:=Dec(strlit "i")One(panLang.Const(n2w 0))tx_loop_stage.
Definition tx_allocate_stage:=DecCall(strlit "roots")One(strlit "alloc")[roots_size "ntx"]tx_index_stage.
Definition tx_mark_stage:=DecCall(strlit "m2")One(strlit "heap_mark")[]tx_allocate_stage.
Example installed_tx_stage:payload_tx_stage=Dec(strlit "txs")One(payload_member 32)(Dec(strlit "ntx")One(payload_member 40)tx_mark_stage).
Proof. reflexivity. Qed.
Lemma roots_size_value {F}(s:state 64 F) key n:has_word s(strlit key)(n2w n) ->eval s(roots_size key)=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn [roots_size loc eval extra.OPT_MMAP];rewrite N;
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma payload_member_read {F}(s:state 64 F) pl off w v:has_word s(strlit "pl")pl ->memory s(pl+n2w off)%w=panSem.Word w ->
eval s(payload_member off)=Some v ->v=ValWord w.
Proof. intros P M Read;destruct(scalar_load_word _ _ _ Read) as(x & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off) P) Read) as Cell;
rewrite M in Cell;injection Cell as <-;reflexivity. Qed.
Lemma tx_arrays_bound {F} root(start s t:state 64 F) pl txs n ret:
reached root start payload_tx_stage s ->has_word s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
evaluate(payload_tx_stage,s)=(Some(panSem.Return ret),t) ->
exists b fin,reached root start tx_mark_stage b /\evaluate(tx_mark_stage,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
memory_globals b=memory_globals s /\has_word b(strlit "txs")txs /\has_word b(strlit "ntx")(n2w n) /\
(forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->has_word s k w ->has_word b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;
destruct(declared_return_view _ _ _ _ root start s t ret Site E) as(v & z & Read & Here & Tail & End).
rewrite(payload_member_read s pl 32 txs v P Tx Read) in *.
set(c:=set_var(strlit "txs")(ValWord txs)s) in *.
assert(Pc:has_word c(strlit "pl")pl) by(apply bind_other;[discriminate|exact P]).
destruct(declared_return_view _ _ _ _ root start c z ret Here Tail) as(v2 & fin & Read2 & Inside & Body & End2);
rewrite(payload_member_read c pl 40 (n2w n) v2 Pc N Read2) in *.
eexists;exists fin;split;[exact Inside|];split;[exact Body|];split;[exact(eq_trans End End2)|];split;[reflexivity|].
split;[apply bind_other;[discriminate|apply bind_same]|];split;[apply bind_same|].
intros k w A B H;apply bind_other;[congruence|apply bind_other;congruence].
Qed.
End Qz7fd.

Module Qz7fe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Import Qz7f8.
Import Qz7da Qz7d9 Qz7b Qzc Qz10.
Import Qz7f9 Qz7d8.
Import Qz7fa.
Import Qz7fb Qz7fc.
Import Qz7fd.
Theorem payload_tx_iteration_frame {F}(start s t:state 64 F) hp scratch txs n ret:
mapped start ->reached payload_hash_body start tx_mark_stage s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n hp ->
has_word s(strlit "txs")txs ->has_word s(strlit "ntx")(n2w n) ->tx_lengths(memory s)txs n ->n<=2^32 ->
evaluate(tx_mark_stage,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body start tx_after_loop u /\evaluate(tx_after_loop,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
has_word u(strlit "roots")hp /\has_word u(strlit "ntx")(n2w n) /\has_word u(strlit "m2")hp /\w2n hp+32*n+32<=dimword 64 /\
(forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->has_word s k w ->has_word u k w) /\prior_payload_cells s u hp scratch.
Proof.
intros M Site H Hi Sc Safe Low Gap Tx Nw Sizes Cap E.
destruct(reached_payload_mark payload_hash_body start s t (strlit "m2") tx_allocate_stage hp ret (path_mapped _ _ _ _ M Site) H Site E)
as(b & z & At & Mb & Lb & Db & Alloc & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:has_word b(strlit "ntx")(n2w n)) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(reached_payload_allocation payload_hash_body start b z (strlit "roots")(roots_size "ntx")tx_index_stage (n*32+32) hp ret Mb Hb Hi
ltac:(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia) (roots_size_value b "ntx" n Nb) At Alloc)
as(c & z2 & AtC & Mc & Lc & Mem & Next & Room & Limit & Index & End2).
destruct(declared_return_view _ _ _ _ payload_hash_body start c z2 ret AtC Index) as(v & fin & Zero & Inside & Body & End3);injection Zero as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c) in *.
destruct(Qz8c.seq_return_after (payload_items_loop Transactions) tx_after_loop en fin ret (fun x y v X=>byte_flow_sound (payload_items_loop Transactions) eq_refl x y _ X) Body) as(u & Loop & Tail).
assert(Here:reached payload_hash_body start(payload_items_loop Transactions)en) by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Back:reached payload_hash_body start tx_after_loop u) by(eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]).
assert(R:has_word en(strlit "roots")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Mark:has_word en(strlit "m2")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;reflexivity).
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->has_word s k w ->has_word en k w).
{ intros k w Rk Mk Ik V;unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact V. }
assert(Ne:has_word en(strlit "ntx")(n2w n)) by(apply Kept;congruence || discriminate).
assert(Me:memory en=memory s) by(exact(eq_trans Mem(f_equal fst Db))).
assert(Floor:allocated_through(w2n hp)(globals en)) by(exists(heap_next hp(n2w(n*32+32)));split;[exact Next|lia]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
pose proof(w2n_lt(heap_next hp(n2w(n*32+32)))) as Dim.
assert(Frame:prior_payload_cells en u hp scratch).
{ destruct(N.eq_dec n 0) as[Empty|Pos].
- rewrite Empty in Ne;pose proof Loop as ZeroLoop;unfold payload_items_loop in ZeroLoop;rewrite evaluate_eqn in ZeroLoop;cbn [evaluate_body] in ZeroLoop.
assert(I0:has_word en(strlit "i")(n2w 0)) by apply bind_same.
cbn [payload_count_guard payload_count_name loc eval] in ZeroLoop;rewrite I0,Ne in ZeroLoop;
injection ZeroLoop as <-;intros a Old Sep;reflexivity.
- specialize(Low ltac:(lia));exact(payload_loop_preserves Transactions en u hp scratch n Mc Floor (eq_trans Key Sc) ltac:(lia) Cap ltac:(lia) R Ne (bind_same _ _ _)
ltac:(intros _;exists txs;split;[apply Kept;congruence || discriminate|rewrite Me;auto]) Loop). }
assert(Save:forall k w,k<>strlit "i" ->has_word en k w ->has_word u k w).
{ intros k w Diff V;assert(Check:nested_stride k(payload_items_loop Transactions)=Some 0).
{ cbn [payload_items_loop payload_item payload_item_call request_increment nested_stride break_free counter_effect];destruct(decide _);congruence || reflexivity. }
pose proof(nested_stride_sound k _ 0 Check en w V) as B;rewrite Loop,(proj1 WORD_ADD_0) in B;exact B. }
exists u,fin;split;[exact Back|];split;[exact Tail|];split;[exact(eq_trans End(eq_trans End2 End3))|].
split;[apply Save;[discriminate|exact R]|];split;[apply Save;[discriminate|exact Ne]|];split;[apply Save;[discriminate|exact Mark]|];split;[lia|].
split;[intros k w Kr Km Ki V;apply Save;[exact Ki|exact(Kept k w Kr Km Ki V)]|intros a Old Sep;rewrite(Frame a Old Sep),Me;reflexivity].
Qed.
End Qz7fe.

Module Qz7ff.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Import Qz7f8.
Import Qz7da Qz7d9 Qz7b Qzc Qz10.
Import Qz7f9 Qz7d8.
Import Qz7fa.
Import Qz7fb Qz7fc.
Import Qz7fd.
Import Qz7fe.
Definition hash_item_roots which:=discard "htr_plist_chunks"[loc "roots";loc(payload_count_name which);loc(payload_count_name which);
hash_chunk(match which with Transactions=>416|Withdrawals=>448 end)].
Definition release_item_roots:=discard "heap_release"[loc "m2"].
Definition withdraw_stage:=skip_fields 2 tx_after_loop.
Example installed_tx_finish:tx_after_loop=Seq(hash_item_roots Transactions)(Seq release_item_roots withdraw_stage).
Proof. reflexivity. Qed.
Lemma release_item_state {F}(s t:state 64 F) mark:code s=guest_table ->has_word s(strlit "m2")mark ->
evaluate(release_item_roots,s)=(None,t) ->memory t=memory s /\heap_ptr_at t mark.
Proof.
intros C Mark E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "m2")=Some(ValWord mark)) in Mark;rewrite Mark in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(u & Store & Ret).
rewrite(return_zero_state _ _ _ Ret);rewrite evaluate_eqn in Store;cbn [evaluate_body eval loc set_locals locals ZIP MAP List.map] in Store;rewrite FLOOKUP_FUPDATE_LIST in Store.
change(ALOOKUP (REVERSE [(strlit "m",ValWord mark)]) (strlit "m")) with (Some(ValWord mark)) in Store;cbn iota in Store.
destruct(is_valid_value _ _ _ _) in Store;[injection Store as <-|discriminate];split;[reflexivity|change(FLOOKUP(globals s |+(strlit "heap_ptr",ValWord mark))(strlit "heap_ptr")=Some(ValWord mark));rewrite FLOOKUP_UPDATE;reflexivity].
Qed.
Lemma payload_list_finish {F} which(start s t:state 64 F) ch scratch n mark ret tail:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start (Seq(hash_item_roots which)(Seq release_item_roots tail))s ->has_word s(strlit "ch")ch ->
has_word s(strlit "m2")mark ->has_word s(strlit(payload_count_name which))(n2w n) ->n<=2^32 ->
w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->
evaluate(Seq(hash_item_roots which)(Seq release_item_roots tail),s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\
heap_ptr_at u mark /\locals u=locals s /\prior_payload_cells s u ch scratch.
Proof.
intros M Floor Sc At Ch Mark Nw Cap Fit Safe E;
destruct(returning_sequence (hash_item_roots which) _ _ _ _ eq_refl E) as(b & Call & End).
destruct(returning_sequence release_item_roots _ _ _ _ eq_refl End) as(u & Rel & Body).
assert(Here:reached payload_hash_body start(hash_item_roots which)s) by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Next:reached payload_hash_body start tail u) by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Call]|apply seq_right_run;exact Rel]).
destruct(payload_heap_at start _ M Floor _ _ Here ltac:(destruct which;reflexivity)) as(hp & H & Low & Hi);destruct length_path_checks as(_ & Keys & _);
pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
set(off:=match which with Transactions=>416|Withdrawals=>448 end).
assert(O:off+32<=608) by(destruct which;vm_compute;discriminate || congruence).
assert(D:w2n(ch+n2w off)%w=w2n ch+off) by(apply frame_slot_offset;lia).
pose proof(chunk_list_call_frame s b (loc "roots")(loc(payload_count_name which))(loc(payload_count_name which))(hash_chunk off) hp scratch (ch+n2w off)%w n (path_mapped _ _ _ _ M Here) H Hi (eq_trans Key Sc) (increment_eval _ _ _ (n2w off) Ch) Nw Cap Safe ltac:(lia) Call) as W.
pose proof(proj1(discard_done _ _ _ _ Call)) as L;destruct(release_item_state b u mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)(path_code _ _ (proj1 M) _ _ Here)) ltac:(unfold has_word;rewrite L;exact Mark) Rel) as(Mem & Hp).
exists u;split;[exact Next|];split;[exact Body|];split;[exact Hp|];split;[exact(eq_trans(proj1(discard_done _ _ _ _ Rel))L)|].
intros a Old Sep;rewrite Mem;apply(W a ltac:(lia) Sep);left;lia.
Qed.
End Qz7ff.
