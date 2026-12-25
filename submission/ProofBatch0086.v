From Candidate Require Import ProofBatch0004 ProofBatch0000 ProofBatch0007 ProofBatch0002 ProofBatch0021 ProofBatch0036 ProofBatch0070 ProofBatch0011 ProofBatch0027 ProofBatch0024 ProofBatch0039 ProofBatch0040 ProofBatch0048 ProofBatch0043 ProofBatch0044 ProofBatch0041 ProofBatch0010 ProofBatch0085 ProofBatch0052 ProofBatch0034 ProofBatch0032 ProofBatch0063 ProofBatch0059 ProofBatch0029 ProofBatch0003 ProofBatch0023 ProofBatch0045 ProofBatch0014 ProofBatch0058 ProofBatch0042 ProofBatch0022 ProofBatch0001 ProofBatch0028 ProofBatch0038 ProofBatch0025 ProofBatch0066 ProofBatch0050 ProofBatch0053 ProofBatch0030 ProofBatch0071 ProofBatch0078 ProofBatch0054 ProofBatch0006 ProofBatch0013 ProofBatch0020 ProofBatch0051 ProofBatch0077 ProofBatch0012 ProofBatch0005 ProofBatch0068 ProofBatch0067 ProofBatch0073 ProofBatch0082 ProofBatch0069 ProofBatch0035 ProofBatch0056 ProofBatch0060 ProofBatch0072 ProofBatch0055 ProofBatch0074 ProofBatch0057 ProofBatch0076 ProofBatch0049 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0064 ProofBatch0062 ProofBatch0080 ProofBatch0037 ProofBatch0075 ProofBatch0083 ProofBatch0061 ProofBatch0009 ProofBatch0033 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1d80.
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
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qze3 Qz2ac Qz18 Qz4a6 Qz15cd Qz16e Qz55.
Definition validated_tail:=match after_sender_recovery with Seq _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qz1d80.

Module Qz1d81.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import Qz5 Qz3 Qz81 Qz17b Qz17a Qz378 Qz318 Qz61c Qz627 Qze1 Qz629 Qz6fe Qz64e Qzaa7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz649 Qz31f Qz873 Qz874 Qz31e Qz1.
Import Qz898 Qz647 Qz64a Qz62d Qz709 Qz159 Qz4f Qz18 Qz2ac Qz4a.
Import Qz1d7e Qz1d7f Qzcf0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition admission_field f:=f=transaction_reads \/ f=block_reads \/ f=transaction_code.
End Qz1d81.

Module Qz1d82.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qzfc Qz4a6.
Definition post_price_blob:=match after_check with Seq _ q=>q|_=>Skip end.
Definition post_price_account:=match post_price_blob with DecCall _ _ _ _ q=>q|_=>Skip end.




Import Qz8c Qze0 Qz4ff.
End Qz1d82.

Module Qz1d83.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz1d7e Qz121e Qz709 Qz898 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qze1 Qzc8d Qzab2 Qz15c9 Qz4ff Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7 Qz4a.
Import Qz1d7f Qz1d80 Qzcf0 Qz874 Qz873 Qz649 Qzf7 Qz64e Qz159 Qz1d81 Qzfc Qz4a6.
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition admission_read_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t rv,
reached admission_body en setter u ->admission_field field ->field_table_entry u field holder tab key ->
evaluate(setter,u)=(Some(panSem.Return rv),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End Qz1d83.

Module Qz1d84.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5d5 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz1d7e Qz121e Qz709 Qz898 Qz629 Qz600 Qz124e.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qze1 Qzc8d Qzab2 Qz15c9 Qz4ff Qz15d6.
Import Qz106c Qzfdd Qz697 Qz416 Qz414 Qz378 Qz13ae Qz1259 Qz419.
Import Qzbcc Qzd03 Qzfdb Qz1064 Qz1062 Qz630 Qzab1 Qz63 Qz3de Qzcfc Qzbce Qzcf1 Qz5f7 Qz4a.
Import Qz1d7f Qz1d80 Qzcf0 Qz873 Qz649 Qzf7 Qz64e Qz159 Qzfc Qz4a6.
Import Qz1d82 Qz16f Qz874 Qz1d81.
Import Qz1d83 Qzbb4.
Local Abbreviation lookup := (function_body guestFn_get_account).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition after_price_account:=match post_price_account with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition lookup_table_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t v,reached lookup en setter u ->
admission_field field ->field_table_entry u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),t) ->
memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End Qz1d84.

Module Qz1d85.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qzfc Qz4a6.
Import Qz783 Qz782 Qz77d Qz4a Qz1d7b Qz40 Qz1d7c Qz1623 Qzd76 Qz2ef Qz150.
Import Qz2e9 Qz77e.
Import Qz3de Qzcfc Qz1d7d Qz19c3 Qz1d7f Qz1d84 Qze7 Qz41a Qz2ac.
Lemma normally_returned_binding {F} k sh f args tail (s t:state 64 F):
evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,Qz81.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let ready:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args tail)s tail ready /\evaluate(tail,ready)=(None,last) /\t=leave_local s last k.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L;[|discriminate];destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Ent:Qz81.entry_call s f args b ls rt)by(exists vs;auto).
do 6 eexists;split;[exact Ent|split;[exact R|split;[eapply continuation_run;eassumption|split;[exact E|reflexivity]]]].
Qed.
End Qz1d85.

Module Qz1d86.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qzfc Qz4a6.
Import Qz783 Qz782 Qz77d Qz4a Qz1d7b Qz40 Qz1d7c Qz1623 Qzd76 Qz2ef Qz150.
Import Qz2e9 Qz77e.
Import Qz3de Qzcfc Qz1d7d Qz1d7f Qz1d84 Qze7 Qz41a Qz2ac.
Import Qz1d85 Qz19c3 Qz19c2 Qzdb9 Qz19c1 Qzf6 Qz4fa Qz777 Qz42 Qz4ff.
Lemma normal_choice_child {F} g x y(s t:state 64 F):
evaluate(If g x y,s)=(None,t) ->
(child_run(If g x y)s x s /\evaluate(x,s)=(None,t)) \/ (child_run(If g x y)s y s /\evaluate(y,s)=(None,t)).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g)as[[[w]| | ]|]eqn:E;try discriminate.
pose proof(branch_run g x y s w E)as Edge;destruct(negb _)in Edge|-*;auto.
Qed.
End Qz1d86.

Module Qz1d87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Ast.
Import Qz6b Qz1ac Qz69 Qz18 Qzd0 Qzf0 Qz4d.
Import Qz1d78.
Import Qz1d79 Qz392 Qz377 Qzfc Qz2e9 Qz1d86 Qze7 Qz1c6 Qzf7 Qz1c7.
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
End Qz1d87.

Module Qz1d88.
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

Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz378 Qz37e.
Import Qzc66 Qz376.
Import Qz192c Qzc69 Qz42.
Import Qz192d.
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
assert(Pre:Qz90.framed (set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)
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
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(mapped_preserved _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(returning_sequence blob_arm (Seq tagged_arm signature_fields) u t rv eq_refl Rest)as(v & Blob & R2).
destruct(blob_or_auth_header_cell u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia) Low Blob)as(h2 & P2 & O2 & G2 & E2).
assert(Tv:has_word v(strlit "tx")tx)by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(mapped_preserved _ u v _ Blob Mu)as Mv.
destruct(returning_sequence tagged_arm signature_fields v t rv eq_refl R2)as(z & Auth & Sign).
destruct(blob_or_auth_header_cell v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia) Low Auth)as(h3 & P3 & O3 & G3 & E3).
assert(Tz:has_word z(strlit "tx")tx)by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(signature_record_outside z t tx rv a ltac:(intros d R Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv)) Tz Sign)as(_ & E4).
now rewrite E4,E3,E2,E1.
Qed.
End Qz1d88.

Module Qz1d89.
Import Qz17a.
Import Qz2ac.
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
Import Qz383 Qz3b3.
Import Qzab Qz75 Qz2e9 Qz1bf Qz1c1 Qz74 Qzc3 Qz42.
Import alignment.
Import Qzc6c Qz1d87 Qz1d88 Qz192d Qz320 Qz3b8 Qz4f9 Qz1623.
Import Qz1d2c Qz1024 Qz1022 Qz37b.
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
destruct(S _ _ Name)as(val & V & Sh);destruct(Qzef.shaped_pair val Sh)as(x & y & ->).
assert(Read:exists w,eval s(RField i(Var Local key))=Some(ValWord w)).
{ destruct I as[->| ->];cbn[eval];rewrite V;[exists x|exists y];reflexivity. }
destruct Read as(w & W);destruct(stored_word s t _ _ _ _ (increment_eval _ _ _ _ T) W E)as(_ & _ & Keep).
split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros cell Lo Hi;apply Keep;intro Eq;subst cell;rewrite frame_slot_offset in Lo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_seq se {F} p q:Qz42.framed tx_key p=true ->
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
assert(Pre:Qz90.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low High;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Local Lemma prefix_bind se {F} key shape f args q:key<>tx_key ->@frame_call F f ->
@region_cells_frame F ((key,shape)::se) q ->@region_cells_frame F se(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T S Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Sh & Body & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:Qz90.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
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

Import Qz69.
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
End Qz1d89.

Module Qz1d8a.
Import Qz2ac.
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
Import Qz383 Qz3b3.
Import Qzab Qz75 Qz2e9 Qz1bf Qz1c1 Qz74 Qzc3 Qz42.
Import alignment.
Import Qzc6c Qz1d87 Qz1d88 Qz192d Qz320 Qz3b8 Qz4f9 Qz1623.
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
Local Lemma prefix_seq (lo:N) {F} p q:Qz42.framed tx_key p=true ->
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
assert(Pre:Qz90.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Local Lemma prefix_bind (lo:N) {F} key shape f args q:lo<=400 ->key<>tx_key ->@frame_call F f ->@record_prefix_frame lo F q ->
@record_prefix_frame lo F(DecCall key shape f args q).
Proof.
intros Small Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz90.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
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
End Qz1d8a.

Module Qz1d8b.
Import Qz63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Ast.
Import Qz6b Qz1ac Qz69 Qz18 Qzd0 Qzf0 Qz4d.
Import Qz1d78.
Import Qz1d79 Qz392 Qz377 Qzfc Qz2e9 Qz1d86 Qze7 Qz1c6 Qzf7 Qz1c7.
Import Qz1d87 Qz1d8a Qzc6c Qz376 Qz2ac Qz320 Qz3b3 Qz382 Qz378 Qz19a.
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
End Qz1d8b.

Module Qz1d8c.
Import Qz150.
Import Qz4a6.
Import alignment.
Import Qzd76 Qz4f9 Qz3b8.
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
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1d87 Qz1d8b Qz1d79 Qz69.
Import Qz64 Qz42 Qz1d86 Qz4a.
Definition slot_interval {F}(s:state 64 F) key (bounds:option(N*N)):=match bounds with
|None=>True|Some(lo,hi)=>exists w,has_word s key w /\lo<=w2n w<=hi end.
Definition interval_step key pre (p:prog 64) post:=forall F(s t:state 64 F),slot_interval s key pre ->
evaluate(p,s)=(None,t) ->slot_interval t key post.
Definition join_intervals (x y:option(N*N)):=match x,y with
|Some(l,h),Some(l',h')=>Some(N.min l l',N.max h h')|_,_=>None end.
Lemma interval_join {F}(s:state 64 F) key x y:
slot_interval s key x \/slot_interval s key y ->slot_interval s key(join_intervals x y).
Proof. destruct x as[[l h]|],y as[[m n]|];cbn;auto;intros[(w & K & B)|(w & K & B)];exists w;split;[exact K|lia|exact K|lia]. Qed.
Lemma interval_frame key pre p:Qz42.framed key p=true ->interval_step key pre p pre.
Proof. intros Check F s t B Run;destruct pre as[[lo hi]|];[|exact Logic.I].
destruct B as(w & K & H);exists w;split;[unfold has_word;rewrite(Qz42.framed_sound _ _ Check _ _ _ Run Logic.I);exact K|exact H]. Qed.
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
End Qz1d8c.

Module Qz1d8d.
Import Qzc3 Qz4a.
Import Qzc16 Qz1d89.
Import Qz1d8c.
Import Qz150.
Import Qz4a6.
Import alignment.
Import Qzd76 Qz4f9 Qz3b8.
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
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1d87 Qz1d8b Qz1d79 Qz69.
Import Qz6c Qz1d86 Qz64 Qz1c.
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
lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(Qz42.framed_sound (strlit "top") q eq_refl _ _ _ Rest Logic.I)as Frame end.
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
apply andb_true_iff in B as(_ & All);rewrite forallb_forall in All;rewrite(IH Check name InName);exact(Qz42.framed_sound name a (All name InName) _ _ _ Step Logic.I).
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
Local Lemma top_seq p q:Qz42.framed(strlit "p")p=true ->Qz42.framed(strlit "len")p=true ->top_at q ->top_at(Seq p q).
Proof.
intros PP LL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(p,s)=(None,?u),Tail:caller_path _ _ _ q ?u|-_=>
apply(Next F u b addr len (mapped_preserved _ _ _ _ Run M));[unfold has_word;rewrite(Qz42.framed_sound _ _ PP _ _ _ Run Logic.I);exact P|unfold has_word;rewrite(Qz42.framed_sound _ _ LL _ _ _ Run Logic.I);exact L|exact Pos|exact End|exact Tail] end.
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
End Qz1d8d.

Module Qz1d8e.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1019 Qz14b1 Qz1218 Qzc14 Qz1011 Qz1010 Qz101e Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d6e Qze0 Qz144e Qz1d8d Qz173 Qz31e Qz1715.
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
End Qz1d8e.

Module Qz1d8f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1019 Qz14b1 Qz1218 Qzc14 Qz1011 Qz1010 Qz101e Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d6e Qze0 Qz144e Qz1d8d Qz173 Qz31e Qz1715.

Import Qz1d8e Qz40 Qz1c Qz19d2 Qz493 Qz2d2 Qz1262 Qz3 Qz18 Qz2ac Qz5 Qz4a Qz54 Qz1bdf Qz1be0 Qz662 Qz670.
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

Import Qz319 Qz1646 Qz2db Qz2f2 Qz318 Qz3ae Qz7c1 Qz5be Qz3ac Qz3ab Qz333 Qz332.
Definition marked_selection(p:prog 64):=check_marks [] p &&writes_other_heap p &&excludes_site mem_init_mark after_memory_init p.
Example selection_floors:marked_selection recovered_test=true /\marked_selection valid_authority_body=true /\
forallb(excluded_entry calls_setter writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem selection_recovers_key {F}(s t:state 64 F)key:
mapped s ->has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,t) ->
has_word t(strlit "authority")key ->key<>n2w 0 ->
exists ls z,lreach selection_test s capture_authority s /\
Qz81.entry_call s(strlit "recover_authority")[auth_arg]recovery_body ls One /\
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

Import Qz31b Qz1e Qz609 Qz332 Qz454 Qz197 Qz2f2 Qz318 Qz150a Qz8b8 Qze3 Qz4f Qz159.
Definition rec_binding(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")|_=>false end.
Example recovery_caller_sources:
forallb(excluded_entry rec_binding writer_family)(functions guestAst)=true /\
forallb(excluded_entry rec_binding init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem setter_recovery_history {F}(start head u:state 64 F) q args key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start authorizations_loop head ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before ls z,lreach authorizations_loop head capture_authority before /\
Qz81.entry_call before(strlit "recover_authority")[auth_arg]recovery_body ls One /\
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
End Qz1d8f.

Module Qz1d90.
Import Qz8b7.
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
Import Qz19d2 Qz1d1c Qz6a4 Qzc08 Qzc09 Qzd5b Qzc06 Qz670 Qz5ad Qz159 Qz4f Qz4a.
Open Scope N_scope.

Import Qz1be0 Qz1bdf Qz3 Qz1 Qz81 Qzd5f Qz18 Qz1e Qze1 Qz2ac Qz662.

Import Qz1d74 Qz663 Qz1d1d.


Import Qz1d75 Qz1d76 Qz1d6e Qz1d77 Qz1d8e Qz1d8f Qz1d52 Qz1d6c Qz1483 Qz1010 Qz14b1 Qz1218 Qzfcf Qz101e Qz649 Qz31e Qze3 Qz60c Qz8d6 Qz473.
Definition auth_while(p:prog 64):=match p with While _ _=>true|_=>false end.
Example direct_loop_checks:inside_mark auth_while calls_setter after_set_for=true /\
List.filter auth_while(subs after_set_for)=[authorizations_loop].
Proof. vm_compute;split;reflexivity. Qed.




Import Qzed2 Qz10e4.
Theorem direct_setter_peer_end {F}(start gate:state 64 F)site xs written second:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_set_for gate ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
calls_here site(strlit "htab_set")xs ->
forall u body ls rt out t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz81.entry_call u(strlit "htab_set")xs body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->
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
End Qz1d90.

Module Qz1d91.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzfbb Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefe Qz64c Qze97 Qz16fc Qz55 Qz54 Qz123d Qz5 Qz81 Qze98 Qze96 Qze1.
Import lemmas.
Import Qz17cc Qzf0d Qzd60 Qzc0c Qz184 Qz6a5 Qz8c5 Qzd65 Qz1542 Qze05 Qz48e Qz48f Qz1218.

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


Import Qz1483 Qz1010 Qz2ac Qze3 Qz31e.
Definition reached_code_catalog {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz81.entry_call u(strlit "get_code")xs b ls rt ->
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
End Qz1d91.

Module Qz1d92.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzfbb Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefe Qz64c Qze97 Qz16fc Qz55 Qz54 Qz123d Qz5 Qz81 Qze98 Qze96 Qze1.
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
End Qz1d92.

Module Qz1d93.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz144d Qzc5b Qzcb8 Qz144c Qze0 Qzfc Qz2e9 Qz55 Qz1010 Qz1011 Qz101e Qz31e Qz81.
Open Scope N_scope.
Import Qz32a.

Import Qz31f Qz18b6.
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
apply Parents;apply(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ Before).
exact(marked_lexical_edge _ _ _ _ _ Edge On).
Qed.
End Qz1d93.

Module Qz1d94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz1d93 Qze6 Qzbf1 Qz2ef Qz32a.
Definition address_key(create:bool):=if create then strlit "ct" else strlit "sender".
Definition address_fn(create:bool):=if create then strlit "compute_contract_address" else strlit "recover_sender_with_chain_id".










Definition address_mark create(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=address_fn create)|_=>false end.




Local Lemma singleton_parent {F} mark root(s:state 64 F) q u parent:
mark root=false ->collect_sites(immediate_mark mark)root=[parent] ->
lreach root s q u ->mark q=true ->exists v,lreach root s parent v /\lchild parent v q u.
Proof.
intros Off Only At Seen.
destruct(lexical_parent mark(fun p=>true)root s q u Off ltac:(rewrite Only;reflexivity) At Seen)as(p & v & Before & E & _).
pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ Before(marked_lexical_edge _ _ _ _ _ E Seen))as Member.
rewrite Only in Member;destruct Member as[<-|[]];eauto.
Qed.
End Qz1d94.

Module Qz1d95.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1019 Qz14b1 Qz1218 Qzc14 Qz1011 Qz1010 Qz101e Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d6e Qze0 Qz144e Qz1d8d Qz173 Qz31e Qz1715.

Import Qz1d8e Qz40 Qz1c Qz19d2 Qz493 Qz2d2 Qz1262 Qz3 Qz18 Qz2ac Qz5 Qz4a Qz54 Qz1bdf Qz1be0 Qz662 Qz670.
Import SourceSemantics Parameters.
Import Qz330 Qz1d8f Qz1d52 Qz1d94 Qz31f Qz32a Qz18b6 Qz1d93.
Definition warm_name_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Definition warm_sequence(p:prog 64):=match p with Seq a _=>warm_name_site a|_=>false end.
Definition warm_test(p:prog 64):=match p with If _ a _=>warm_sequence a|_=>false end.






Import Qz150a Qze3 Qz1e Qz159 Qz4f Qz123d Qz19a9.
End Qz1d95.

Module Qz1d96.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Keep both local tables, including their relocated arrays, across warming. *)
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
End Qz1d96.

Module Qz1d97.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qzaa3 Qz382 Qz4a2 Qzdbf Qz31f Qz44a Qz18.
Import Qze3a Qz873 Qze39 Qz54 Qz327.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>warm_set_site a|_=>false end.
Definition warm_named(f:funname):=bool_decide(f=strlit "warm_address").
Definition warm_bound(p:prog 64):=match p with DecCall _ _ f _ _=>warm_named f|_=>false end.
Local Abbreviation warm_body:=(function_body guestFn_warm_address).
Example warm_entry_origins:sole_parent warm_set_site warm_body /\origins_checked warm_body_mark no_origin warm_named /\
forallb(excluded_entry warm_bound(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1d97.

Module Qz1d98.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d95 Qz1d72 Qz1d96 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz1d97 Qze3a Qz32b Qz31f Qz32a Qz17a Qz873 Qz8c Qze98 Qze96 Qz1d4a Qz1270 Qz123d Qz874 Qze97 Qz150a.
Definition warm_registration {F}(en:state 64 F):=forall site u xs b ls rt,
reached deleg_body en site u ->calls_here site(strlit "warm_address")xs ->
Qz81.entry_call u(strlit "warm_address")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists hp child warm,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\gas_cell e child 168=Word(table_address warm) /\
reusable_instance_ready e hp warm /\
(forall gate written second a d,lreach deleg_body en after_set_for gate ->lreach after_set_for gate site u ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
forall row,List.In row [auth_row written a;auth_row second d] ->apart_from(instance_segments row)warm).

(* The guest uses this operand only at the first statement of warm_address. *)
Definition warm_operand(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ev")&&bool_decide(off=n2w 168)
|_=>false end.
Example warm_setter_parent:sole_parent warm_operand(function_body guestFn_warm_address).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem registered_warm_setter {F}(start en st:state 64 F)site key value b ls rt:
mapped start ->reached Qz1e.entry_call start deleg_body en ->warm_registration en ->
reached deleg_body en site st ->calls_here site(strlit "htab_set")[gas_load(strlit "ev")168;key;value] ->
Qz81.entry_call st(strlit "htab_set")[gas_load(strlit "ev")168;key;value]b ls rt ->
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

Import Qz1d68 Qz1542 Qzf0d Qz8c5 Qz6a5 Qz184 Qzd65.
End Qz1d98.

Module Qz1d99.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.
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
forallb(excluded_entry alloc_binding Qz3ad.writer_family)(functions guestAst)=true.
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


Import Qz100c Qz123d Qz17a.
Theorem recovery_copy_older_word {F}(en u:state 64 F) q xs b ls rt cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en q u ->calls_here q(strlit "memcpy")xs ->
Qz81.entry_call u(strlit "memcpy")xs b ls rt ->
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
End Qz1d99.

Module Qz1d9a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.
Import Qz44d Qz608 Qz1e Qz453 Qz44f Qz23 Qz44e Qz41a Qz3ae Qz7c1.
Definition authorization_observer(p:prog 64):=match p with
|Call _ f _=>bool_decide(f=strlit "keccak256")
|DecCall k _ f _ _=>bool_decide(f=strlit "keccak256")||(bool_decide(k=strlit "written")&&bool_decide(f=strlit "htab_new"))
|_=>false end.
Lemma authorization_early_exclusion:forallb(excluded_entry authorization_observer early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_writer_exclusion:forallb(excluded_entry authorization_observer Qz332.writer_family)(functions guestAst)=true.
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
authorization_observer p=true ->reached Qz1e.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u) /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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

Import Qz1d99 Qz123d Qz697 Qz416 Qz414 Qz378 Qz473 Qz491 Qz48f Qz48e Qzab3.
Definition recovery_hash_out(xs:list(exp 64)):=match nth_error xs 2 with
|Some(Var Local k)=>bool_decide(k=strlit "h")|_=>false end.
Example recovery_hash_output_check:forallb recovery_hash_out(allcalls(strlit "keccak256")recovery_body)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_hash_older_word {F}(start en u t:state 64 F) q xs b ls rt out cell:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->
lreach recovery_body en q u ->calls_here q(strlit "keccak256")xs ->
Qz81.entry_call u(strlit "keccak256")xs b ls rt ->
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
exact(evm_safe_callee_sound 6 _ Qzab3.hash_avoids_evm_error _ _ _ _ Look (set_locals ls(dec_clock u)) t err C Run). }
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 2%nat _ _ C Entry k_decls eq_refl Third)as(w & -> & Ew & W).
change(has_word u(strlit "h")w)in Ew;change(has_word u(strlit "h")dst)in D.
unfold has_word in D,Ew;rewrite D in Ew;injection Ew as <-.
destruct(Qz1bc7.entry3 u _ _ _ _ _ _ _ _ _ _ C k_decls Av Entry)as(ptr & nw & hash & _ & _ & Loc).
set(e:=set_locals ls(dec_clock u))in *.
assert(Nw:has_word e(strlit "n")(n2w(w2n nw)))by(unfold e;rewrite n2w_w2n,Loc;reflexivity).
change(w2n dst+32<=w2n heap_limit)in Cap.
refine(word_keccak256_preserves_frame e t sponge_state_address sponge_pad_address dst (w2n nw) rv C St Pad W Nw
(w2n_lt _) Al Ap ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to cell(memory u cell)) _ eq_refl).
unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros x Cell Over;change(x=cell)in Cell;subst x;lia.
Qed.
End Qz1d9a.

Module Qz1d9b.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz318 Qze7a Qz32a Qz5 Qz3 Qz1 Qz1e Qz81 Qz1024 Qz120d Qz1211 Qz1212 Qz122c Qz18 Qz2ac Qze3 Qz31e Qz1218 Qz1238 Qz1a9f Qz2ab Qz1010 Qz1203 Qzde Qz4f Qze1.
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

Example product_division_route:route_root_ok product_body div_route dv_call Qz2ab.scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem product_division_lengths {F}(start en s:state 64 F) p xs:
mapped start ->reached Qz1e.entry_call start product_body en ->okG scratchStart statT en ->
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
End Qz1d9b.

Module Qz1d9c.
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
Import Qz1d9b Qz1217 Qz1218 Qz2ab Qz1238 Qz1 Qz5 Qz3 Qz81 Qz1024 Qz120d Qzc8d Qze7a Qz1216 Qz1023 Qz1211.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma division_word_stores {F}(s u:state 64 F) bd ls rt de dv dst v mm n:
code s=guest_table ->okG scratchStart statT s ->has_word s(strlit "mm")mm ->has_word s(strlit "n")n ->
1<=w2n n<=8 ->w2n n<=w2n mm ->w2n mm<=16 ->
(forall x span a,In(x,span)[(local_arg "q",128);(local_arg "r",64)] ->eval s x=Some(ValWord a) ->w2n a+span<=scratchStart) ->
Qz81.entry_call s(strlit "divmnu")division_args bd ls rt ->
reached bd(set_locals ls(dec_clock s))(Store de dv)u ->ev_offset de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=scratchStart.
Proof.
intros Cs G Hmm Hn N18 Nm M16 Rooms En Rs K D V.
pose proof(entry_sok _ _ _ _ _ _ Cs En) as So.
destruct En as(vs & Args & L & Cl).
unfold division_args in Args;cbn [List.map Qz2ab.local_arg extra.OPT_MMAP eval] in Args.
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
End Qz1d9c.

Module Qz1d9d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1210 Qz120f Qz120d Qz1024 Qz5bd Qz625 Qz1e Qz204 Qz8 Qz450 Qz4 Qz318 Qz44a Qz81 Qze1 Qz31e Qz5 Qz3 Qz18 Qz2ac Qz4f Qz23.
Open Scope N_scope.
Local Opaque evaluate.
Definition product_site (p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_mulmod")|_=>false end.
Example product_after_setup:forallb(excluded_entry product_site fork_startup)(functions guestAst)=true /\
init_spine product_site fork_startup 14 main_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem product_site_static_rooms input ctxt s0 k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0)p s ->product_site p=true ->
okG scratchStart statT s.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qz450.declaration_base _ _ _ D).
pose proof(declared_precompile_rooms _ _ D)as Init.
destruct(reach_first _ _ _ _ Site)as[(<- & <-)|(body & main & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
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
End Qz1d9d.

Module Qz1d9e.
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
Import Qz173 Qz1d9b Qz1d9c Qz1d9d Qz1024 Qz1211 Qz1212 Qz2ab Qz1238 Qz1adb Qz120d Qz318 Qz1e Qz31e Qz81 Qze1 Qze3 Qz18 Qz2ac Qz5 Qz3 Qz1 Qz622 Qz17a Qzfc0 Qze7a Qze7f Qz12a6 Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate guest_table fcheck.
Theorem product_writes {F}(start en:state 64 F) addr:
mapped start ->reached Qz1e.entry_call start product_body en ->okG scratchStart statT en ->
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
reached Qz1e.entry_call start p st ->calls_here p(strlit "u256_mulmod")xs ->
Qz81.entry_call st(strlit "u256_mulmod")xs b ls rt ->scratchStart<=w2n addr ->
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
End Qz1d9e.

Module Qz1d9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qze1 Qz1adb Qze3 Qz31e Qz5 Qz3 Qz1 Qz1024 Qz1211 Qz1212 Qz1bc1 Qz1207 Qz318 Qze7a Qz81 Qz17a Qz1230 Qz123d Qz1203 Qz1010 Qz4a.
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
reached curve_body en p s ->calls_here p(strlit "u256_mulmod")xs ->Qz81.entry_call s(strlit "u256_mulmod")xs b ls rt ->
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
End Qz1d9f.

Module Qz1da0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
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
Qz81.entry_call s(strlit "rlp_list_header_len")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
exists n,1<=n<=9 /\val=ValWord(n2w n).
Proof.
intros C E Run;pose proof(Qz11f7.entry_sok s _ xs b ls rt C E)as Sh.
destruct(Sh(strlit "payload_len")One ltac:(vm_compute;reflexivity))as(v & Lv & Sv).
destruct(shape_word _ Sv)as[len ->].
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
pose proof E as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(list_length_range (set_locals ls(dec_clock s)) z len val C Lv Run).
Qed.
Theorem initialized_authority_byte input ctxt s0 k en u de dv dst addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start ra_body en ->lreach ra_body en(StoreByte de dv)u ->
eval u de=Some(ValWord dst) ->scratchStart<=w2n addr ->addr<>byte_align dst.
Proof.
intros D start Origin L Dest High.
assert(C:code en=guest_table)by exact(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
pose proof(lreach_sub _ _ _ _ L)as Full.
pose proof(Qz1010.lr0 ra_body en)as P.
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
lazymatch type of L with lreach ?rest _ _ _=>pose proof(Qz1010.lr0 rest sbuf)as P end.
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
End Qz1da0.

Module Qz1da1.
Import alist.
Import Qz1024 Qzef.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qze7 Qz1 Qz5 Qz3 Qz392 Qz38e Qz38d Qz389 Qz388 Qz64 Qz101e Qz1011.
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
End Qz1da1.

Module Qz1da2.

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
Import Qz1da0 Qz1bcc Qz31e Qz1bcd Qz1da1 Qz1010 Qz101e Qze7 Qz392 Qz38e Qz1 Qzfbb Qz4a Qz126b Qz1011 Qz5 Qz3 Qz2ac Qz18 Qz1203 Qz1230 Qz1bc7.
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
pose proof(Qz1010.lr0 ra_body en)as P.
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
End Qz1da2.

Module Qz1da3.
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
Import Qz1da2 Qz1da0 Qz1da1 Qz1bcd Qz1bcc Qz31e Qz1010 Qz101e Qz1 Qzfbb Qz4a Qz126b Qz1011 Qz5 Qz3 Qz1230 Qz1bc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition alloc_ceiling {F}(en:state 64 F):=forall y sh xs tl s,
lreach ra_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.

Ltac to_address C HA R Here P buf p off B Pc Fit Offset OffBound :=
lazymatch type of R with lreach ra_body ?en _ _=>pose proof(Qz1010.lr0 ra_body en)as P end;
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
lazymatch type of R with lreach ?root ?e _ _=>pose proof(Qz1010.lr0 root e)as Loc end.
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
End Qz1da3.

Module Qz1da4.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d9e Qz1d9f Qz1da2 Qz1da3 Qz1e Qz12a6 Qz5 Qz3 Qz81 Qze1 Qze3 Qz31e Qz4f Qz1010 Qz1bcd Qz1bcc Qz1011 Qz101e Qz1 Qze7f Qz123d Qz17a Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem recovery_point_output {F}(en st:state 64 F) q xs b ls rt:
code en=guest_table ->alloc_ceiling en ->lreach ra_body en q st ->
calls_here q(strlit "secp256k1_recover")xs ->Qz81.entry_call st(strlit "secp256k1_recover")xs b ls rt ->
b=curve_body /\exists out,has_word(set_locals ls(dec_clock st))(strlit "out")out /\w2n out+64<=scratchStart.
Proof.
intros C HA R Here Entry;pose proof(lreach_code _ _ _ _ C R)as Cs.
pose proof(Qz1010.lr0 ra_body en)as P.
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
reached Qz1e.entry_call start ra_body en ->code en=guest_table ->alloc_ceiling en ->
lreach ra_body en p st ->calls_here p(strlit "secp256k1_recover")xs ->
Qz81.entry_call st(strlit "secp256k1_recover")xs b ls rt ->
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
End Qz1da4.

Module Qz1da5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz173 Qze7 Qz38c Qz5 Qz3 Qz1 Qz1bd1 Qz622 Qz17a Qz1218 Qz1bcc Qz1bcd Qz1010 Qz11fb Qz126b Qz31e Qz81 Qz101e Qz1011 Qzfbb Qz18 Qz1bd7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma scalar_store {F}(en st:state 64 F) out de dv d:
code en=guest_table ->has_word en(strlit "out")out ->lreach scalar_bytes en(StoreByte de dv)st ->
eval st de=Some(ValWord d) ->w2n out+32<=dimword 64 ->w2n d<w2n out+32.
Proof.
intros C O L Dest Fit.
assert(Os:has_word st(strlit "out")out)by(unfold has_word;rewrite(lreach_lkeep(strlit "out")scalar_bytes en _ _ eq_refl L);exact O).
pose proof(Qz1010.lr0 scalar_bytes en)as P.
unfold scalar_bytes,function_body in L;cbn[guestFn_u256_to_be_min body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b & ls & rt & val & z & Entry & Run & _ & P1 & R1)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(u256_byte_length_bound (set_locals ls(dec_clock en)) z val C Run)as(n & -> & Small).
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[[Bad _]|(i0 & _ & P2 & R2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ P2 R2)as[[Bad _]|[Left|(w & _ & _ & Right)]];[discriminate Bad| |].
2:{ pose proof(Qz1218.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_while_inv _ _ _ _ _ Left)as(head & Wi & [[Bad _]|(g & G & Nz & _ & Body)]);[discriminate Bad|].
assert(Ln:has_word head(strlit "len")n).
{ unfold has_word;rewrite(witer_keeps _ scalar_iteration _ _ (strlit "len") eq_refl Wi);rewrite setv_other by discriminate;apply cont_here. }
cbn[eval]in G;rewrite Ln in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[idx]| |]|]eqn:I in G;try discriminate G.
injection G as <-;cbn[asm.word_cmp]in Nz;destruct(word_lo idx n)eqn:Less;[|contradiction Nz;reflexivity].
apply WORD_LO in Less.
lazymatch type of Body with lreach ?p ?s _ _=>pose proof(Qz1010.lr0 p s)as B end.
destruct(tdecl _ _ _ _ _ _ _ _ _ B Body)as[[Bad _]|(pos & _ & B1 & L1)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ B1 L1)as[[Bad _]|(hd & env & sh & v & last & _ & _ & _ & B2 & L2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ B2 L2)as[[Bad _]|[Leaf|(s3 & _ & _ & Right)]];[discriminate Bad| |].
2:{ pose proof(Qz1218.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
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
pose proof((proj1(forallb_forall _ _))Check _ (Qz1218.lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+ intros d Dest;pose proof(scalar_store en st out _ _ d C O L Dest ltac:(pose proof(w2n_lt addr);lia)).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n d/8*8)in Eq;lia.
- assert(Check:forallb(checked_writer_sites(fun _=>false)(fun _ _=>true) 5 p)(callees scalar_bytes)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check f(calls_callees _ _ _ _ (Qz1218.lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) scalar_bytes en addr C ltac:(intros;discriminate)
5 p s f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End Qz1da5.

Module Qz1da6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz38d Qz622 Qz1c Qz4a Qz17a Qz81.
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
End Qz1da6.

Module Qz1da7.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1218 Qze7 Qz38d Qz1da6 Qz5 Qz3 Qz1 Qz81 Qz31e Qz1010 Qz101e Qzfbb Qz1bcc Qz1011 Qz4a Qz1bc7 Qz17a Qz622 Qz623 Qz1bd1 Qz1203.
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
- pose proof(Qz1010.lr0 encode_bytes en)as P.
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
destruct(Qz1bc7.entry3 _ _ _ _ _ _ _ vs b ls rt (lreach_code _ _ _ _ C Pb) Fn Av Entry)as(d & src & n & -> & -> & ->).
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
End Qz1da7.

Module Qz1da8.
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
Import Qz1bcd Qz1da5 Qz1da7 Qz38d Qz38c Qz123d Qze7 Qz5 Qz3 Qz1 Qz1bd1 Qz622 Qz17a Qz1218 Qz1bcc Qz1010 Qz31e Qz81 Qz101e Qz1011 Qz4f Qz67 Qz173 Qz1bd7 Qz1bc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition put_body:=function_body guestFn_rlp_put_u256.
Definition put_allocations {F}(en:state 64 F):=forall y sh xs tl s,lreach put_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma put_children {F}(en st:state 64 F) dst addr q f xs b ls rt:
code en=guest_table ->has_word en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->
put_allocations en ->lreach put_body en q st ->calls_here q f xs ->Qz81.entry_call st f xs b ls rt ->
(f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes") -> table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C D Fit High HA L Here Enter Kind.
pose proof(lreach_code _ _ _ _ C L)as Cs.
assert(Ds:has_word st(strlit "dst")dst)by(unfold has_word;rewrite(lreach_lkeep(strlit "dst")put_body en _ _ eq_refl L);exact D).
pose proof(Qz1010.lr0 put_body en)as P.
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
2:{ pose proof(calls_callees _ _ _ _ (Qz1218.lreach_sub _ _ _ _ Rest) Here)as Bad;destruct Kind as[->| ->];cbn in Bad;destruct Bad as[Bad|[]];discriminate Bad. }
destruct Here as[<- <-];pose proof Enter as(vs2 & Av2 & _).
assert(Fb:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
destruct(Qz1bc7.entry3 _ _ _ _ _ _ _ vs2 b ls rt Cs Fb Av2 Enter)as(d & src & k & -> & -> & ->).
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
pose proof((proj1(forallb_forall _ _))Check _ (Qz1218.lreach_sub _ _ _ _ L))as Ok;destruct q;try exact Logic.I;discriminate Ok.
- assert(Check:forallb(fun f=>bool_decide(f=strlit "u256_to_be_min") || bool_decide(f=strlit "rlp_encode_bytes") ||
checked_writer_sites(fun _=>false)(fun _ _=>true) 6 p f)(callees put_body)=true)by(vm_compute;reflexivity).
pose proof((proj1(forallb_forall _ _))Check f(calls_callees _ _ _ _ (Qz1218.lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:table_writes_separate b(set_locals ls(dec_clock s))addr).
{ destruct Mark as[Kind|Read].
- apply(put_children en s dst addr p f xs b ls rt C D Fit High HA Lex Here Entry);destruct Kind as[K|K];apply bool_decide_spec in K;auto.
- exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) put_body en addr C ltac:(intros;discriminate)
6 p s f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End Qz1da8.

Module Qz1da9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz386 Qz622 Qz81 Qz44a Qz1 Qz3 Qz5 Qz1c Qz43 Qz64 Qz9c Qz101e Qzfbb Qz4a Qz17a Qz126b.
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
End Qz1da9.

Module Qz1daa.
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
Import Qze7 Qz1da9 Qz389 Qz386 Qz388 Qz622 Qz81 Qz44a Qz5 Qz3 Qz1 Qz4a Qz101e Qz1c Qz17a Qz1bc7 Qz1011 Qz362 Qz1bd7 Qz31e.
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
destruct(Qz1bc7.entry3 u _ _ _ _ _ _ vs _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Write) C) Fn Av Entry)as(d & v & n & -> & -> & ->)end.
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
End Qz1daa.

Module Qz1dab.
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
Import Qz1daa Qz1da3 Qz388 Qz1bcd Qz1010 Qz31e Qz81 Qz44a Qz622 Qz17a Qz1230 Qz1011 Qz1 Qz5 Qz3.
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
Qz81.entry_call st f xs b ls rt ->(f=strlit "rlp_encode_word" \/f=strlit "rlp_encode_list_header") ->
scratchStart<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C HA Lex Here Entry Kind High;pose proof(lreach_code _ _ _ _ C Lex)as Cs;pose proof Entry as(vs & Av & _).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One)))by(vm_compute;reflexivity).
destruct(Qz1230.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst & w & -> & -> & ->).
pose proof(nonce_destination en st p xs dst w C HA Lex Here Av).
apply(word_writes _ dst w addr);[exact Cs|param_word|param_word|lia].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(Qz1230.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst & n & -> & -> & ->).
pose proof(header_destination en st p xs dst n C HA Lex Here Av).
apply(list_header_writes _ dst n addr);[exact Cs|param_word|param_word|lia].
Qed.
End Qz1dab.

Module Qz1dac.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.

Import alist.

Import Qz1da4 Qze7f Qz1da8 Qz123d Qz1dab Qz1da7 Qz38d Qz1da0 Qz1da2 Qz1bdc Qz1bc4 Qz1bc3 Qz1bd9.
Example recovery_calls_checked:forall p,forallb(fun f=>
bool_decide(f=strlit "secp256k1_recover") || bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") || bool_decide(f=strlit "rlp_encode_list_header")) || bool_decide(f=strlit "rlp_encode_bytes") || bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "memcpy") ||
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)(callees ra_body)=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Lemma recovery_address_writes {F}(en st:state 64 F) p xs b ls rt addr:
code en=guest_table ->lreach ra_body en p st ->calls_here p(strlit "rlp_encode_bytes")xs ->
Qz81.entry_call st(strlit "rlp_encode_bytes")xs b ls rt ->
rlp_only st(strlit "rlp_encode_bytes")xs ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C Lex Here Entry Room High.
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]];pose proof Entry as(vs & Av & _).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
destruct(Qz1bc7.entry3 st _ _ _ _ _ _ vs b ls rt Cs Fn Av Entry)as(dst & src & n & -> & -> & ->).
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
reached Qz1e.entry_call start ra_body en ->code en=guest_table ->lreach ra_body en p st ->
calls_here p(strlit "rlp_put_u256")xs ->Qz81.entry_call st(strlit "rlp_put_u256")xs b ls rt ->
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
assert(At:reached Qz1e.entry_call start p st)by(exact(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))).
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ (lreach_reached _ _ _ _ Alloc))as Site.
destruct(initialized_allocation_room input ctxt s0 k _ _ _ _ u D Site)as(hp & Ptr & _ & Low & _);exists hp;auto.
Qed.
Theorem initialized_recovery_writes input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start ra_body en ->scratchStart<=w2n addr ->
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
destruct(Qz1bc7.entry3 st _ _ _ _ _ xs vs b ls rt(lreach_code _ _ _ _ C Lex) k_decls Av Entry)as(a & n & out & -> & _ & _).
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
End Qz1dac.

Module Qz1dad.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.

Import Qz1d99 Qz1da0.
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
End Qz1dad.

Module Qz1dae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.
Import Qz44d Qz608 Qz1e Qz453 Qz44f Qz23 Qz44e Qz41a Qz3ae Qz7c1.
Import Qz60c Qz1483 Qz1715 Qz55 Qz473 Qz477 Qz1dac Qz1dad Qz1d99 Qz1d9a Qze74 Qz17b.

Definition recovery_leaf (q:prog 64):=neutral_statement q || match q with StoreByte _ _=>true|_=>false end.
Definition recovery_pending f:=bool_decide(f=strlit "secp256k1_recover") ||
bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||
bool_decide(f=strlit "rlp_encode_list_header")) || bool_decide(f=strlit "rlp_encode_bytes").
Example recovery_control_checked:invariant_check recovery_leaf (fun _=>true) recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_older_cells {F}(start en:state 64 F) cell:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->
(forall q f xs u b ls rt out t,recovery_pending f=true ->lreach recovery_body en q u ->
calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->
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
+ exact(ProofBatch0068.Qz1483.neutral_statement_sound _ _ P Move C q N).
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
(Qz17b.checked_callee _ _ _ _ _ _ Cu Enter) _ v Ev (N.le_0_l _)).
split;[intros a val st dst vv R _;exact(Ws _ _ _ _ _ R)|intros a val st dst R _;exact(Bs _ _ _ _ R)]. }
destruct Mark as[[[Rest|Hash]|Copy]|Read].
+ exact(Pending _ _ _ _ _ _ _ _ _ Rest Lex Here Enter Ev Good).
+ apply bool_decide_spec in Hash;subst f;exact(recovery_hash_older_word _ _ _ _ _ _ _ _ _ _ _ M Base Root Floor Above Lex Here Enter Ev Good).
+ apply bool_decide_spec in Copy;subst f;apply Cell;exact(recovery_copy_older_word _ _ _ _ _ _ _ _ C Floor Lex Here Enter).
+ apply Cell;exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) recovery_body en cell C ltac:(intros;discriminate)
12 q u f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Enter).
Qed.
End Qz1dae.

Module Qz1daf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.

Import Qz1d99 Qz1da0.
Import alist.
Import Qz1dad Qz19c5 Qz48f Qz491 Qz473 Qz9d Qz1dab.
Definition header_site_form (p:prog 64):=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "rlp_encode_list_header"))|_=>true end.
Example header_site_forms:forallb header_site_form(subs recovery_body)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_header_older_word {F}(en u t:state 64 F) q xs b ls rt out cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en q u ->calls_here q(strlit "rlp_encode_list_header")xs ->
Qz81.entry_call u(strlit "rlp_encode_list_header")xs b ls rt ->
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
destruct(Qz1230.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst & n & -> & -> & ->).
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "start");Var Local(strlit "payload")]])in I.
destruct I as[<-|[]];cbn[OPT_MMAP eval]in Av;rewrite Start in Av;destruct(FLOOKUP _ _)in Av;[injection Av as <- _|discriminate Av].
lazymatch type of Run with evaluate(_,?s)=_=>destruct(list_header_output_range s t ptr n rv Cu
ltac:(param_word)ltac:(param_word) ltac:(pose proof(w2n_lt heap_limit);lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);left;lia.
Qed.
End Qz1daf.

Module Qz1db0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.

Import Qz1d99 Qz1da0.
Import alist.
Import Qz1dad Qz19c5 Qz48f Qz491 Qz473 Qz9d Qz1dab.
Import Qz1da3 Qz38d Qz388 Qz1bc7 Qz123d Qz393 Qz1da7.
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
Qz81.entry_call u(strlit "rlp_encode_bytes")xs b ls rt ->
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
destruct(Qz1bc7.entry3 u _ _ _ _ _ _ vs b ls rt Cu Fn Av Enter)as(dst & src & n & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed & _ & Len);cbn[eval]in Len,Ed;rewrite Pc in Ed;injection Ed as <-;injection Len as <-.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(short_bytes_output s t p (n2w 20) rv Cu ltac:(param_word)ltac:(param_word)
ltac:(change(20<=55);lia) ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);left;lia.
Qed.
End Qz1db0.

Module Qz1db1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.

Import Qz1d99 Qz1da0.
Import alist.
Import Qz1dad Qz19c5 Qz48f Qz491 Qz473 Qz9d Qz1dab.
Import Qz38d Qz388 Qz1bc7 Qz123d Qz393 Qz1da7.
Import Qz1db0 Qz1da1 Qz1da3 Qz1da2 Qz389.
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
Qz81.entry_call u(strlit "rlp_encode_word")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(lreach_code _ _ _ _ C Lex)as Cu;pose proof Enter as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(evm_safe_callee_sound 6 (strlit "rlp_encode_word") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One)))by(vm_compute;reflexivity).
destruct(Qz1230.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst & w & -> & -> & ->).
destruct(recovery_nonce_interval en u _ _ _ _ _ C Floor Lex Here Av)as(Lo & Hi).
lazymatch type of Run with evaluate(_,?s)=_=>destruct(rlp_word_output_range s t dst w rv Cu ltac:(param_word)ltac:(param_word)
ltac:(change scratchStart with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);now left.
Qed.
End Qz1db1.

Module Qz1db2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.

Import Qz1d99 Qz1da0.
Import alist.
Import Qz1dad Qz19c5 Qz48f Qz491 Qz473 Qz9d Qz1dab.
Import Qz1da3 Qz38d Qz388 Qz1bc7 Qz123d Qz393 Qz1da7.
Import list.
Import Qz1443 Qz378 Qz38d Qz38c Qz389 Qz1c6 Qz2ef Qzd0.
Lemma put_scalar_older_word {F}(s t:state 64 F)(d hp cell:word 64) ret:code s=guest_table ->has_word s(strlit "dst")d ->w2n d+56<=dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
w2n cell+8<=w2n hp ->w2n cell+8<=w2n d ->
evaluate(function_body guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros C D Fit Hp Hl HpLo DLo E;unfold function_body in E;cbn[guestFn_rlp_put_u256 body]in E.
change(w2n heap_limit)with 2952790016 in Hl.
(* mark := heap_mark() *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs1 & pc1 & ls1 & sh1 & mk & z1 & u1 & Args1 & Look1 & B1 & E1 & ->).
cbn[extra.OPT_MMAP]in Args1;injection Args1 as <-.
assert(Fm:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C,Fm in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as <- <- <-|discriminate Look1].
unfold function_body in B1;cbn[guestFn_heap_mark body]in B1.
lazymatch type of B1 with evaluate(_,?st)=_=>assert(V1:eval st(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by(cbn[eval];exact Hp) end.
destruct(encoding_return _ _ _ _ _ V1 B1)as(-> & ->).
set(s1:=set_var(strlit "mark")_ _)in E1.
assert(C1:code s1=guest_table)by exact C.
(* tmp := alloc(32) *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ E1)as(vs2 & pc2 & ls2 & sh2 & tv & z2 & u2 & Args2 & Look2 & B2 & E2 & ->).
cbn[extra.OPT_MMAP eval]in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite C1,alloc_lookup_fields in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of B2 with evaluate(_,?st)=_=>
destruct(heap_alloc_return st z2(n2w 32)tv C1 ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)B2)
as(p0 & Hp0 & _ & _ & -> & AllocMem & _) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
set(s2:=set_var(strlit "tmp")_ _)in E2.
assert(C2:code s2=guest_table)by(unfold s2;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B2);exact C1).
(* n := u256_to_be_min(v,tmp) *)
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
(* w := rlp_encode_bytes(dst,tmp,n) *)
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
(* heap_release(mark); return w *)
set(s4:=set_var(strlit "w")_ _)in E4.
pose proof(fun H=>Qz1c6.returning_sequence _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5 & Rel & Ret).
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
End Qz1db2.

Module Qz1db3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.

Import Qz1d99 Qz1da0.
Import alist.
Import Qz1dad Qz19c5 Qz48f Qz491 Qz473 Qz9d Qz1dab.
Import Qz1da3 Qz38d Qz388 Qz1bc7 Qz123d Qz393 Qz1da7.
Import list.
Import Qz1443 Qz378 Qz38d Qz38c Qz389 Qz1c6 Qz2ef Qzd0.
Import Qz1db2 Qz1da8 Qz1d99.
Theorem recovery_scalar_older_word {F}(e u t:state 64 F) q args b ls rt out cell:
code e=guest_table ->allocated_through (w2n cell+8)(globals e) ->
lreach recovery_body e q u ->calls_here q(strlit "rlp_put_u256")args ->
Qz81.entry_call u(strlit "rlp_put_u256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros Ce Floor R Here Entry Run Flow;pose proof(lreach_code _ _ _ _ Ce R)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Entry as(vs & _ & Look & _);rewrite Cu in Look;exfalso.
exact(evm_safe_callee_sound 9 (strlit "rlp_put_u256") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
unfold recovery_body in R.
pose proof(Qz1010.lr0(function_body guestFn_recover_authority)e)as P.
unfold function_body in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_recover_authority)e bd e)in P end.
do 11 adv P R Here.
(* buf := alloc(128) *)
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
(* p := buf+10 *)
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
End Qz1db3.

Module Qz1db4.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Definition before_digit_output_calls(f:funname):=before_database_calls f ||bool_decide(f=strlit "u256_ws_init").
Definition written_workspace_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "written" /\ f=strlit "htab_new")|_=>false end.
Example written_workspace_exclusion:
forallb(excluded_entry written_workspace_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_floor_writers:forallb(excluded_entry written_workspace_mark Qz332.writer_family)(functions guestAst)=true.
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
written_workspace_mark p=true ->reached Qz1e.entry_call s p u ->
exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)workspace_key=Some(ValWord ws)) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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
End Qz1db4.

Module Qz1db5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1d9a Qz1dae Qz1daf Qz1db0 Qz1db1 Qz1db3 Qz473 Qz12a6 Qz44f Qz44e Qz7c1 Qz3ae Qz608 Qz333 Qz5be Qz3ab Qze7f Qz1be0.

Import Qz624 Qz625 Qz1db4.
Definition written_binding:=DecCall(strlit "written") One(strlit "htab_new")authorization_table_args written_tail.
Theorem written_allocation_origin {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists pre,reached Qz1e.entry_call start written_binding pre /\heap_ptr_at pre written /\reached written_binding pre after_set_for gate.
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
End Qz1db5.

Module Qz1db6.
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
Import Qz8e8 Qz44d Qz44b Qz44c Qz1e Qz7 Qza Qz173.
Import Qz927 Qz8e9 Qz5fa Qz382 Qze1.
Import Qzab6 Qz8e6 Qz6ad Qz876 Qz32a Qzfdf Qz600 Qz6ac Qzfda Qz333 Qz3ac Qz5f7 Qz5d5 Qz323 Qz2e0 Qz5bf Qz44f Qz63 Qz1c3 Qzc5e Qz4f Qz18 Qzf7 Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz76 Qze3.
Local Opaque guestAst.
Import Qz1db5 Qz1db4.
Theorem written_nibble_workspace {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start written_binding u ->heap_ptr_at u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached written_binding u p st ->
FLOOKUP(globals st)nibble_key=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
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
End Qz1db6.

Module Qz1db7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1d9a Qz1dae Qz1daf Qz1db0 Qz1db1 Qz1db3 Qz473 Qz12a6 Qz44f Qz44e Qz7c1 Qz3ae Qz608 Qz333 Qz5be Qz3ab Qze7f Qz1be0.

Import Qz624 Qz625 Qz1db4 Qz1db5.
Theorem written_workspace_for_gate {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists ws,w2n ws+640<=w2n written /\forall p u,reached after_set_for gate p u ->FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros M Base Root Zero Path W.
destruct(written_allocation_origin start en gate written M Base Root Path W)as(pre & At & Ptr & Rest).
destruct(authorization_digit_workspace start pre written_binding M Base Zero eq_refl At)as(ws & Keep & top & H & Bound).
change(heap_ptr_at pre top)in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists ws;split;[exact(proj1 Bound)|intros p u R;exact(Keep p u(reached_trans _ _ _ _ _ _ Rest R))].
Qed.
End Qz1db7.

Module Qz1db8.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df Qz4a.
Import Qz1be0 Qz1d99 Qz15d8 Qz15d9.
Theorem authorization_decompression_output {F}(start s u:state 64 F) low:code start=guest_table ->
reached Qz1e.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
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
reached Qz1e.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
reached recovery_body s(point_use_site k)u ->exists b,has_word u(point_key k)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(reached_allocated_slot recovery_body (point_use_route k)(point_use_mark k)(point_alloc_mark k)(point_key k)
96(point_alloc_tail k)(point_use_site k)start s u low U ltac:(destruct k;vm_compute;reflexivity) Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.

Theorem authorization_point_entry {F}wide(start s u:state 64 F)low:code start=guest_table ->
reached Qz1e.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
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
End Qz1db8.

Module Qz1db9.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df Qz4a.
Import Qz1be0 Qz15d8 Qz15d9.
Import Qz101e Qz61c Qz1adc Qze01 Qz15e0 Qz1d99 Qz123d Qz1218 Qz1010 Qzc14.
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
code start=guest_table ->reached Qz1e.entry_call start curve_recovery e ->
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
End Qz1db9.

Module Qz1dba.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df Qz4a.
Import Qz1be0 Qz1d99 Qz15d8 Qz15d9.
Import Qz3ab Qz1db8 Qz1db9 Qz15e0 Qz125e Qz1257 Qz15db Qz624 Qz625 Qz629 Qz124d Qz419 Qz622 Qze7f Qz123d Qz101e Qz165e Qz473 Qz491 Qz48f Qz1218 Qz1010 Qz1203 Qz1bcd.

Theorem recovery_curve_older_word {F}(start en u t:state 64 F) q xs b ls rt out cell ws:
mapped start ->reached Qz1e.entry_call start recovery_body en ->allocated_through (w2n cell+8)(globals en) ->
w2n ws+640<=w2n cell ->(forall p z,reached recovery_body en p z ->FLOOKUP(globals z)workspace_key=Some(ValWord ws)) ->
lreach recovery_body en q u ->calls_here q(strlit "secp256k1_recover")xs ->
Qz81.entry_call u(strlit "secp256k1_recover")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->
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
End Qz1dba.

Module Qz1dbb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz624 Qz1db7 Qz1dba Qz1d9a Qz1dae Qz1daf Qz1db0 Qz1db1 Qz1db3 Qz473 Qz12a6 Qz44f Qz44e Qz7c1 Qz3ae Qz608 Qz333 Qz5be Qz3ab Qze7f Qz1be0.

Import Qz1db5.

Theorem written_above_sponge {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->w2n sponge_frontier<=w2n written.
Proof.
intros M Base Root Path W.
destruct(written_allocation_origin start en gate written M Base Root Path W)as(pre & At & Ptr & _).
destruct(proj1(authorization_runtime_layout start pre written_binding M Base eq_refl At))as(top & H & Bound).
change(heap_ptr_at pre top)in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H as <-.
Qed.

Theorem recovery_cells_at_gate {F}(start en gate:state 64 F)site xs written second:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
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
End Qz1dbb.

Module Qz1dbc.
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
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz382 Qz1 Qz9d Qz378 Qz62d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Import Qz106a Qz1db6 Qz1db5 Qz1d1e Qze05 Qz8a9 Qz8f Qz64f Qzfe2 Qz64e Qz473.
Lemma witness_nibble_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached query en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy receipt_family_member (proj1 Qz106a.lookup_nibble_arguments)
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

Import Qz1d49 Qz1d9a Qz1dbb Qz3ac Qz333 Qz7 Qz44f Qz44e Qz1d4d Qz1d4c Qz1be0 Qz1010 Qzab0 Qz1d52.
Definition witness_decoder {F}(en:state 64 F)cell:=
returning_frame_calls witness_optional en (fun v=>holds(word_points_to cell(memory en cell))(memory v))
(fun f=>bool_decide(f=strlit "decode_account_from_leaf")).

Theorem initialized_witness_word {F}(start parent gate en t:state 64 F)written cell out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body parent ->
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
all:first[exact(N.le_refl _)|pose proof(written_above_sponge _ _ _ _ M Base Root Prefix W);lia|intros v P;exact(proj2(authorization_runtime_layout start v Qzab2.account_hash M Base eq_refl (reached_trans _ _ _ _ _ _ All P)))].
Qed.
End Qz1dbc.

Module Qz1dbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzcef Qz600 Qz3ac Qz333 Qz5bf.
Lemma source_sole_parent {F} root mark parent (start wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
mark root=false ->reached Qz1e.entry_call start root wrapper ->code start=guest_table ->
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
allocmark bind=true ->(forallb(excluded_entry allocmark Qz3ad.writer_family)(functions guestAst)=true) ->
reached Qz1e.entry_call start root wrapper ->output_tail_floor_check root=true ->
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
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(heap_ptr_at en dst)in Old;unfold heap_ptr_at in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.


Import Qz1d1e Qz1064 Qzd03 Qzbce Qzcf1 Qzbcf Qz3de Qz64f Qz378 Qzfdb Qz1060 Qz1061 Qzf7 Qzfe2 Qz2e9.
Theorem witness_decode_destination {F}(start en caller:state 64 F)low:
code start=guest_table ->reached Qz1e.entry_call start witness_optional en ->
pointer_property(above_floor low)en ->reached witness_optional en decode_call caller ->
exists dst,has_word caller(strlit "a")dst /\ low<=w2n dst /\ w2n dst+56<=w2n heap_limit.
Proof.
intros C Source Floor Path;apply(source_fresh_destination witness_optional start en caller low decode_call decode_tail
(strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|assumption|reflexivity|vm_compute;discriminate].
Qed.

Import Qz1dbc Qz63 Qzcfc Qzbcf Qzbce Qzfdb Qz31e Qz4f Qzab2 Qz2e9 Qzab1.
Theorem witness_decoder_from_arenas {F}(start en:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k root_constants ->global_word start k) ->
reached Qz1e.entry_call start witness_optional en ->pointer_property(above_floor(w2n cell+8))en ->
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
End Qz1dbd.

Module Qz1dbe.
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
Import Qz31e Qz329 Qz6ad Qz45a Qzaac Qzcf0 Qzab6 Qz8e9 Qz4a Qz3b3 Qz9d Qz378 Qz62d.
Import Qzfde Qz1069 Qzfe5 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz5c0 Qz173.
Import Qz106a Qz1db6 Qz1db5 Qz1d1e Qze05 Qz8a9 Qz8f Qz64f Qzfe2 Qz64e Qz473.
Import Qz1d49 Qz1d9a Qz1dbb Qz7 Qz44f Qz44e Qz1d4d Qz1d4c Qz1be0 Qz1010 Qzab0 Qz1d52.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Import Qzcef Qz600 Qz3ac Qz333 Qz5bf.
Import alignment.
Import Qz31e Qzcf0 Qzab1 Qzfdc Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz4a Qz329 Qz378 Qz62d.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3.
Import Qzc5b Qz104d Qz106c Qz1064 Qz106a Qz18e0.
Import Qz1dbc Qz1d49.
Import Qzab2.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Open Scope N_scope.

(* witness_optional keeps any cell above the nibble buffer and the sponge frontier, below the heap floor (band form of initialized_witness_word). *)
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
End Qz1dbe.

Module Qz1dbf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17b Qz5 Qz81 Qze1 Qze3 Qz31b Qz456 Qz458 Qzd0a Qz60f Qz2df Qz36d Qz318 Qz332 Qz459 Qz31e Qz45c.
Import Qzd0b Qz8d7 Qz6b4 Qzd08 Qz8af Qz55.
Import Qz1d48 Qz1d47.
Open Scope N_scope.

(* Any call to ws_get_account_optional (wrapper or direct). *)
Definition witness_call_site(p:prog 64):bool:=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "ws_get_account_optional")
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")
|_=>false end.
Example witness_call_outside_arena_writers:
forallb(excluded_entry witness_call_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

(* The depth scratch order at any reached call of ws_get_account_optional. *)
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

(* The scratch pointer at any reached ws_get_account_optional call lies at or below the opened child frame. *)
Theorem witness_call_scratch_cap {F}(start after depth st:state 64 F)frame q:
code start=guest_table ->reached Qz1e.entry_call start depth_prepare depth ->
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
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Import Qzcef Qz600 Qz3ac Qz333 Qz5bf.
Import alignment.
Import extra.
Import Qz31e Qzcf0 Qzab1 Qzfdc Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz4a Qz329 Qz378 Qz62d.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3.
Import Qzc5b Qz104d Qz106c Qz1064 Qz106a Qz18e0.
Import Qz1d49 Qzab2.
Local Opaque evaluate guest_table guestAst.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).
(* The witness hash call keeps every cell at or above heap_limit (and above the sponge frontier). *)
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

Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Import Qzcef Qz8d7 Qz600 Qz3b1 Qz3ac Qz333 Qz5bf.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b Qz1e Qz23 Qz450.

Import Qz332.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import Qz608 Qzab1 Qz329.
Import Qzab2 Qz698 Qz697 Qz414 Qz416 Qz378 Qz7 Qz491 Qz48e Qz48f Qz473.
Import list.
Import Qzab3 Qzcef Qz173 Qzd4.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz1e Qze3 Qz18 Qz3b3 Qz382 Qz1 Qz9d Qz378 Qz62d.
Import Qz4f Qzcf1 Qz3de Qzbcc Qz5d5 Qz330 Qzbce Qzcfc Qz630 Qzab1.
Import Qzd0e Qzd03 Qzaa6 Qz479 Qzab4 Qz4a2 Qz1da Qz23 Qzd0f Qz621 Qz63 Qz4a Qz159 Qz450.
Import SourceSemantics.
Import Qzaa9 Qz321 Qz63 Qz473 Qze3 Qzaa2 Qzd06 Qz491.

Import Qz600 Qz5bf Qz5f7 Qz630.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz4a.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz8d6.
Import Qz3ba Qz3b8 Qz8cc Qz8c5.
Import Qz616 Qz56 Qz4f5 Qzab4 Qz17a Qz60c Qz479 Qz31e Qze1 Qz55 Qz17b Qz61c.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import Qz173 Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qz8e9 Qzab6 Qzaac Qz2ac Qzaa6 Qzaa7 Qz3b7.
Import Qz5d5.
Import Qz8d7 Qz8dd Qz8d8 Qz17c.
Import Base.
Import Qze2e Qz11ce Qz11c8 Qzc0d Qz889 Qz8e9 Qz8d7 Qzc54 Qz31b Qz5d5 Qz3ab Qz17c Qz318 Qz8ea Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qz44f Qz927 Qzc3e Qze30.
Import Qzab2.
Import ffi.
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54.
Import Qz3df Qz3e1.
Import Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4.
Import Qzcfa Qz874 Qz873 Qz8d6 Qzcfd Qzf7 Qz1c7 Qzbcf Qzcfc Qzd01 Qzd0e Qzcf5.
Import Qz8e9 Qzd14 Qzcee Qz8d7 Qzab3 Qz378.
Import Qz330 Qzae5 Qze0 Qzbcc Qzd10 Qz318.
Import words alignment.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Import Qz17e9 Qz1879 Qzbcc.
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

(* The scratch pointer at any decode call reached inside a direct witness read equals the one at the read's entry. *)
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

Import Qz1d1e Qz1064 Qzd03 Qzcf1 Qz3de Qz64f Qz1060 Qz1061 Qzf7 Qzfe2.
Import Qz1dbc Qzbce Qzfdb Qzab2 Qz2e9.
Import Qzbcc Qz8d7 Qz17c Qzbcf Qzab1 Qz450 Qz23 Qz378 Qz18 Qzab4 Qz8e9 Qz5d5 Qz1879 Qze1 Qz630 Qz31e Qz81 Qze3 Qz5 Qz159 Qz473 Qz1e Qz173 Qzcee Qzd12 Qz187a Qz4f Qzd14.
Import Qz1dbd Qz187b Qzcf5 Qzd01 Qzcfc Qz63.

(* Decoder frame for a cell at or above the read's entry scratch pointer (no output floor needed). *)
Theorem witness_decoder_high {F}(start en:state 64 F)cell(sp:word 64):
mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k root_constants ->global_word start k) ->
reached Qz1e.entry_call start witness_optional en ->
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

Import Qz1dbe.
(* The direct witness read keeps a cell above the nibble buffer, the sponge frontier and heap_limit, given the decoder frame. *)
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
End Qz1dbf.

Module Qz1dc0.
Import Qz2c2 Qz2e9 Qz328 Qzd4 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qzd78 Qz141e Qz141f Qz8b1 Qz321 Qze0 Qz36d Qzd7f Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz23 Qz1 Qz159 Qz4f Qz5d5 Qz3de Qzde Qz36e Qz1da Qz771 Qze50 Qz1c7 Qz2ac Qze5c Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition startup_geometry {F}(en:state 64 F) child :=
active_child en child /\frame_record child /\empty_word en /\
exists rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.

Definition snapshot_cells {F}(s t:state 64 F):=globals t=globals s /\forall rec,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a.
Theorem registered_prepared_driver input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prepared s ->lower<=clock t ->active_child s child ->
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
- exact(Qze50.reached_byte_order _ _ _ _ Visit).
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
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call _ en(strlit "evm_empty") D RootEn ltac:(cbn;auto))as Empty.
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
End Qz1dc0.

Module Qz1dc1.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qz173 Qz13a3 Qz1393 Qz8c7 Qz1c6 Qz8f Qz890 Qz5d5.
Open Scope N_scope.

Lemma returning_transaction_strict_clock {F}(en t:state 64 F)rv:
evaluate(tx_body,en)=(Some(panSem.Return rv),t) ->clock t<clock en.
Proof.
intros Run;change tx_body with (Seq Qz8c7.fresh_tx_call (transaction_after_fresh false))in Run.
destruct(returning_sequence Qz8c7.fresh_tx_call (transaction_after_fresh false) en t rv eq_refl Run)as(mid & Fresh & Rest).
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
End Qz1dc1.

Module Qz1dc2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qze1 Qz81 Qz54 Qze3 Qz18 Qz3b4 Qz899 Qz8af Qzf7 Qz1da Qz13b3 Qz1d2a Qz15c3 Qzf0d Qz15bc Qz1394 Qzd65 Qzd62 Qz8b7 Qz1620 Qz159 Qz15b0 Qz15be Qzd4 Qz2ac Qz4a Qzddd Qz140e Qz4f Qz5d5 Qz1dc1 Qz23 Qz3 Qz5 Qz1.
Import Qz6a5 Qzc08 Qzd60 Qze97 Qze99 Qze11 Qz15bf.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1e.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,heap_ptr_at en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,reached process_body en process_child_tail after ->table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1e.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,heap_ptr_at en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->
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
End Qz1dc2.

Module Qz1dc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz81 Qze0 Qz3b5 Qz488 Qz5 Qz3 Qz36d Qz1da Qz18 Qz8b2 Qz8af Qz899 Qz55 Qz1e Qze1 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4d Qze3 Qzbfc Qz15c0 Qze03.
Lemma decl_return_read_exit {F} root (start:state 64 F) key sh e q (s t:state 64 F) v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\state_frame t=state_frame u.
Proof.
intros At E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & X & B & Exit).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At E)as(y & z & Y & R & Call & _).
rewrite X in Y;injection Y as <-;rewrite B in Call;injection Call as <-.
exists x,u;split;[exact X|split;[exact R|split;[exact B|rewrite Exit;reflexivity]]].
Qed.
End Qz1dc3.

Module Qz1dc4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz81 Qze0 Qz3b5 Qz488 Qz5 Qz3 Qz36d Qz1da Qz18 Qz8b2 Qz8af Qz899 Qz55 Qz1e Qze1 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4d Qze3 Qzbfc Qz15c0.
Import Qz1dc3 Qze45 Qzf41 Qze48 Qzf40 Qze03 Qz3d2 Qz4e8 Qz8b0 Qz36e Qz2b5 Qz1c6 Qzf3f Qzd4 Qzf3e Qzdbd Qz8af Qz18 Qz17a Qz2ac.
Import Qzef Qz1 Qzc06 Qz159 Qz4f Qz8b1 Qz8c Qzc08 Qz1055 Qz1076 Qz670 Qz4a.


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
assert(Enter:Qz81.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End Qz1dc4.

Module Qz1dc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz81 Qze0 Qz3b5 Qz488 Qz5 Qz3 Qz36d Qz1da Qz18 Qz8b2 Qz8af Qz899 Qz55 Qz1e Qze1 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4d Qze3 Qzbfc Qz15c0.
Import Qz1dc3 Qze45 Qzf41 Qze48 Qzf40 Qze03 Qz3d2 Qz4e8 Qz8b0 Qz36e Qz2b5 Qz1c6 Qzf3f Qzd4 Qzf3e Qzdbd Qz8af Qz18 Qz17a Qz2ac.
Import Qzef Qz1 Qzc06 Qz159 Qz4f Qz8b1 Qz8c Qzc08 Qz1055 Qz1076 Qz670 Qz4a.
Import Qz362 Qze47 Qz3b4 Qze04 Qze01.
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
Import Qz1dc4.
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
End Qz1dc5.

Module Qz1dc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzde Qz18 Qz5 Qz3 Qz1 Qzd4 Qz8b4 Qz4a Qz3c8 Qz3c9 Qz4e8 Qz2c2 Qz3db Qz159 Qz378 Qz2ac Qz18c6 Qz1c6e Qz2b5 Qz17c Qz1af Qz3d2 Qz8b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd78 Qz54 Qz703 Qze63 Qz3dd Qze93 Qz2ee Qz55.
Import Qz1c6f Qz1277.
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
End Qz1dc6.

Module Qz1dc7.
Import Qze63.
Import Qz171a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15bf Qz15c3 Qzf0d Qz1dc0 Qze45 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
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

Import Qz1dc5.
Import Qz450 Qz1c71 Qz1c70 Qze93 Qze6f Qz15af.
Import Qz1dc6 Qz1277.
Theorem registered_child_return_with_link (track:Prop)(Q:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1e.entry_call start process_child_tail after ->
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
+ exact(MoveQ after post Init Same (reached_domain _ _ _ _ At)(Qze50.reached_byte_order _ _ _ _ At) InitQ).
+ exact(Move after post Ma Same (reached_domain _ _ _ _ At)(Qze50.reached_byte_order _ _ _ _ At) Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qze50.reached_byte_order _ _ _ _ Depth)as Byte.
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
rewrite Bf,Byte;exact(Qze50.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(Move finish post (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qze50.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.

Theorem registered_child_return_with_reservoir input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1e.entry_call start process_child_tail after ->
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1e.entry_call start process_child_tail after ->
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
End Qz1dc7.

Module Qz1dc8.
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
Import Qz781 Qz782 Qz1010 Qz5f3 Qz101c Qz1011 Qz1019 Qz32a Qz18b6 Qz19cc Qz19c0 Qz1197 Qz15e8 Qz161b Qzfe5 Qz42 Qz150.
Lemma inner_key_iteration {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(key_copy_body,s)=(None,t) ->key_area initial keys t.
Proof.
intros (M & Keys & (k & K & R) & W) Run.
destruct(key_copy_iteration s t keys k M Keys K R Run) as(Kv & Room & Keep).
split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;rewrite(Qz42.framed_sound (strlit "al_keys") key_copy_body eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma outer_key_iteration {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(key_outer_body,s)=(None,t) ->key_area initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2") One address_record_expr (Dec(strlit "ns") One (panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j") One (panLang.Const(n2w 0)) (Seq(While key_inner_guard key_copy_body)(bump_named(strlit "i"))))),u)=(None,v)) in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(x & a & X & A & ->).
destruct(normal_decl _ _ _ _ _ _ A) as(y & b & Y & B & ->).
destruct(normal_decl _ _ _ _ _ _ B) as(z & c & Z & C & ->).
destruct(seq_done _ _ _ _ C) as(d & Loop & Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:key_area initial keys st) by(apply(key_area_locals initial u _ keys Area (proj1 Area));unfold set_var,set_locals;cbn [locals];rewrite ?FLOOKUP_UPDATE;reflexivity) end.
pose proof(inner_keys_safe initial _ d keys E Loop) as Mid.
destruct(assignment_state _ _ _ _ Next) as(w & V & ->).
apply(key_area_locals initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite leave_other_local by discriminate;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.

Definition copy_site(high:bool):prog 64:=if high then copy_call key_payload_expr(snd key_copy_sources)(panLang.Const(n2w 32))
else copy_call key_address_expr(fst key_copy_sources)(panLang.Const(n2w 20)).
Definition key_copy_leaf(p:prog 64):=match p with
|panLang.Call _ f (a::_)=>bool_decide(f=strlit "memcpy") && match exp_base a with
|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma copy_leaf_in {F} p(s u:state 64 F)high:
lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites key_copy_leaf p).
Proof. intro P;apply(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma copy_inner_site {F}(initial s u:state 64 F) keys high:
key_area initial keys s ->lreach(While key_inner_guard key_copy_body)s(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,key_area initial keys x ->eval x key_inner_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(key_copy_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->key_area initial keys y).
{ intros x y r w A _ _ _ E [->| ->];[exact(inner_key_iteration initial (dec_clock x)y keys A E)|exfalso;exact(byte_flow_sound key_copy_body eq_refl _ _ _ E)]. }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (Mx & Ks & (k & K & Room) & _) & _ & _ & Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Left|(mid & Put & Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(z & v & Edge & _)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad & _)|[Second|(z & E & Rest)]];[destruct high;discriminate Bad| |].
+ destruct(lreach_first _ _ _ _ Second)as[(_ & ->)|(z & v & Edge & _)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(discard_call_locals _ _ _ _ Put)).
exists k;unfold has_word;rewrite Loc;auto.
+ pose proof(copy_leaf_in _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Lemma copy_outer_site {F}(initial s u:state 64 F) keys high:
key_area initial keys s ->lreach(While key_outer_guard key_outer_body)s(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,key_area initial keys x ->eval x key_outer_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(key_outer_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->key_area initial keys y).
{ intros x y r w A _ _ _ E [->| ->];[exact(outer_key_iteration initial (dec_clock x)y keys A E)|exfalso;exact(byte_flow_sound key_outer_body eq_refl _ _ _ E)]. }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & Ax & _ & _ & Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2") One address_record_expr (Dec(strlit "ns") One (panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j") One (panLang.Const(n2w 0)) (Seq(While key_inner_guard key_copy_body)(bump_named(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(acc & _ & D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad & _)|(ns & _ & D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad & _)|(j & _ & D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad & _)|[Loop|(z & _ & Inc)]];[destruct high;discriminate Bad| |].
- eapply(copy_inner_site initial _ u keys high);[|exact Loop].
apply(key_area_locals initial x _ keys Ax (proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Import Qz13a3 Qzf7 Qz19cd Qz19bd Qz161e Qz1e Qz1393 Qz1615 Qz600 Qz159 Qz144e Qzc5b Qz19ce Qz479.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition cut_key_tail:=before_mark process_message_binding key_allocation_tail.
Definition cut_key_fields:=before_mark process_message_binding fields_after_key_copies.
Example copy_binding:exists args,binding_before_sites(bind_key(strlit "al_keys"))key_copy_leaf body=
Some(DecCall(strlit "al_keys") One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While key_outer_guard key_outer_body)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites key_copy_leaf cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->has_word en(strlit "al_keys")keys ->w2n keys<=w2n heap_limit ->lreach cut_key_tail en(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(copy_leaf_in _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(assignment_state _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(copy_outer_site en _ u keys high);[|exact Loop].
split;[exact M|split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]|split]].
+ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|unfold key_cursor_room;change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->reached body m(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia]) Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val keys (proj1 Mm) eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site (set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(mapped_preserved _ _ _ _ Run Mm)|apply bind_same|exact Fit|exact Tail].
Qed.

Definition memcpy_site(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
Example ordinary_copy_sites:filter memcpy_site sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then
[key_payload_expr;snd key_copy_sources;panLang.Const(n2w 32)] else
[key_address_expr;fst key_copy_sources;panLang.Const(n2w 20)].
Lemma copy_bounds_from_cursor {F}(s:state 64 F)keys k high vs dv nv:
has_word s(strlit "al_keys")keys ->has_word s(strlit "k")(n2w k) ->key_cursor_room keys k ->
extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,copy_args high=d::rest ->exp_base d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold key_cursor_room in Room;change heapEnd with 33806089704 in Room.
set(base:=indexed_word keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s key_address_expr=Some(ValWord base))by(exact(indexed_eval s _ _ _ _ _ Keys K)).
assert(E:eval s key_payload_expr=Some(ValWord(base+n2w 20)%w)).
{ unfold key_payload_expr;cbn [eval extra.OPT_MMAP];unfold has_word in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;
lazymatch goal with |-context[eval s ?e]=>destruct(eval s e)eqn:Src end;
cbn[eval];intros V A N;try discriminate V;injection V as <-;cbn[nth_error]in A,N;injection A as <-;injection N as <-.
all: split;[intros d rest x ak [= <- <-] [= <-] Ak;unfold has_word in Keys;rewrite Keys in Ak;injection Ak as <-;lia|
change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->List.In q sites_aa ->calls_here q(strlit "memcpy")args ->
memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room V A N).
Qed.
End Qz1dc8.

Module Qz1dc9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Qz778 Qz42.
Import SourceSemantics Parameters.
Import Qz18 Qz1d7a Qz16 Qz150 Qz779.
Local Opaque evaluate.

Import Qz1d7b Qz101c Qz1019 Qz1011 Qz1010 Qz81.
Definition listed_cursor {F}(s:state 64 F)array:=
mapped s /\ has_word s(strlit "al_addrs")array /\ exists j,has_word s warm_index(n2w j) /\
w2n array+(j+1)*8<dimword 64.
Lemma listed_cursor_progress {F}(s t:state 64 F)array (a:word 64):
w2n a<w2n array ->listed_cursor s array ->evaluate(address_row_body,s)=(None,t) ->listed_cursor t array.
Proof.
intros Low(M & A & j & I & Fit) Row.
destruct(mapped_address_row s t array j a M A I Low Fit Row)as(_ & Next & J).
split;[exact(mapped_preserved _ _ _ _ Row M)|split].
- unfold has_word;rewrite(Qz42.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A.
- exists(j+1);split;[exact J|replace(j+1+1)with(j+2)by lia;exact Next].
Qed.
Local Lemma no_store_after_copy {F}(s u:state 64 F):
~lreach(Seq address_count_bump bump_index)s listed_address_store u.
Proof.
intro At;destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & _ & Right)]];[discriminate Bad| |].
all:match goal with P:lreach _ _ _ _ |- _=>destruct(lreach_first _ _ _ _ P)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]end.
Qed.
Theorem listed_store_cursor {F}(s u:state 64 F)array (a:word 64):
w2n a<w2n array ->listed_cursor s array ->lreach listed_address_loop s listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros Low Init At.
change(lreach(While listed_address_guard address_row_body)s listed_address_store u)in At.
assert(Step:forall(x y:state 64 F) r w,listed_cursor x array ->eval x listed_address_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(address_row_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->listed_cursor y array).
{ intros x y r w Cur _ _ _ Row [->| ->].
- exact(listed_cursor_progress (dec_clock x)y array a Low Cur Row).
- exfalso;exact(byte_flow_sound address_row_body eq_refl _ _ _ Row). }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (M & A & j & I & Fit) & G & Nz & Row)];[discriminate Bad|].
rewrite address_row_code in Row.
destruct(lreach_dec _ _ _ _ _ _ _ Row)as[(Bad & _)|(acc & _ & Body)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Here|(z & _ & After)]];[discriminate Bad| |exfalso;exact(no_store_after_copy _ _ After)].
destruct(lreach_first _ _ _ _ Here)as[(_ & ->)|(q & y & Edge & _)];[|inversion Edge].
set(en:=set_var (strlit "acc")acc(dec_clock x)).
assert(Ae:has_word en(strlit "al_addrs")array)by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j))by(apply bind_other;[discriminate|exact I]).
exists(indexed_word array(n2w(j+1))8);split.
- change(eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8)));cbn[listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite(array_slot_number _ _ Fit);lia.
Qed.
End Qz1dc9.

Module Qz1dca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz81 Qze1 Qz1010 Qz18 Qz5 Qz4f Qz1 Qz150 Qze3 Qz31e Qz1011 Qz16 Qz1d7b Qz1dc9 Qz77d Qz159 Qz2ac Qzc5b Qz18b6 Qz32a Qze0 Qz144e Qz600 Qzef Qz51 Qz67 Qz1019 Qz74 Qz76f Qz779 Qz42 Qz4f9 Qzf7 Qz161e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz19cd Qz19c0 Qz19bf Qz19bd Qzfe5 Qz2e9 Qzf7 Qz161e Qz13a3 Qz5be Qz31f Qz327 Qz318 Qze50 Qz1392 Qz479 Qz3ad Qz3ac Qz3ab Qzfe7 Qz76f Qz17a Qz606 Qz601 Qzfc Qz2ef Qz5bf Qz161b Qz1615.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition listed_write(p:prog 64):=match p with
|Store(Op _ [Var Local k;_])_=>bool_decide(k=strlit "al_addrs")|_=>false end.
Definition cut_builder:=before_mark process_message_binding address_output_builder.
Definition after_rows:=before_mark process_message_binding after_listed_rows.
Local Example cut_builder_code:cut_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites listed_write after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(bind_key(strlit "al_addrs"))listed_write body=
Some(DecCall(strlit "al_addrs") One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(excluded_entry listed_write Qz19c0.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(scalar_copy_destination en v (Var Local(strlit "al_addrs")) _ array M A Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);pose proof(mapped_preserved _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(listed_store_cursor _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact A]].
+ exists 0;split;[apply bind_same|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ listed_write Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=guest_table ->
reached body m listed_address_store u ->lreach body m listed_address_store u.
Proof.
intros Cm R;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body listed_write clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach listed_write clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0 (a:word 64):
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->w2n a<w2n h0 ->
reached body m listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u (proj1 M) Site)as Lex.
destruct cut_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia]) At eq_refl)as(hp & Heap & Lo & Hi).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val hp (proj1 Mm) eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply bind_same) ltac:(lia) Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->
transaction_request_invariant bo arr pl rows n bs cells m ->
preserves_phrase (before_mark mark_aa(transaction_after_fresh false)) m
(frozen bo arr pl rows n bs cells m h0)listed_address_store.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qze50.reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof(reached_aa_store m _ _ u At)as Site.
unfold listed_address_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u listed_address_slot)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u (panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u listed_address_slot=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(Qz74.stores_above _ _ _ _ _ Range W a Low).
Qed.
End Qz1dca.

Module Qz1dcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import Qz784 Qz19bd Qz19d2 Qz19c0 Qze1 Qz19bf Qz19cd Qz2e9 Qz31e Qz19be Qz161e Qz1dca Qz479 Qz4f5 Qze0 Qz1197 Qz1623 Qz19ce Qze50 Qz10ff Qzfc.
Definition environment_message_cut:=Eval vm_compute in before_mark mark_msg environment_allocation.
Definition environment_message_sites:=Eval vm_compute in spine_sites prefix_leaf mark_msg environment_message_cut.
Definition environment_store q:=match q with panLang.Store a _=>fresh_target a || listed_write q|_=>false end.
Definition environment_writer f:=allocator_site f || bool_decide(f=strlit "memcpy") || bool_decide(f=strlit "keccak256").
Example checked_environment_message_spine:
forallb(piece_ok prefix_leaf (fun f=>prefix_reader f || environment_writer f))(spine_pieces mark_msg environment_message_cut)=true /\
forallb(fun q=>negb(residual_leaf q) || environment_store q)environment_message_sites=true /\
first_mark mark_msg environment_allocation=Some msg_node.
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Environment.
Context {F:Type}(start e:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Variable h:word 64.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells e h).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Theorem environment_message_frozen a:
mapped start ->(exists c,cells c) ->reached Qz1e.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->inv e ->heap_ptr_at e h ->w2n h<=w2n heap_limit ->
(forall q,List.In q environment_message_sites ->environment_store q=true ->preserves_phrase environment_message_cut e P q) ->
(forall q f args,List.In q environment_message_sites ->(f=strlit "memcpy" \/ f=strlit "keccak256") ->
calls_here q f args ->preserves_invocation environment_message_cut e P q f args) ->P a.
Proof.
intros M Cells At Path Ie H0 Limit Stores Writers.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct checked_environment_message_spine as(Check & Only & _).
assert(Ok:spine_ok environment_message_cut e P mark_msg environment_message_cut).
{ apply(spine_check_sound environment_message_cut e P (frozen_same bo arr pl rows n bs cells e h)
prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mm)_ _ A)E).
+ apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.
pose proof(reached_byte_order _ _ _ _ Rloc)as Bu.
assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
pose proof(frozen_core_at bo arr pl rows n bs cells e h u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu & Hu & _ & Hi) & _).
destruct(allocator_effect u t f args b ls rt ret hu Alloc Mu Enter Run Hu Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells e h Ie H0 u t hu Cu Hu);[| |exact Grow|exact Low|exact Keys].
-- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
-- rewrite Byte;exact Bu.
* apply(Writers q f args In);[|exact Here];cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;exact Cal. }
apply(cut_path_preserves_head environment_message_cut e P mark_msg (frozen_frame bo arr pl rows n bs cells e h)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ e Path (reached_root _ _) Ok).
apply frozen_of_core;split;[exact Mm|split;[reflexivity|split;[exists h;split;[exact H0|lia]|split]]];intros;reflexivity.
Qed.


End Environment.
End Qz1dcb.

Module Qz1dcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import Qz784 Qz19bd Qz19d2 Qz19c0 Qze1 Qz19bf Qz19cd Qz2e9 Qz31e Qz19be Qz161e Qz1dca Qz479 Qz4f5 Qze0 Qz1197 Qz1623 Qz19ce Qze50 Qz10ff Qzfc.
Import alignment.
Import Qz1dcb Qz4a Qz1010 Qzc14 Qz600 Qz3ad Qz3ac Qz333 Qz5bf Qz318 Qzfc Qz74 Qz170 Qz4f Qz67 Qz2ef Qzded Qz770 Qz479 Qz615 Qz60c.
Local Abbreviation body:=environment_message_cut.
Example environment_clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_floor_checked:output_tail_floor_check body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_fresh_checked:fr [] body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body fresh_mark clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach fresh_mark clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
cbn[fresh_mark]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f args tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA [] _ u environment_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(fresh_addr_inv env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:fixed_offset x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[fixed_offset];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(fixed_address x _ _ u p Off Lp)|].
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->transaction_request_invariant bo arr pl rows n bs cells m ->
fresh_target a=true ->preserves_phrase body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
End Qz1dcc.

Module Qz1dcd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import Qz784 Qz19bd Qz19d2 Qz19c0 Qze1 Qz19bf Qz19cd Qz2e9 Qz31e Qz19be Qz161e Qz1dca Qz479 Qz4f5 Qze0 Qz1197 Qz1623 Qz19ce Qze50 Qz10ff Qzfc.
Import alignment.
Import Qz1dcb Qz4a.
Import Qz19bf Qz19c0 Qz19bd Qz19be Qz161e Qz1643 Qz1010 Qzc14 Qz600 Qz3ad Qz3ac Qz333 Qz5bf Qz318 Qzfc Qz74 Qz170 Qz4f Qz67 Qz2ef Qzded Qz770 Qz479 Qz615 Qz60c Qz17c Qz1068 Qz10cb Qz378 Qz414 Qz416 Qz697 Qz41a Qz19cb Qzfd Qz9d Qz44f Qz7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz19cc Qz1dcc Qz1643 Qz1393.
Local Abbreviation body:=environment_message_cut.
Example sponge_keys_kept:forallb(fun k=>forallb(Qz17c.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow body)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark call_clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_writers_tracked:fw [] body=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->calls_here q f args ->dest_base f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n heap_limit.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body m(w2n h0)Cm HA [] q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Variables (st pad:word 64).
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n sponge_frontier<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

(* The sponge globals at every state reached from the cut body are those of m. *)
Lemma reached_sponge q u:reached body m q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* The memcpy destinations into al_keys: the access-list index premise, kept explicit. *)
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->exp_base d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma frozen_memcpy_site q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->memcpy_index_ok q args ->
preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma frozen_keccak_site q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n sponge_frontier)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

End FrozenWriters.
End Qz1dcd.

Module Qz1dce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz81 Qze1 Qz1010 Qz18 Qz5 Qz4f Qz1 Qz150 Qze3 Qz31e Qz1011 Qz16 Qz1d7b Qz1dc9 Qz77d Qz159 Qz2ac Qzc5b Qz18b6 Qz32a Qze0 Qz144e Qz600 Qzef Qz51 Qz67 Qz1019 Qz74 Qz76f Qz779 Qz42 Qz4f9 Qzf7 Qz161e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz19cd Qz19c0 Qz19bf Qz19bd Qzfe5 Qz2e9 Qzf7 Qz161e Qz13a3 Qz5be Qz31f Qz327 Qz318 Qze50 Qz1392 Qz479 Qz3ad Qz3ac Qz3ab Qzfe7 Qz76f Qz17a Qz606 Qz601 Qzfc Qz2ef Qz5bf Qz161b Qz1615.
Import Qz1dcb Qz1dcc Qz19d2 Qz784 Qz1dca.
Local Abbreviation body:=environment_message_cut.
Definition cut_builder:=before_mark mark_msg address_output_builder.
Definition after_rows:=before_mark mark_msg after_listed_rows.
Local Example cut_builder_code:cut_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites listed_write after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(bind_key(strlit "al_addrs"))listed_write body=
Some(DecCall(strlit "al_addrs") One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(excluded_entry listed_write Qz19c0.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(scalar_copy_destination en v (Var Local(strlit "al_addrs")) _ array M A Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);pose proof(mapped_preserved _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(listed_store_cursor _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact A]].
+ exists 0;split;[apply bind_same|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ listed_write Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=guest_table ->
reached body m listed_address_store u ->lreach body m listed_address_store u.
Proof.
intros Cm R;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body listed_write clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach listed_write clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0 (a:word 64):
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->w2n a<w2n h0 ->
reached body m listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u (proj1 M) Site)as Lex.
destruct cut_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia]) At eq_refl)as(hp & Heap & Lo & Hi).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val hp (proj1 Mm) eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply bind_same) ltac:(lia) Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->
transaction_request_invariant bo arr pl rows n bs cells m ->
preserves_phrase body m
(frozen bo arr pl rows n bs cells m h0)listed_address_store.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qze50.reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof At as Site.
unfold listed_address_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u listed_address_slot)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u (panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u listed_address_slot=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(Qz74.stores_above _ _ _ _ _ Range W a Low).
Qed.

Example remaining_environment_store:
filter(fun q=>environment_store q && negb(fresh_mark q)) environment_message_sites=[listed_address_store].
Proof. vm_compute;reflexivity. Qed.
Theorem environment_stores {F}(m:state 64 F)h bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h ->w2n h<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->
forall q,List.In q environment_message_sites ->environment_store q=true ->
preserves_phrase body m(frozen bo arr pl rows n bs cells m h)q.
Proof.
intros M H L I q Member Store;destruct(fresh_mark q)eqn:Fresh.
- destruct q;try discriminate Fresh;exact(Qz1dcc.frozen_fresh_store m h (proj1 M) H L bo arr pl rows n bs cells _ _ M I Fresh).
- assert(Only:List.In q (filter(fun q=>environment_store q && negb(fresh_mark q))environment_message_sites)).
{ apply filter_In;split;[exact Member|rewrite Store,Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[<-|[]];exact(ordinary_listed_store m h bo arr pl rows n bs cells M H L I).
Qed.
End Qz1dce.

Module Qz1dcf.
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
Import Qz781 Qz782 Qz1010 Qz5f3 Qz101c Qz1011 Qz1019 Qz32a Qz18b6 Qz19cc Qz19c0 Qz1197 Qz15e8 Qz161b Qzfe5 Qz42 Qz150.
Import Qz13a3 Qzf7 Qz19cd Qz19bd Qz161e Qz1e Qz1393 Qz1615 Qz600 Qz159 Qz144e Qzc5b Qz19ce Qz479.
Import Qz1dc8 Qz1dcb Qz1dcc Qz1dcd Qz1dce Qz19d2 Qz784.
Local Abbreviation body:=environment_message_cut.
Definition cut_key_tail:=before_mark mark_msg key_allocation_tail.
Definition cut_key_fields:=before_mark mark_msg fields_after_key_copies.
Example copy_binding:exists args,binding_before_sites(bind_key(strlit "al_keys"))key_copy_leaf body=
Some(DecCall(strlit "al_keys") One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While key_outer_guard key_outer_body)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites key_copy_leaf cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->has_word en(strlit "al_keys")keys ->w2n keys<=w2n heap_limit ->lreach cut_key_tail en(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(copy_leaf_in _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(assignment_state _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(copy_outer_site en _ u keys high);[|exact Loop].
split;[exact M|split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]|split]].
+ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|unfold key_cursor_room;change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->reached body m(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia]) Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val keys (proj1 Mm) eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site (set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(mapped_preserved _ _ _ _ Run Mm)|apply bind_same|exact Fit|exact Tail].
Qed.

Example ordinary_copy_sites:filter memcpy_site environment_message_sites=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->List.In q environment_message_sites ->calls_here q(strlit "memcpy")args ->
Qz1dcd.memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site environment_message_sites))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room V A N).
Qed.

Import Qz1643 Qz1626 Qz1615 Qz19bd Qz19bf Qz1623 Qze50.
Example environment_shapes:forallb site_shape environment_message_sites=true.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_message_frozen_frame {F}(start e a:state 64 F)h bo arr pl rows n bs cells st pad:
mapped start ->reached Qz1e.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
heap_ptr_at e h ->w2n h<=w2n heap_limit ->(exists c,cells c) ->
transaction_request_invariant bo arr pl rows n bs cells e ->
(forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) ->
keccak_scratch_layout e st pad sponge_frontier ->frozen bo arr pl rows n bs cells e h a.
Proof.
intros M At Path H L Cells Ie Sp Lay;pose proof(path_mapped _ _ _ _ M At)as Me.
apply(environment_message_frozen start e bo arr pl rows n bs cells h a M Cells At Path Ie H L).
- exact(environment_stores e h bo arr pl rows n bs cells Me H L Ie).
- intros q f args Member [->| ->] Here;pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q) in Good;try exact Member.
+ exact(Qz1dcd.frozen_memcpy_site e h bo arr pl rows n bs cells Me H L Ie q args Good Here
(ordinary_copy_indices e h q args Me H L Member Here)).
+ exact(Qz1dcd.frozen_keccak_site e h bo arr pl rows n bs cells Me H L Ie Sp st pad Lay q args Good Here).
Qed.
End Qz1dcf.

Module Qz1dd0.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz15e7 Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz784.
Example ordinary_init_exclusion:
forallb(excluded_entry environment_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b (s dest:state 64 F) p:
code s=guest_table ->environment_mark(Seq a b)=false ->excludes_site environment_mark before_digit_output_calls a=true ->environment_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import Qz927 Qz8e8 Qz159.

Import Qze3.
Theorem initialized_environment_sponge_after {F}(s u:state 64 F)(target:prog 64)(last:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1e.entry_call s environment_allocation u ->reached environment_allocation u target last ->
keccak_scratch_layout last sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path More;set(p:=environment_allocation)in *.
assert(Mark:environment_mark p=true)by reflexivity.
destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_ordinary_workspaces first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge target last (reached_trans _ _ _ _ _ _ T3 More))as Layout.
exact Layout.
Qed.
Theorem initialized_environment_sponge {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1e.entry_call s environment_allocation u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof. intros M B R;exact(initialized_environment_sponge_after s u environment_allocation u M B R(reached_root _ _)). Qed.

Import Qz1dcf Qz19d2 Qz1dcb Qz161d Qzf7 Qze0 Qz1744 Qz1615 Qz1643 Qz1393 Qz19bf.





Import Qz4a Qz670 Qzd4 Qze50 Qz1623.
Theorem environment_anchor_geometry {F}(start e a:state 64 F)bo arr pl rows n bs cells:
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=F) in
mapped start ->base_addr start=n2w sourceBase ->(exists c,cells c) ->
reached Qz1e.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
w2n sponge_frontier<=w2n pl ->w2n bs<=w2n bo ->block_header_floor e bs (w2n sponge_frontier) ->inv e ->
exists mv,heap_ptr_at a mv /\w2n mv<=w2n heap_limit /\inv a /\
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) /\
keccak_scratch_layout a sponge_state_address sponge_pad_address sponge_frontier /\
(forall h,heap_ptr_at e h ->w2n h<=w2n mv).
Proof.
intros inv M B Cells At Path Pl Bs Fl Ie.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(path_mapped _ _ _ _ Me R)as Ma;pose proof(reached_byte_order _ _ _ _ R)as Ba.
destruct(transaction_environment_heap start e environment_allocation M B eq_refl At)as(h & H & _ & L & _).
assert(Flo:forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x).
{ intros c x C Read;exact(prefix_catalog_read_floor e h bs pl rows n bo arr c _ H (proj2 Ie c C) Pl Bs Fl x Read). }
pose proof(environment_message_frozen_frame start e a h bo arr pl rows n bs cells _ _ M At Path H L Cells Ie Flo
(initialized_environment_sponge start e M B At))as Fa.
pose proof(frozen_inv bo arr pl rows n bs cells e h Cells Me Ie H a Ma Ba Fa)as Ia.
destruct(frozen_core_at bo arr pl rows n bs cells e h a Ma Ba Fa)as(_ & _ & (mv & Top & Grows & Lim) & Reads & _).
exists mv;split;[exact Top|split;[exact Lim|split;[exact Ia|split;[|split;[exact(initialized_environment_sponge_after start e msg_node a M B At R)|]]]]].
2:{ intros hh HH;unfold heap_ptr_at in HH,H;rewrite H in HH;injection HH as <-;exact Grows. }
assert(FaH:block_header_floor a bs (w2n sponge_frontier)).
{ apply(header_floor_frame e a bs _);[|exact Fl].
destruct Cells as(c & C);pose proof(proj2 Ie c C)as(_ & _ &(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
intros off Fit;unfold gas_cell;apply(Reads c _ C);apply read_block;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hh);lia);lia. }
intros c x C Read;exact(prefix_catalog_read_floor a mv bs pl rows n bo arr c _ Top (proj2 Ia c C) Pl Bs FaH x Read).
Qed.
End Qz1dd0.

Module Qz1dd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzab5 Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import alignment.
Import Qz54 Qz335 Qz64c Qz76 Qz679 Qz1c49 Qzddd.
Theorem optional_return_table_frame {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,heap_ptr_at z hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
exists stop,table_heap_frame z t hp stop.
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Align Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_empty")_ Call)
as(pc & ls' & rt & rv & z' & (vs & Args & Look & Nz) & Body & Frame & Local).
rewrite(proj1 M)in Look.
assert(Empty:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Empty in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate Look].
assert(Ali:@credit_effect aligned_heap_global F (function_body guestFn_acct_empty)).
{ set(fns:=add_arena_routine allocator_only (strlit "acct_new")).
refine(credit_check_sound _ unrelated_heap_alignment fns _ (function_body guestFn_acct_empty) ltac:(vm_compute;reflexivity)).
exact(@extend_credit_env aligned_heap_global unrelated_heap_alignment F allocator_only(strlit "acct_new")allocator_aligned_heap). }
destruct(Ali (set_locals ls'(dec_clock b)) z' _ M (ex_intro _ hp(conj Hp Align))Body Logic.I)as(h & P & Al).
assert(P':heap_ptr_at u h)by(change(heap_ptr_at(state_frame u)h);rewrite Frame;exact P).
unfold heap_ptr_at in H,P';rewrite H in P';injection P' as <-.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exists stop;constructor;try assumption;try reflexivity.
+ pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys.
specialize(Keys (strlit "bs") (or_introl eq_refl));apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,b)(proj1 M)Key _ _ Call).
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call).
+ intros a Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia.
- exists hp;constructor;try assumption;try reflexivity;lia.
Qed.
End Qz1dd1.

Module Qz1dd2.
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
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Import Qz19c8 Qz392 Qz38e.
Import Qz19c9 Qz38d.
Import Qz19ca Qz41b.
Import Qz19cb.
Import Qz1d7d Qz40 Qz2cb.
Import Qz44f.



Definition creation_sender_frame {F}(start:state 64 F):=forall s aa ak hp,
reached Qz1e.entry_call start create_branch s ->has_word s(strlit "aa")aa ->has_word s(strlit "ak")ak ->
heap_ptr_at s hp ->destination_tables s aa ak hp ->forall vs pc ls rt result z,
extra.OPT_MMAP(eval s)[loc "sender"]=Some vs ->lookup_code(code s)(strlit "get_account")vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->
forall a,w2n aa<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory s a.
End Qz1dd2.

Module Qz1dd3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz334 Qz3ab.
Import Qz4f5 Qz55 Qz8f.
Definition sender_tx_table (off:N):exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition sender_record_read:=panLang.Call(Some(None,None))(strlit "htab_set")[sender_tx_table 8;loc "addr";Const(n2w 1)]:prog 64.
Definition sender_overlay_args:=[sender_tx_table 16;loc "addr"].
Example sender_lookup_reads:arithmetic_reader 8(strlit "htab_get")=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1dd3.

Module Qz1dd4.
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
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Import Qz19c8 Qz392 Qz38e.
Import Qz19c9 Qz38d.
Import Qz19ca Qz41b.
Import Qz19cb.
Import Qz1d7d Qz40 Qz2cb.
Import Qz44f.

Import Qz1dd2 Qz1dd3 Qzab5.
Import Qz184 Qz14e Qz70b Qz70e Qz10cb.


Lemma sender_tx_table_read {F}(s:state 64 F) ts off tab:FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
leaf_table_slot s ts off tab ->eval s(sender_tx_table off)=Some(ValWord tab).
Proof.
intros Ptr [Dom W];unfold gas_cell in W;change(eval s(panLang.Load One(gas_addr(strlit "ts")off))=Some(ValWord tab)).
cbn [eval];rewrite(gas_address_eval s _ ts off Ptr);cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _) as[Yes|No];[rewrite W;reflexivity|contradiction].
Qed.
End Qz1dd4.

Module Qz1dd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz334 Qz3ab.
Import Qz548 Qz541 Qz17f Qz14a Qz546 Qz14b Qz50 Qz68 Qz42 Qz81.
Import Qz54 Qz70a Qz591 Qz56f Qz151 Qz184 Qz166 Qz152 Qz4d Qz18a Qz544.
Import Qz70b Qz514 Qz189.
Import Qz378 Qz535 Qz14e Qzd4.
Import alignment byte.
Import Qz10cb Qz51e Qz549 Qz532.
Definition sender_search_cells (tab keys stride nodes key:word 64)(live:word 64->Prop)(a:word 64):Prop:=
(exists i,In i [0;8;32;40;56] /\a=(tab+n2w i)%w) \/
(exists j off,live j /\In off [8;16;24] /\a=node_field_word nodes j(n2w off)) \/
(exists i,i<20 /\a=byte_align(key+n2w i)%w) \/
(exists j i,live j /\i<20 /\a=byte_align(sender_leaf_key keys stride j+n2w i)%w).
Definition sender_search_view {F}(s:state 64 F) tab keys stride nodes root key live tag (accept:word 64->word 64->Prop):=
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 root /\ordered_nodes s nodes(n2w 160)live tag /\live root /\
forall leaf,live leaf ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=n2w 160)root leaf ->
leaf<>n2w 0 /\~different_keys s(sender_leaf_key keys stride leaf)key 20 /\accept nodes leaf.
Lemma sender_search_view_index {F}(s:state 64 F) tab keys stride nodes root key live tag accept:
sender_search_view s tab keys stride nodes root key live tag accept ->resident_sender_index s tab key accept.
Proof. intros V;exists keys,stride,nodes,root,live,tag;exact V. Qed.
Lemma sender_search_frame {F}(s t:state 64 F) tab keys stride nodes root key live tag accept:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,sender_search_cells tab keys stride nodes key live a ->memory t a=memory s a) ->
sender_search_view s tab keys stride nodes root key live tag accept ->sender_search_view t tab keys stride nodes root key live tag accept.
Proof.
intros Dom Endian Keep (Size & Stride & Keys & Ns & Root & Order & Top & Member).
assert(Header:forall i v,In i [0;8;32;40;56] ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v Listed [D W];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|left;exists i;auto]]. }
assert(Nodes:forall j off,live j ->In off [8;16;24] ->memory t(node_field_word nodes j(n2w off))=memory s(node_field_word nodes j(n2w off))).
{ intros j off J O;apply Keep;right;left;exists j,off;auto. }
assert(Field:forall j off val,live j ->In off [8;16;24] ->valid_field s nodes j off val ->valid_field t nodes j off val).
{ intros j off val Live L [W D];split;[unfold node_link;rewrite Nodes by assumption;exact W|rewrite Dom;exact D]. }
assert(Tree:ordered_nodes t nodes(n2w 160)live tag).
{ intros j Live;destruct(Order j Live)as(V & B & Kids);split;[apply Field;[exact Live|cbn;tauto|exact V]|split;[exact B|]].
intros Diff;destruct(Kids Diff)as(l & h & L & H & Rest);exists l,h;split;[apply Field;[exact Live|cbn;tauto|exact L]|split;[apply Field;[exact Live|cbn;tauto|exact H]|exact Rest]]. }
assert(Query:forall i,i<20 ->loaded_byte t(key+n2w i)%w=loaded_byte s(key+n2w i)%w).
{ intros i Small;unfold loaded_byte,mem_load_byte;rewrite Dom,Endian,Keep;[reflexivity|right;right;left;exists i;auto]. }
assert(Walk:forall j leaf,lookup_path(lookup_next t nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf ->live j ->
lookup_path(lookup_next s nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf).
{ intros j leaf Path;induction Path as[j Stop|j c leaf Go Step Path IH];intros J;[constructor;exact Stop|].
destruct(Order j J)as(_ & Bound & Kids).
assert(Branch:tag j<>n2w 160)by(intro Eq;apply Go;right;exact Eq).
destruct(Kids Branch)as(l & h & [L _] & [H _] & Ll & Lh & _).
assert(Bits:w2n(tag j)/8<20).
{ change(w2n(tag j)<=160)in Bound;assert(w2n(tag j)<>160)by(intro Eq;apply Branch;rewrite <-(n2w_w2n(tag j)),Eq;reflexivity);lia. }
unfold lookup_next,key_bit in Step;rewrite Query in Step by exact Bits.
destruct(loaded_byte s(key+n2w(w2n(tag j)/8))%w)as[x|]eqn:X in Step;[|discriminate].
cbn[option_map]in Step;destruct(byte_hit (w2n x) (w2n(tag j) mod 8))eqn:Bit in Step;
unfold node_word in Step;rewrite Nodes in Step by(exact J||cbn;tauto);unfold node_link in L,H;rewrite ?L,?H in Step;injection Step as <-.
all: eapply path_edge;[exact Go|unfold lookup_next,key_bit;rewrite X;cbn[option_map];rewrite Bit;unfold node_word;rewrite L||rewrite H;reflexivity|apply IH;assumption]. }
unfold sender_search_view;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split;[exact Tree|split;[exact Top|]]]]]]].
intros j J Path;destruct(Member j J (Walk root j Path Top))as(NZ & Equal & Perm);split;[exact NZ|split;[|exact Perm]].
intros(i & x & y & Bound & X & Y & Diff);apply Equal;exists i,x,y;rewrite Query in Y by exact Bound.
unfold loaded_byte,mem_load_byte in X;rewrite Dom,Endian,Keep in X by(right;right;right;exists j,i;auto);auto.
Qed.
End Qz1dd5.

Module Qz1dd6.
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
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Import Qz19c8 Qz392 Qz38e.
Import Qz19c9 Qz38d.
Import Qz19ca Qz41b.
Import Qz19cb.
Import Qz1d7d Qz40 Qz2cb.
Import Qz44f.

Import Qz1dd2 Qz1dd3.
Import Qz184 Qz14e Qz70b Qz70e Qz10cb.
Import Qz1dd4 Qzab5.
Import Qz1dd5.
Import Qz70d.
Definition sender_protected_pair {F}(s:state 64 F) (key:word 64)(protect:word 64->Prop):=
exists ts readtab overlay rk rs rn rr rl rt ok os on_ oroot ol ot,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\leaf_table_slot s ts 8 readtab /\leaf_table_slot s ts 16 overlay /\
sender_search_view s readtab rk rs rn rr key rl rt
(fun n i=>let lane:=node_field_word n i(n2w 8) in memory s lane=Word(n2w 1) \/ ~protect lane /\lane<>(ts+n2w 16)%w /\~sender_search_cells overlay ok os on_ key ol lane) /\
sender_search_view s overlay ok os on_ oroot key ol ot (fun _ _=>True).
Lemma sender_protected_read_hit {F}(s en u:state 64 F) key (protect:word 64->Prop):
mapped s ->mapped en ->has_word en(strlit "addr")key ->memory en=memory s ->globals en=globals s ->be en=be s ->
sender_protected_pair s key protect ->evaluate(sender_record_read,en)=(None,u) ->
globals u=globals en /\(forall a,protect a ->memory u a=memory en a) /\
(forall args ls result z,extra.OPT_MMAP(eval u)sender_overlay_args=Some args ->
lookup_code guest_table(strlit "htab_get")args=Some(function_body guestFn_htab_get,(ls,Comb[One;One])) ->
evaluate(function_body guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return result),z) ->
exists value,result=panSem.RStruct[ValWord(n2w 1);value]).
Proof.
intros M Me Key Mem Globals Endian Pair Write.
destruct Pair as(ts & readtab & overlay & rk & rs & rn & rr & rl & rt_ & ok & os & on_ & oroot & ol & ot &
Ts & [D8 W8] & [D16 W16] & Read & Overlay).
assert(Dom:memaddrs en=memaddrs s).
{ rewrite(proj2 Me);symmetry;exact(proj2 M). }
assert(Gts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord ts)) by(rewrite Globals;exact Ts).
assert(R8:eval en(sender_tx_table 8)=Some(ValWord readtab)).
{ apply(sender_tx_table_read en ts 8 readtab Gts);split;[rewrite Dom;exact D8|unfold gas_cell;rewrite Mem;exact W8]. }
destruct(evaluate_invariants _ _ _ _ Write) as(DomU & _ & EndU & _).
destruct(ordinary_call_exit _ _ _ _ _ Write Logic.I) as(args & pc & ls & rt & val & z & A & L & SetRun & _ & ->).
change(extra.OPT_MMAP(eval en)[sender_tx_table 8;loc "addr";Const(n2w 1)]=Some args) in A;cbn [extra.OPT_MMAP] in A.
change(eval en(loc "addr")=Some(ValWord key)) in Key;rewrite R8,Key in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetRun with evaluate(_,?st)=_=>set(entry:=st) in * end.
lazymatch type of Read with sender_search_view _ _ _ _ _ _ _ _ _ ?accept =>
assert(View:sender_search_view entry readtab rk rs rn rr key rl rt_ accept)
by(apply(sender_search_frame s entry _ _ _ _ _ _ _ _ _ Dom Endian);[intros a _;exact(f_equal(fun m=>m a)Mem)|exact Read]) end.
pose proof(sender_search_view_index _ _ _ _ _ _ _ _ _ _ View)as Index.
destruct(resident_sender_set_exact entry z readtab key (Word(n2w 1)) val _ Me eq_refl eq_refl eq_refl Index SetRun)
as(G & nodes & leaf & Lane & New & Keep).
assert(Stable:forall a,protect a \/ a=(ts+n2w 16)%w \/sender_search_cells overlay ok os on_ key ol a ->memory z a=memory s a).
{ intros a Watched;destruct(classical_dec(a=node_field_word nodes leaf(n2w 8)))as[->|Apart].
- destruct Lane as[Old|(Low & Miss & Sep)];[exact(eq_trans New(eq_sym Old))|].
destruct Watched as[Pr|[E|Cell]];contradiction.
- rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem). }
split;[exact G|split].
- intros a Pr;rewrite Mem;apply Stable;left;exact Pr.
- intros qs qls result done_ QA QL Query.
set(after:=set_locals(locals en)z) in *.
assert(Over:sender_search_view after overlay ok os on_ oroot key ol ot (fun _ _=>True)).
{ apply(sender_search_frame s after _ _ _ _ _ _ _ _ _ (eq_trans DomU Dom)(eq_trans EndU Endian));[|exact Overlay].
intros a Cell;apply Stable;right;right;exact Cell. }
assert(R16:eval after(sender_tx_table 16)=Some(ValWord overlay)).
{ apply(sender_tx_table_read after ts);[change(globals after) with(globals z);rewrite G;exact Gts|].
split;[rewrite DomU,Dom;exact D16|change(memory z(ts+n2w 16)%w=Word overlay);rewrite Stable by (right;left;reflexivity);exact W16]. }
change(extra.OPT_MMAP(eval after)[sender_tx_table 16;loc "addr"]=Some qs) in QA;cbn [extra.OPT_MMAP] in QA.
change(eval after(loc "addr")=Some(ValWord key)) in Key;rewrite R16,Key in QA;injection QA as <-.
assert(Fg:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in QL;rewrite Fg in QL;destruct(_ && _)%bool in QL;[injection QL as <-|discriminate QL].
lazymatch type of Query with evaluate(_,?st)=_=>apply(resident_sender_lookup st done_ overlay key result (mapped_preserved _ entry _ _ SetRun Me) eq_refl eq_refl (sender_search_view_index after _ _ _ _ _ _ _ _ _ Over) Query) end.
Qed.
Import Qz1dd3 Qz4f5.
Theorem optional_sender_hit_full {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
exists u vs ls rv z,evaluate(sender_record_read,s)=(None,u) /\extra.OPT_MMAP(eval u)sender_overlay_args=Some vs /\
lookup_code guest_table(strlit "htab_get")vs=Some(function_body guestFn_htab_get,(ls,Comb[One;One])) /\
evaluate(function_body guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
(forall value,rv=panSem.RStruct[ValWord(n2w 1);value] ->ret=value /\memory_globals t=memory_globals u).
Proof.
intros C Run;destruct(returning_sequence sender_record_read _ _ _ _ eq_refl Run) as(u & Write & Read).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Read) as(vs & pc & ls & rt & rv & z & last & A & L & Get & Tail & ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Write) C) as Cu;rewrite Cu in L.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists u,vs,ls,rv,z;split;[exact Write|split;[exact A|split;[exact L|split;[exact Get|]]]].
intros value ->.
pose proof(arithmetic_reader_sound 8 (strlit "htab_get") sender_lookup_reads vs _ ls _ L (set_locals ls(dec_clock u)) z _ Cu Get) as Data.
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail.
cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;rewrite(evaluate_eqn(panLang.Return _)) in Tail;cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;destruct(_<=?_) in Tail;[injection Tail as -> <-|discriminate Tail];split;[reflexivity|exact Data].
Qed.
End Qz1dd6.

Module Qz1dd7.
Import finite_map alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzab5 Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import alignment.
Import Qz54 Qz335 Qz64c Qz76 Qz679 Qz1c49 Qzddd.
Import Qz109b Qz1dd1 Qz1dd6 Qz1393 Qz1dd3 Qz1dd5 Qze50 Qz19bf Qz19d2 Qz13a3.
Definition creation_globals:=strlit "keccak_st"::strlit "keccak_pad"::decoder_catalog_globals.
Example empty_keeps_creation_globals:forallb(fun k=>forallb(Qz17c.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)creation_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem optional_return_globals {F}(s t:state 64 F)ret args ls result z:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)[loc "addr"]=Some args ->lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) ->
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->
forall k,List.In k creation_globals ->FLOOKUP(globals t)k=FLOOKUP(globals z)k.
Proof.
intros M Run A L Get k Member;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls' & rt & val & mid & last & Args & Look & Call & Tail & ->).
assert(vs=args)by congruence;subst vs;rewrite(proj1 M),L in Look;inversion Look;subst pc ls' rt.
change(evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid)) in Call;rewrite Get in Call;inversion Call;subst val mid.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Ec)| ->];[|reflexivity].
pose proof empty_keeps_creation_globals as Keys;apply List.forallb_forall with(x:=k) in Keys;[|exact Member];apply Bool.andb_true_iff in Keys as(C & Good).
exact(run_keeps_key _ _ C (empty_sender_call,b)(proj1(mapped_preserved _ _ _ _ Get M))Good _ _ Ec).
Qed.
Theorem account_overlay_frame {F}(s t:state 64 F)ret key hp protect:
mapped s ->has_word s(strlit "addr")key ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sender_protected_pair s key protect ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) /\
(forall a,protect a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall k,List.In k creation_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Key Hp Al Fit Pair Run.
destruct(optional_return_table_frame s t ret M Run)as(args & ls & r & z & A & L & Get & Post).
pose proof(optional_return_globals s t ret args ls r z M Run A L Get)as G.
cbn [extra.OPT_MMAP]in A;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in A;injection A as <-.
assert(Fo:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fo in L;destruct(_ && _)%bool in L;[injection L as <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(optional_sender_hit_full en z r(proj1 M)Get)as(u & qs & qls & rv & zq & Mark & QA & QL & Query & Hit).
destruct(sender_protected_read_hit s en u key protect M M Addr eq_refl eq_refl eq_refl Pair Mark)as(Gu & Older & Found).
destruct(Found qs qls rv zq QA QL Query)as(value & ->).
destruct(Hit value eq_refl)as(_ & Ez).
assert(Gz:globals z=globals s)by(exact(eq_trans(f_equal snd Ez)Gu)).
destruct(Post hp ltac:(unfold heap_ptr_at;rewrite Gz;exact Hp)Al Fit)as(stop & [_ Top Al' Span _ _ _ _ End]).
split;[exists stop;auto|split].
- intros a Pr Lo;rewrite End by exact Lo;rewrite(f_equal fst Ez : memory z=memory u);exact(Older a Pr).
- intros k In;rewrite(G k In),Gz;reflexivity.
Qed.

Import Qz1643 Qz19cc Qz1615 Qz81.
Definition creation_watched {F}(m:state 64 F)h0 bs pl rows n bo arr(cells:word 64->Prop)(a:word 64):=
w2n h0<=w2n a \/exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a.
Theorem creation_call_from_sender_pair {F}(m u:state 64 F)h0 bo arr pl rows n bs cells minimum key:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
has_word u(strlit "sender")key ->sender_protected_pair u key(creation_watched m h0 bs pl rows n bo arr cells) ->
creation_call_at m h0 bo arr pl rows n bs cells u minimum.
Proof.
intros H0 Im Name Pair t b ls rt val(vs & Args & Look & Tick)Run Cut Mu Bu Pu hu Hu Au Lu.
cbn [extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key)) in Name;rewrite Name in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(account_overlay_frame en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top & Top & Al & Span) & W & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Core.
assert(Low:w2n h0<=w2n hu).
{ destruct Core as(_ & _ & (h & Old & Range) & _);unfold heap_ptr_at in Hu,Old;rewrite Hu in Old;injection Old as <-;lia. }
split.
- apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Core).
+ exact(mapped_preserved _ _ _ _ Run Mu).
+ exact(eq_trans Bt Bu).
+ exists top;split;[exact Top|lia].
+ intros a Rd;destruct Rd as(c & C & R);apply(W a (or_intror(ex_intro _ c(conj C R)))).
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a C R);lia.
+ intros k K;exact(G k (or_intror(or_intror K))).
- split;[intros a Lo;apply(W a (or_introl Lo))|split;[exists top;auto|]].
exact(conj D(conj Bt(conj(G _ (or_introl eq_refl))(G _ (or_intror(or_introl eq_refl)))))).
Qed.

Lemma resident_lookup_word {F}(u:state 64 F) key minimum x:
mapped u ->has_word u(strlit "sender")key ->sender_protected_pair u key (fun a=>a=x) ->
creation_lookup_word u minimum x.
Proof.
intros Mu Name Pair t b ls rt val(vs & Args & Look & Tick)Run Cut hu Hu Au Lu Below.
cbn [extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key)) in Name;rewrite Name in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(account_overlay_frame en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top & Top & Al & Span) & W & G).
exact(W x eq_refl Below).
Qed.
End Qz1dd7.

Module Qz1dd8.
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
Import Qz7c1 Qz8d4.
Import Qz603 Qz605 Qz19ce Qz5bb.
Definition precompile_install_mark(p:prog 64):=match p with
|panLang.Call(Some(Some(Global,k),None)) f _=>bool_decide(k=precompile_global) && bool_decide(f=strlit "alloc")
|_=>false end.
Example precompile_floor_checks:
forallb(excluded_entry precompile_install_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry precompile_install_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_array_install {F} a b (s dest:state 64 F) p:
code s=guest_table ->precompile_install_mark(Seq a b)=false ->excludes_site precompile_install_mark early_calls a=true ->precompile_install_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 precompile_floor_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem precompile_install_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
precompile_install_mark p=true ->reached Qz1e.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_array_install first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_array_install sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_array_install sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ precompile_install_mark (proj2 precompile_floor_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.

Lemma warming_allocation_origin:aa_node=bind_addresses.
Proof. reflexivity. Qed.
Theorem precompile_below_aa {F}(start sn:state 64 F) tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start aa_node sn ->heap_ptr_at sn tab ->
exists base,FLOOKUP(globals sn)precompile_global=Some(ValWord base) /\w2n base+360<=w2n tab.
Proof.
intros M B At H;rewrite warming_allocation_origin in At.
destruct(source_address_allocation start sn M B At)as(base & P & hp & Top & R).
unfold heap_ptr_at in H;rewrite H in Top;injection Top as <-;exists base;split;[exact P|lia].
Qed.
End Qz1dd8.

Module Qz1dd9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz8b9 Qz1dd8 Qz19ce Qz5bb Qz603 Qz604 Qz605 Qz5be Qz17c Qz44f Qz41a Qz5bc Qz1c6 Qz18 Qz3ab Qz159 Qz2ef Qz2ac Qz13a9 ProtectedGlobal Qz50c.
Example before_aa_fork:forallb(excluded_entry address_mark fork_startup)(functions guestAst)=true /\
init_spine address_mark fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\address_mark aa_node=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem aa_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start aa_node s ->
exists u v ret last,reached Qz1e.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last aa_node s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_aa_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main aa_node s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz1e.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal (@globals 64 F) Frame)|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]].
Qed.

Lemma returned_precompile_floor {F}(start u v:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start fork_code u ->
evaluate(fork_code,u)=(Some(panSem.Return ret),v) ->
exists base,FLOOKUP(globals v)precompile_global=Some(ValWord base) /\w2n sponge_frontier<=w2n base.
Proof.
intros M B At Run;pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite(split_sequence_evaluate 2 fork_code u)in Run;change(evaluate(Seq fork_prefix(snd(split_sequence 2 fork_code)),u)=(Some(panSem.Return ret),v))in Run.
destruct fork_effects as(P & Suf & Safe & Flow & Shape);rewrite Shape in Run.
destruct(returning_sequence _ _ _ _ _ Flow Run)as(mid & Before & Rest).
destruct(returning_sequence array_install fork_suffix mid v ret eq_refl Rest)as(last & Alloc & Tail).
pose proof(split_sequence_tail 2 fork_code u mid Before)as Into;rewrite Shape in Into.
assert(Site:reached Qz1e.entry_call start array_install mid).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ At Into)|apply seq_left_run]. }
destruct(precompile_install_floor start mid array_install M B eq_refl Site)as(base & Hp & Low & High).
assert(A:evaluate(allocate_global_bytes precompile_global 360,mid)=(None,last))by(rewrite evaluate_eqn in Alloc|-*;exact Alloc).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(allocate_global_layout mid last precompile_global 360 base (proj1 Mm) Hp High eq_refl A)as(_ & _ & _ & G).
assert(Ptr:FLOOKUP(globals last)precompile_global=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
exists base;split;[|exact Low].
rewrite(run_keeps_key _ _ (proj1(proj2(proj2 fork_site_checked)))(fork_suffix,last) (proj1(mapped_preserved _ _ _ _ Alloc Mm)) Safe _ _ Tail);exact Ptr.
Qed.
Theorem ordinary_precompile_seed {F}(start sn:state 64 F)tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start aa_node sn ->heap_ptr_at sn tab ->
exists base,FLOOKUP(globals sn)precompile_global=Some(ValWord base) /\w2n sponge_frontier<=w2n base /\w2n base+360<=w2n tab.
Proof.
intros M B Site Hp.
destruct(aa_after_fork start sn(proj1 M)Site)as(u & v & ret & last & At & Run & G & Path & Cl).
destruct(returned_precompile_floor start u v ret M B At Run)as(base & Ptr & Low).
destruct fork_site_checked as(_ & _ & Safe & Post).
assert(P:FLOOKUP(globals sn)precompile_global=Some(ValWord base))by(rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ Cl Post Path)),G;exact Ptr).
destruct(precompile_below_aa start sn tab M B Site Hp)as(b & Pb & Hi);rewrite P in Pb;injection Pb as <-.
exists base;auto.
Qed.

Theorem precompile_warming_region {F}(start sn s1:state 64 F)tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start aa_node sn ->heap_ptr_at sn tab ->
reached aa_node sn aa_cont s1 ->
exists base,FLOOKUP(globals s1)precompile_global=Some(ValWord base) /\w2n sponge_frontier<=w2n base /\w2n base+360<=w2n tab.
Proof.
intros M B At Hp To;destruct(ordinary_precompile_seed start sn tab M B At Hp)as(base & P & Bounds).
destruct(aa_after_fork start sn(proj1 M)At)as(u & v & ret & last & _ & _ & _ & Path & C).
destruct fork_site_checked as(_ & _ & Safe & Post).
exists base;split;[|exact Bounds].
rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ C Post (reached_trans _ _ _ _ _ _ Path To))).
rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ C Post Path))in P;exact P.
Qed.
End Qz1dd9.

Module Qz1dda.
Import Base Classical.
Import words.
Import panSem.
Import Qz1656 Qz1643 Qz19bf Qz1393 Qzc08 Qzd5b Qz159 Qz81 Qz4f Qzc0c Qz10e4 Qz15f0 Qz10e0 Qz6a5 Qz6aa Qz670 Qz1620 Qz1615 Qz18.
Open Scope N_scope.

Theorem frozen_receipt_rows {F}(s t:state 64 F)hp bs pl rows n bo arr ws (cells:word 64->Prop):
mapped s ->mapped t ->be t=be s ->heap_ptr_at s hp ->cells ws ->
prior_withdrawal_catalog s bo arr pl rows n bs ws ->block_receipt_rows s bs bo arr ->
frozen bo arr pl rows n bs cells s hp t ->block_receipt_rows t bs bo arr.
Proof.
intros M Mt Byte H Ws Cat Sep Fr.
destruct(frozen_core_at bo arr pl rows n bs cells s hp t Mt Byte Fr)as(_ & _ & _ & Reads & _).
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Mt),(proj2 M);reflexivity).
destruct Cat as(_ & _ & (h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _) & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
pose proof(ProofBatch0070.Qz15f0.append_block_slots s t bs hp items ltac:(lia) Dom
(fun a Inside=>Reads ws a Ws (read_block s hp bs pl rows n bo arr ws a Inside)) Bind)as Bt.
assert(G:instance_group t hp(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp hp _ items Group (N.le_refl _) Dom Byte).
intros item b len a I Seg Cell;apply(Reads ws a Ws);eapply read_table;
[exact(proj1(proj1 Group item I))|exact Seg|exact Cell|left;exists log,buf,items;auto]. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(bound_instance_list_unique t top hp bs _ xs items Slots Bt Ready (fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind (fun q I=>proj1(proj1 Group q I))).
Qed.
End Qz1dda.

Module Qz1ddb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import Qz784 Qz19bd Qz19d2 Qz19c0 Qze1 Qz19bf Qz19cd Qz2e9 Qz31e Qz19be Qz161e Qz1dca Qz479 Qz4f5 Qze0 Qz1197 Qz1623 Qz19ce Qze50 Qz10ff Qzfc.
Import alignment.
Import Qz1dcb Qz4a.
Import Qz19bf Qz19c0 Qz19bd Qz19be Qz161e Qz1643 Qz1010 Qzc14 Qz600 Qz3ad Qz3ac Qz333 Qz5bf Qz318 Qzfc Qz74 Qz170 Qz4f Qz67 Qz2ef Qzded Qz770 Qz479 Qz615 Qz60c Qz17c Qz1068 Qz10cb Qz378 Qz414 Qz416 Qz697 Qz41a Qz19cb Qzfd Qz9d Qz44f Qz7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz19cc Qz1dcc Qz1643 Qz1393.
Local Abbreviation body:=environment_message_cut.
Import Qz1dcf Qz1dcd Qz1dce Qz55 Qze50 Qz19bf Qz1623 Qz19bd Qz1dca.
Section Words.
Context {F:Type}(m:state 64 F)(h st pad word:word 64).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h.
Hypothesis L0:w2n h<=w2n heap_limit.
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Hypothesis Above:w2n sponge_frontier<=w2n word.
Hypothesis Below:w2n word+8<=w2n h.
Local Abbreviation P:=(fun t=>memory t word=memory m word).
Lemma word_same (u t:state 64 F):memory_globals t=memory_globals u ->P u ->P t.
Proof. intros E;cbv beta;rewrite(f_equal fst E:memory t=memory u);auto. Qed.
Lemma word_memcpy q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->
Qz1dcd.memcpy_index_ok m q args ->preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
cbv beta;rewrite(Keep word Below);exact Pu.
Qed.
Lemma word_keccak q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(Qz1dcd.reached_sponge m Mm st pad Layout q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad (fun a=>a=word)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a ->;change(w2n sponge_frontier)with 2701132496 in Above;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])
Run)as Keep.
cbv beta;rewrite(Keep word eq_refl);exact Pu.
Qed.
Lemma word_stores q:List.In q environment_message_sites ->environment_store q=true ->preserves_phrase body m P q.
Proof.
intros Member Store;destruct q;try discriminate Store.
intros u r t At Pu Run Flow;pose proof(path_mapped _ _ _ _ Mm At)as Mu.
assert(Dest:exists dst,eval u e=Some(ValWord dst) /\w2n h<=w2n dst).
{ destruct(fresh_target e)eqn:Fresh.
- exact(fresh_store_base m h (proj1 Mm) H0 L0 e e0 u At Fresh).
- assert(Only:List.In (panLang.Store e e0)(filter(fun q=>environment_store q && negb(fresh_mark q))environment_message_sites)).
{ apply filter_In;split;[exact Member|rewrite Store;cbn[fresh_mark];rewrite Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[Eq|[]];injection Eq as <- <-.
exact(Qz1dce.listed_store_above m u h word Mm H0 L0 ltac:(lia) At). }
destruct Dest as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e0)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
cbn[memory set_memory];rewrite(Qz74.stores_above _ _ _ _ _ Lo W word ltac:(lia));exact Pu.
Qed.
End Words.

Import Qz4f5 Qzfc Qz161e Qz19be Qz19c0 Qz19ce Qz19cd Qz2e9 Qze0 Qz600 Qz3ad Qz784.
Definition tracked_allocator_site q:=match q with
|DecCall _ _ f _ _|Call _ f _=>negb(allocator_site f) || tracked_observer q|_=>true end.
Example environment_allocators_tracked:forallb tracked_allocator_site environment_message_sites=true.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_message_word {F}(m a:state 64 F)h st pad x:
mapped m ->heap_ptr_at m h ->w2n h<=w2n heap_limit ->keccak_scratch_layout m st pad sponge_frontier ->
caller_path mark_msg msg_node a environment_allocation m ->
w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory a x=memory m x.
Proof.
intros Mm H0 L0 Layout Path Above Below.
set(P:=fun t:state 64 F=>memory t x=memory m x).
destruct checked_environment_message_spine as(Check & Only & _).
assert(Ok:spine_ok environment_message_cut m P mark_msg environment_message_cut).
{ apply(spine_check_sound environment_message_cut m P (word_same m x)
prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(word_same m x u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mm)_ _ A)E).
+ apply(word_stores m h x Mm H0 L0 Above Below q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(word_same m x u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.

assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
assert(Tracked:tracked_observer q=true).
{ pose proof environment_allocators_tracked as E;apply List.forallb_forall with(x:=q)in E;[|exact In].
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
cbn[tracked_allocator_site]in E;rewrite Alloc in E;exact E. }
destruct(observed_output_floor tracked_observer body m u q(w2n h)tracked_observer_checked(proj1 Mm)
environment_floor_checked ltac:(exists h;split;[exact H0|lia]) Rloc Tracked)as(hu & Hu & Low & High).
destruct(allocator_effect u t f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_ & Keep & _).
unfold P in *;rewrite(Keep x ltac:(lia));exact Pu.
* pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q) in Good;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(word_memcpy m h x Mm H0 L0 Above Below q args Good Here(ordinary_copy_indices m h q args Mm H0 L0 In Here)).
-- exact(word_keccak m h st pad x Mm H0 L0 Layout Above Below q args Good Here). }
apply(cut_path_preserves_head body m P mark_msg
ltac:(intros s t E;unfold P;rewrite(f_equal(@memory _ _)E:memory t=memory s);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ m Path (reached_root _ _) Ok);reflexivity.
Qed.
End Qz1ddb.

Module Qz1ddc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz2b5 ProtectedGlobal Qz624 Qz450 Qz15e4 Qz107e Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55 Qz1194.

Lemma ordinary_lookup_data {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra cell directory floor:
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Data Dom Byte L C;pose proof L as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
assert(Stop:heap_ptr_at t h)by(unfold heap_ptr_at;now rewrite Gl).
destruct(active_catalog_older_frame s t h h bs pl rows n bo arr tx log buf cell directory floor M Group C H Stop A
ltac:(lia) Dom Byte (fun a _ _=>f_equal(fun m=>m a)Mem) ltac:(intros;rewrite Gl;reflexivity))as(Gt & Ct).
split;[|exact Ct].
exact(ordinary_mark_layout_older s t bs pl rows n bo arr tx log buf extra h h L Gt H Stop (N.le_refl _) Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qz1ddc.

Module Qz1ddd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz15c8 Qz1194 Qzab5 Qzbfc Qzddd Qz109b Qz450 Qz3 Qz906 Qz1c6 Qz1c3 Qz64.
Local Abbreviation account := (function_body guestFn_get_account).
Theorem ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
forall base len a,extra base len ->contained_word base len a ->memory mid a=memory b a).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(fun _ _ _ _ _=>eq_refl)))].
assert(E:reached Qz1e.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E) Group Cb Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)as(Gm & Cm).
split;[exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H))|split;[exact Cm|]].
intros base len a Own [_ EndA];specialize(Ext hp Hp base len Own);apply Keep;lia. }
destruct Transition as(Lm & Cm & Words);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
split;[exact Lt|split;[exact Ct|]];intros base len a Own A.
change(memory(state_frame t)a=memory s a);rewrite Result.
exact(eq_trans(Words base len a Own A)(Saved base len a Own A)).
Qed.
End Qz1ddd.

Module Qz1dde.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz2b5 ProtectedGlobal Qz624 Qz450 Qz15e4 Qz107e Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55 Qz1194.

Import extra.
Import Qz1ddc Qz1ddd Qz1c4a Qz1c50 Qz2ef.
Local Abbreviation account := (function_body guestFn_get_account).




Definition high_account_regions bs pl rows n bo arr tx log buf b len :=
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx b len /\w2n bs<=w2n b.
Lemma high_account_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (high_account_regions bs pl rows n bo arr tx log buf) s.
Proof.
intros Group;split;[exact Group|].
destruct Group as(h & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Gr & Range).
split.
- intros hp H b len [Owned Low];unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Range b len Owned).
- intros hp os fs H Bl Tr G q I b len c k [Owned Low] Seg;exact(proj2(proj1 G q I)b len c k Owned Seg).
Qed.
Local Example account_name:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(account,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1dde.

Module Qz1ddf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Lemma ordinary_key_scratch_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra:
let key:=block_key_address bs in
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t.
Proof.
intros key (Group & Bounds & Apart) Low End Gl Dom Byte Around.
split;[exact(active_storage_key_frame s t bs pl rows n bo arr tx log _ Group Low End Gl Dom Byte Around)|].
split;[intros hp H;apply(Bounds hp);unfold heap_ptr_at in *;now rewrite Gl in H|].
destruct Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf)tx)tx)in *.
assert(Bl':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Around;left;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Around;right;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(G:instance_group t hp owns(old++fresh)).
{ apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(_ & Away).
specialize(Away key 64 b len (active_key_region bs pl rows n bo arr tx log _) Sg).
unfold segment_apart in Away;apply Around;lia. }
intros h os fs H B T Items.
destruct(record_groups_agree t hp h bs tx _ _ old fresh os fs owns owns Bl' Tr' G B T Items)as(<- & <-).
exact(Apart hp old fresh Ptr Bl Tr Gr).
Qed.

Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma ordinary_code_mark (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
layout t /\forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Layout Own Bound Addr Run.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(state_frame en));rewrite Entry;exact Layout).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,extra b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(ordinary_record_set bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le Member Se Me T K V Fit Query Body)as(Lf & Keep).
split;[change(layout(state_frame t));rewrite Exit;exact Lf|].
intros b len a R W;change(memory(state_frame t)a=memory(state_frame s)a).
rewrite Exit,<-Entry;exact(Keep b len a R W).
Qed.

Theorem ordinary_code_lookup (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
layout t /\forall b len a,extra b len ->contained_word b len a ->
(w2n a+8<=w2n addr \/w2n addr+52<=w2n a) ->memory t a=memory s a.
Proof.
intros M Layout Own Key Low Bound Run.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- split;[|intros;exact(f_equal(fun m=>m a)(f_equal fst Data))].
exact(ordinary_key_scratch_layout s t bs pl rows n bo arr tx log buf extra Layout Low Bound (f_equal snd Data) Dom Byte
(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(ordinary_code_mark u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark)as(Lm & Keep).
split;[|intros b len a R W E;rewrite(f_equal fst Final:memory t=memory mid), (Keep b len a R W);exact(Around a E)].
exact(ordinary_key_scratch_layout mid t bs pl rows n bo arr tx log buf extra Lm Low Bound (f_equal snd Final) Df Bf
(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Code.

Import Qz15e6 Qz1dde Qz10aa Qz1c3 Qz6ad Qzcca.
Theorem admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory t a=memory s a.
Proof.
intros D start Out Site Cell Buf Early End Own Layout Scan Run.
pose proof Layout as(Group & _).
destruct(output_storage_key_binding input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & Bs & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) Layout (Own ltac:(lia)) Key ltac:(lia) ltac:(lia) Run)as(L & Keep).
destruct(output_active_catalog_get_code bs pl rows n bo arr tx log buf cell dir floor Cell Buf Early End
input ctxt s0 k out s t rv D Out Site (conj Group Scan) Run)as(_ & S).
exact(conj L(conj S Keep)).
Qed.
Theorem admission_get_code input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory t a=memory s a.
Proof.
intros regions D start Out Site Cell Buf Early End.
apply(admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Cell Buf Early End).
intro Low;left;split;[apply active_key_region|exact Low].
Qed.
End Qz1ddf.

Module Qz1de0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.

Import Qz15c7 Qz199a Qz158 Qzd6a.
Section StorageHeader.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma ordinary_record_peer_header (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a) /\
forall peer p a,List.In peer tx_rows ->gas_cell s tx(record_offset peer)=Word p ->p<>tab ->
contained_word p 88 a ->memory t a=memory s a.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,query_words key(record_key_size row)a ->exists b len,combined b len /\contained_word b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp combined pre item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
split.
- intros b len x R W;apply(Keep b len x);[left;left;exact R|exact W].
- intros peer p x Mem Cell Diff InWord.
destruct(row_binding_member s tx _ _ peer Tx Mem)as(xs & q & ys & Eq & (_ & Sl) & _).
change(gas_cell s tx(record_offset peer)=Word(table_address q))in Sl.
rewrite Sl in Cell;injection Cell as <-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite <-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep (table_address q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto].
Qed.
Lemma ordinary_storage_root_set (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall storage,gas_cell s tx 32=Word storage ->
(if in_block then True else record_offset row<>32) ->
gas_cell t tx 32=Word storage /\ gas_cell t storage 56=gas_cell s storage 56.
Proof.
intros Layout Member Slot M T K V Fit Covered Run storage Storage Other.
set(peer:=Build_record_table 32 20 24 8).
assert(Index:List.nth_error tx_rows 3=Some peer)by reflexivity.
pose proof(List.nth_error_In _ _ Index)as InPeer.
pose proof(proj1 Layout)as Group.
assert(Diff:storage<>tab).
{ destruct in_block.
- intros E;exact(active_block_transaction_slots_apart s bs pl rows count bo arr tx log builder row peer tab storage Group Member InPeer Slot Storage (eq_sym E)).
- destruct(List.In_nth_error _ _ Member)as(i & I).
apply(active_distinct_transaction_slots s bs pl rows count bo arr tx log builder 3 i peer row storage tab Group Index I);[intro E;subst i;rewrite Index in I;injection I as <-;contradiction Other;reflexivity|exact Storage|exact Slot]. }
destruct Group as(h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & U & Gr & B).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell s tx 32=Word(table_address q))in Field;rewrite Storage in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s h q (table_address q) 88 (proj1(proj1 Gr q I)) ltac:(left;auto))as(_ & Limit).
destruct(ordinary_record_peer_header s t in_block row tab key value ret Layout Member Slot M T K V Fit Covered Run)as(Regular & Peer).
split.
- unfold gas_cell;rewrite(Regular tx 72 (tx+n2w 32)%w);[exact Storage|right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- apply(Peer peer storage _ InPeer Storage Diff).
rewrite Addr;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End StorageHeader.
End Qz1de0.

Module Qz1de1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.

Import Qz15c7 Qz1de0 Qz15c8 Qz158.
Section StorageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf storage:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation layout := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Definition storage_root_cells (s:state 64 F):=gas_cell s tx 32=Word storage /\root_known_empty s storage.
Lemma storage_root_above (s t:state 64 F) hp floor:
layout s ->heap_ptr_at s hp ->floor<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells s ->
(forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->storage_root_cells t.
Proof.
intros ((h & os & fs & Hp & _ & _ & _ & TxFit & _ & _ & _ & Tr & _ & Gr & _) & _) H Low Above (Sl & Rt) Old.
unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell s tx 32=Word(table_address q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s hp q (table_address q) 88 (proj1(proj1 Gr q I)) ltac:(left;auto))as(_ & Bound).
rewrite <-Addr in Bound. unfold storage_root_cells,root_known_empty,gas_cell.
split;rewrite Old;first[exact Sl|exact Rt|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
Lemma storage_root_older (s t:state 64 F) hp:
layout s ->heap_ptr_at s hp ->w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->storage_root_cells t.
Proof. exact(storage_root_above s t hp (w2n bs)). Qed.
Lemma ordinary_record_mark_storage (s t:state 64 F) addr ret :
mapped s ->layout s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
storage_root_cells s ->storage_root_cells t.
Proof.
intros M Layout Addr [Fit Query] Run (Sl & Rt).
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:layout ent)by(change(layout(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
assert(SlE:gas_cell ent tx 32=Word storage)by(change(gas_cell(state_frame ent)tx 32=Word storage);rewrite En;exact Sl).
destruct(ordinary_storage_root_set bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L In SlotE Me T K V Fit Query Body storage SlE ltac:(first[exact Logic.I|discriminate]))as(SlF & Root).
change(storage_root_cells(state_frame t));unfold storage_root_cells,root_known_empty;rewrite Exit;split;[exact SlF|].
change(gas_cell fin storage 56=Word(n2w 0));rewrite Root;change(gas_cell(state_frame ent)storage 56=Word(n2w 0));rewrite En;exact Rt.
Qed.
Lemma ordinary_transaction_mark_storage (s t:state 64 F) addr :
mapped s ->layout s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
storage_root_cells s ->storage_root_cells t.
Proof.
intros M Layout Addr [Fit Query] Run (Sl & Rt).
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:layout ent)by(change(layout(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
assert(SlE:gas_cell ent tx 32=Word storage)by(change(gas_cell(state_frame ent)tx 32=Word storage);rewrite En;exact Sl).
destruct(ordinary_storage_root_set bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L In SlotE Me T K V Fit Query Body storage SlE ltac:(first[exact Logic.I|discriminate]))as(SlF & Root).
change(storage_root_cells(state_frame t));unfold storage_root_cells,root_known_empty;rewrite Exit;split;[exact SlF|].
change(gas_cell fin storage 56=Word(n2w 0));rewrite Root;change(gas_cell(state_frame ent)storage 56=Word(n2w 0));rewrite En;exact Rt.
Qed.
End StorageMarks.
End Qz1de1.

Module Qz1de2.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz2ef Qzd4 Qz54a Qz31b Qz3b8 Qz4f9 Qz18 Qz81 Qz1254 Qzf13 Qz128c Qze96 Qze97 Qzc08 Qz1e Qz159 Qz1014 Qz8f.

Import Qz1 Qz67 Qz2ac Qz4f.

Open Scope N_scope.

Lemma sender_key_binding {F}(s z:state 64 F):
mapped s ->child_run sender_allocation s sender_body z ->
(forall hp,heap_ptr_at s hp ->aligned 3 hp /\w2n hp<=w2n heap_limit) ->
exists key stop,heap_ptr_at s key /\heap_ptr_at z stop /\has_word z(strlit "sender")key /\
aligned 3 key /\aligned 3 stop /\w2n key+24<=w2n stop<=w2n heap_limit /\
memory z=memory s /\globals z=globals s |+ (strlit "heap_ptr",ValWord stop).
Proof.
intros Ms Edge Bounds.
destruct(installed_binding_edge [] recovery_prefix_mark _ _ _ _ _ sender_body s z
recovery_sender_route (proj1 Ms)Edge)as(pc & ls & rt & v & t & (vs & A & L & _) & Run & ->).
change(Some[ValWord(n2w 24)]=Some vs)in A;injection A as <-.
rewrite(proj1 Ms)in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)
as(size & Val & Argument & ->);injection Val as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t(n2w 24)v
(proj1 Ms)Argument Run)as(key & Ptr & Room & Cap & -> & Mem & Glob).
change(heap_ptr_at s key)in Ptr.
destruct(Bounds key Ptr)as(Align & Limit).
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
exists key,(heap_next key(n2w 24));split;[exact Ptr|].
split.
- unfold heap_ptr_at;change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(heap_next key(n2w 24)))).
rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- split.
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact Align|split].
* unfold heap_next;apply aligned_align.
* exact(conj(conj Room Cap)(conj Mem Glob)).
Qed.
End Qz1de2.

Module Qz1de3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Local Definition receipt_gap_region (bo arr b:word 64)(len:N):=b=bo /\len=receipt_region_size bo arr.
Lemma receipt_gap_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n bo<=w2n arr ->active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (receipt_gap_region bo arr) s.
Proof.
intros Group Order Sep;split;[exact Group|split].
- destruct Group as(h & _ & _ & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
intros hp H b len [-> ->];unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof(Bounds bo 72 ltac:(left;right;right;right;left;left;right;left;auto)).
pose proof(Bounds arr 128 ltac:(left;right;right;right;left;left;right;right;auto)).
unfold receipt_region_size;lia.
- intros h os fs H B T G item I b len c k [-> ->] Seg;exact(Sep h os fs B T G item I c k Seg).
Qed.
Lemma layout_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
ordinary_mark_layout bs pl rows n bo arr tx log buf (receipt_gap_region bo arr) s ->
active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros ((hp & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & B & T & _ & G & _) & _ & Apart)
h os fs Bl Tr Group.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs _ _ B T G Bl Tr Group)as(<- & <-).
intros item I c k Seg;exact(Apart hp old fresh Ptr B T G item I bo (receipt_region_size bo arr) c k (conj eq_refl eq_refl) Seg).
Qed.

Theorem ordinary_sender_allocation_layout {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
(forall hp a,heap_ptr_at m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a) /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra m ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B U P At Path Cut Mf (pub & count & txs & rcs & Pub & Count & Fields & Lo & Sz & Hi)
(Out & _) Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st & Tail & St & Ms & BoName & After).
destruct(proj2(proj2(proj2 Fields))24 txs (or_intror(or_intror(or_introl eq_refl))))as(_ & Dom & W).
destruct Out as(h & sk & hdr & tab & Heap & _ & _ & Order & (Bo & _ & (endhp & EndHp & Bound & Cap) & _) & _).
unfold heap_ptr_at in EndHp;rewrite Heap in EndHp;injection EndHp as <-.
destruct(After h Heap)as(Older & Transfer).
pose proof(path_mapped _ _ _ _ M At)as Mm.
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:gas_cell st bo 24=Word txs).
{ unfold gas_cell;rewrite Older;[exact(eq_trans Slot W)|rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia]. }
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor Group Scan)as(Gs & Cs & Layout).
pose proof(layout_receipt_gap st bs pl rows n bo arr tx log buf
(Layout _ (receipt_gap_layout m bs pl rows n bo arr tx log buf Group ltac:(lia)(Gap tx log buf Group))))as GapS.
destruct(descriptor_path_to_sender_layout start st alloc pub count txs bs pl rows n bo arr tx log buf c dir floor
M B St Tail Pub Count Lo ltac:(lia) (eq_trans BoName Bo) DomS SlotS Bs ltac:(lia) ltac:(lia) GapS Gs Cs)as(Ga & Ca & Keep & Lift).
split;[exact Ga|split;[exact Ca|]]. split;[|intros extra L;exact(Lift _ (Layout _ L))]. intros hp a Hp Above End.
unfold heap_ptr_at in Hp;rewrite Heap in Hp;injection Hp as <-.
exact(eq_trans(Keep a Above)(Older a End)).
Qed.
Theorem ordinary_sender_allocation_frame {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
forall hp a,heap_ptr_at m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words & _);exact(conj G(conj C Words)).
Qed.

Theorem ordinary_sender_allocation_witness {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
forall hp a,heap_ptr_at m hp ->w2n arr<=w2n a ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words).
split;[exact G|split;[exact C|]]. intros hp a H Lo Hi;exact(Words hp a H (or_intror Lo) Hi).
Qed.

Theorem ordinary_sender_allocation_cells {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
cells c ->
(forall off,List.In off [48;56] ->gas_cell alloc pl off=gas_cell m pl off) /\
(forall off,List.In off [56;64] ->gas_cell alloc bo off=gas_cell m bo off).
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap. intros C.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_ & _ & Keep).
destruct Inv as((h & sk & hdr & tab & Hp & _ & _ & Order & (_ & _ & (endhp & EndHp & Bound & Cap) & _) & _) & Cats).
destruct(Cats c C)as((_ & _ & Pl & _) & _).
unfold heap_ptr_at in EndHp;rewrite Hp in EndHp;injection EndHp as <-.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold gas_cell;
apply(Keep h _ Hp);rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qz1de3.

Module Qz1de4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qzd7f Qz2e9 Qzfc Qz5fa.
Import Qz161d Qz784 Qz164a Qz1626 Qz1615 Qz173 Qzfe5 Qz13a3 Qzf7 Qz161e Qz1941 Qz31b.
Local Abbreviation full:=(transaction_after_fresh false).
Local Abbreviation price_mark:=(binding_name "price").



Section Phases.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation tables:=(ordinary_fresh_tables bo arr pl rows n bs cells).




End Phases.
End Qz1de4.

Module Qz1de5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks :
first_before mark price (transaction_after_fresh false)=Some sender_allocation /\
spine_slot price (strlit "sender") sender_body=true /\
read_only validation (before_mark price after_sender_recovery)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Theorem ordinary_admission_route_layout input ctxt s0 k m p lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
exists alloc key,caller_path mark sender_allocation alloc(transaction_after_fresh false)m /\
heap_ptr_at alloc key /\has_word p(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor extra,
let regions:=sender_regions extra key in
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->
w2n bs+80<=w2n key /\query_owned regions key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct admission_prefix_checks as(First & Slots & Read).
destruct(split_caller_path mark price _ _ _ _ _ Path First)as(alloc & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_trans _ _ _ _ _ _ At A)as Ra.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(cut_binding_edge price admission_binding p alloc (strlit "sender") One (strlit "alloc") [Const(n2w 24)] sender_body eq_refl Tail)
as(pc & ls & rt & v & z & _ & _ & Edge & Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(sender_key_binding _ _ (path_mapped _ _ _ _ M Ra) Edge
(fun hp=>sender_allocation_heap start alloc lower hp M Base U P Ra ltac:(lia)))as(key & hp & Hkey & Hptr & Sender & Al & Ah & Space & Mem & G).
pose proof(spine_slot_sound _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(seq_prefix_step _ _ _ _ _ _ Body eq_refl)as(post & Run & End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached Qz1e.entry_call start after_sender_recovery post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
pose proof(ordinary_recovery_from_binding input ctxt s0 k alloc key hp _ post lower D U P Rb Run
ltac:(pose proof(path_clock_bound _ _ _ _ E);lia) Ra Hkey Hptr Sender Al Ah Space Mem G)as Recover.
destruct(before_mark_state _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact validation_read_only).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(read_only_sound _ Env _ Read _ _ _ (proj1 Mp) Before)as Kept.
pose proof(reached_trans _ _ _ _ _ _ Post E)as Rp.
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold has_word;rewrite Slot;exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor extra regions SB Below Layout Scan.
destruct(Recover bs pl rows n bo arr tx log buf extra SB Layout)
as(Q & L & Fit & Old & Sc).
destruct(ordinary_lookup_data post p bs pl rows n bo arr tx log buf (sender_regions extra key)c dir floor Mp
(eq_trans(eq_sym Data)Kept) ltac:(rewrite(proj2(path_mapped _ _ _ _ M Rp));exact(eq_sym(proj2 Mp)))
ltac:(rewrite(Qze50.reached_byte_order _ _ _ _ Rp);symmetry;exact(Qze50.reached_byte_order _ _ _ _ Post))
L (Sc c dir floor Below Scan))as(Lp & Cp).
split;[exact Fit|split;[exact Q|split;[exact Lp|split;[exact Cp|]]]].
intros a Lo Hi;rewrite(f_equal fst (eq_trans(eq_sym Data)Kept):memory p=memory post);exact(Old a Lo Hi).
Qed.
Theorem ordinary_admission_route input ctxt s0 k m p lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
exists alloc key,caller_path mark sender_allocation alloc(transaction_after_fresh false)m /\
heap_ptr_at alloc key /\has_word p(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->
w2n bs+80<=w2n key /\query_owned regions key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Heap & Sender & Step).
exists alloc,key;split;[exact Head|split;[exact Heap|split;[exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Below Group Scan.
exact(Step bs pl rows n bo arr tx log buf c dir floor (high_account_regions bs pl rows n bo arr tx log buf)
SB Below (high_account_layout _ _ _ _ _ _ _ _ _ _ Group) Scan).
Qed.




Import Qz1de4 Qz784 Qzf7.
End Qz1de5.

Module Qz1de6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz334 Qz3ab.
Import Qz548 Qz541 Qz17f Qz14a Qz546 Qz14b Qz50 Qz68 Qz42 Qz81.
Import Qz54 Qz70a Qz591 Qz56f Qz151 Qz184 Qz166 Qz152 Qz4d Qz18a Qz544.
Import Qz70b Qz514 Qz189.
Import Qz378 Qz535 Qz14e Qzd4.
Import alignment byte.
Import Qz10cb Qz51e Qz549 Qz532.
Import Qz1dd5 Qz572 Qz59b.
Fixpoint sender_bytes_match {F}(fuel:nat)(s:state 64 F)(stored key:word 64):bool:=
match fuel with O=>true|S n=>sender_bytes_match n s stored key &&
bool_decide(loaded_byte s(stored+n2w(N.of_nat n))%w=loaded_byte s(key+n2w(N.of_nat n))%w) end.
End Qz1de6.

Module Qz1de7.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz582 Qz675 Qze96 Qzc06 Qze94.
Import Qzd92 Qzd8d Qzead Qze97 Qzeb3 Qzebc Qzeb2 Qzc08 Qze98 Qzd9b Qz866.
Import Qz378 Qzeec Qze9b Qze9a Qze99.
Import Qz1de6 Qz1dd5 Qz70b Qz53c Qz572.
Lemma sender_slot_address ks stride i:sender_leaf_key ks(n2w stride)i=Qz581.slot_address ks i stride.
Proof. unfold sender_leaf_key,Qz581.slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n i)at 1;rewrite word_mul_n2w;reflexivity. Qed.
End Qz1de7.

Module Qz1de8.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz52f Qz52d.
Import alignment.
Import Qz588 Qz530 Qz53c Qz581 Qz535 Qz549.
Import Qz587.
Theorem unused_leaf_copied_bytes {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret :
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall j,j<size ->loaded_byte t(byte_offset(slot_address keys next stride)j)=loaded_byte s(byte_offset key j).
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:has_word pre(strlit "key")key) by(apply bind_other;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->loaded_byte pre a=loaded_byte s a).
{ intros a Safe;change(loaded_byte z a=loaded_byte entry a);unfold loaded_byte,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node) as (Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros j J.
change(loaded_byte fin(byte_offset(slot_address keys next stride)j)=loaded_byte s(byte_offset key j)).
rewrite(proj1(constructed_leaf_keys pre fin tab next size stride keys nodes order pos cap value key ret
Cp Tp (bind_same _ _ _) Kp SR Sep Vp (next_leaf_layout _ _ _ _ _ _ _ _ _ _ LayoutP Ix) Tail) j J).
exact(Same _ (NoAlias j J)).
Qed.
Import Qz678 Qz50f Qz515 Qz158 Qz166 Qz14b Qz575 Qz54.
Lemma first_insert_copied_bytes {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> forall j,j<size ->loaded_byte t(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j).
Proof.
intros Key SR Sep Outside M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,Key,V in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
pose proof(unused_leaf_copied_bytes entry z tab idx size stride keys nodes order pos cap value key val eq_refl SR Sep Outside M eq_refl eq_refl Head Ix Bound Layout Call)as Copy.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
destruct(return_after_store _ _ _ _ _ _ Tail) as(fin & Store & End).
pose proof(return_zero_state _ _ _ End) as EndState.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Lp:has_word pre(strlit "nl")idx) by apply bind_same.
destruct(stored_word pre fin _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) Lp Store) as(_ & _ & Other).
intros j J;set(addr:=byte_offset(slot_address keys idx stride)j).
assert(Apart:byte_align addr<>(tab+n2w 56)%w).
{ destruct Layout as((Lo & NR & BoundO) & KLo & KN & PosBound & Width & _).
pose proof(N.mul_le_mono_r _ _ stride Ix);assert(Small:w2n keys+w2n idx*stride+j<dimword 64)by(pose proof(w2n_lt nodes);nia).
assert(Off:w2n addr=w2n keys+w2n idx*stride+j)by(unfold addr;apply slot_lane_value;lia).
intro E;apply(f_equal w2n)in E;unfold byte_align in E;rewrite w2n_align,frame_slot_offset in E by(pose proof(w2n_lt nodes);lia).
change(w2n addr/8*8=w2n tab+56)in E;lia. }
change(loaded_byte u addr=loaded_byte s(byte_offset key j));rewrite EndState.
change(loaded_byte fin addr=loaded_byte entry(byte_offset key j));rewrite <- (Copy j J);fold addr.
unfold loaded_byte,mem_load_byte;destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _);rewrite D,B,Other by exact Apart;reflexivity.
Qed.
Theorem empty_setter_copied_bytes {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall j,j<size ->loaded_byte t(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j).
Proof.
intros Key SR Sep Outside M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
assert(Key0:has_word st0(strlit "key")key)by(unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
intros j J;change(loaded_byte fin(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j)).
rewrite(first_insert_copied_bytes st0 fin tab idx size stride keys nodes order pos cap value key ret Key0 SR Sep Outside
(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R j J).
exact(frame_loaded_byte st0 s _ Frame).
Qed.

Import Qz5b2 Qz5b0 Qz10cb Qz515 Qz514 Qz70b Qz541 Qz1de7 Qz54a.
Theorem empty_sender_set_member {F}(s t:state 64 F) tab idx stride keys nodes order pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
idx<>n2w 0 ->root_known_empty s tab ->node_header s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos 20 stride cap ->
(forall j,j<20 ->outside_table tab order cap(byte_align(byte_offset key j))) ->
w2n key+20<=dimword 64 ->
(w2n(slot_address keys idx stride)+20<=w2n key \/w2n key+20<=w2n(slot_address keys idx stride)) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
singleton_sender_view t tab keys(n2w stride)nodes idx key /\memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros M T K V Nz Empty Head Ix Bound Layout Out Fit Sep Run.
pose proof Layout as((Hdr & NR & Lim) & _).
assert(Away:forall j,j<20 ->byte_align(byte_offset key j)<>(tab+n2w 64)%w).
{ intros j J Eq;specialize(Out j J);rewrite Eq in Out;unfold outside_table in Out.
rewrite frame_slot_offset in Out by(pose proof(w2n_lt nodes);lia);lia. }
pose proof(empty_setter_copied_bytes s t tab idx 20 stride keys nodes order pos cap value key ret K Fit Sep Away M T V Empty Head Ix Bound Layout Run)as Copied.
destruct(empty_table_set_ready s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run)
as(_ & (_ & _ & _ & _ & _ & Len & Str & Ks & Ns & _) & _ & Root & Tree & _).
split;[|exact(empty_table_set_value s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run)].
split;[exact Len|split;[exact Str|split;[exact Ks|split;[exact Ns|split;[exact Root|split;[exact(proj1(Tree idx eq_refl))|split;[exact Nz|]]]]]]].
intros(j & x & y & J & X & Y & Ne);rewrite sender_slot_address in X.
change(loaded_byte t(byte_offset(slot_address keys idx stride)j)=Some x)in X;rewrite(Copied j J)in X.
assert(Same:loaded_byte t(byte_offset key j)=loaded_byte s(byte_offset key j)).
{ unfold loaded_byte,mem_load_byte;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);rewrite D,B,
(empty_setter_outside s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run _ (Out j J));reflexivity. }
change(loaded_byte t(byte_offset key j)=Some y)in Y;rewrite Same in Y;congruence.
Qed.

Import Qz676 Qz8c3 Qz6a5 Qz8c7.
Theorem first_sender_mark_frame {F}(s t:state 64 F)tx tab top key owns:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 8 tab ->
empty_owned_table s top tab 20 24 owns ->w2n top<=w2n key ->aligned 3 key ->w2n key+20<=dimword 64 ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
exists ks ns,singleton_sender_view t tab ks(n2w 24)ns(n2w 1)key /\
memory t(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1) /\globals t=globals s /\
forall a,w2n a+8<=w2n tab \/w2n top<=w2n a ->memory t a=memory s a.
Proof.
intros M Ts Slot (ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _) Low Align Fit Addr Run.
destruct(returning_mark_read s t 8 "addr" tx tab key (proj1 M) Ts Slot Addr Run)
as(en & fin & ret & T & K & V & En & Body & Exit).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite En;exact M).
assert(L:insertion_table_layout en tab ks ns ord(n2w 0)20 24 cap)
by(change(insertion_table_layout(state_frame en)tab ks ns ord(n2w 0)20 24 cap);rewrite En;exact Layout).
assert(H:node_header en tab(n2w 0)(n2w 1)cap 24)
by(change(node_header(state_frame en)tab(n2w 0)(n2w 1)cap 24);rewrite En;exact Head).
assert(E:root_known_empty en tab)by(change(root_known_empty(state_frame en)tab);rewrite En;exact Empty).
pose proof Layout as((Lo & NR & Lim) & Base & KN & _).
assert(Out:forall j,j<20 ->outside_table tab ord cap(byte_align(byte_offset key j))).
{ intros j J;right;unfold byte_align;rewrite w2n_align,byte_offset_value by lia.
apply aligned_w2n in Align;change(w2n key mod 8=0)in Align;change(w2n ord+(cap+1)*8<=(w2n key+j)/8*8);lia. }
assert(Sep:w2n(slot_address ks(n2w 1)24)+20<=w2n key).
{ unfold slot_address;change(w2n(n2w 1:word 64))with 1;rewrite byte_offset_value by(pose proof(w2n_lt ns);unfold cap in *;lia);unfold cap in *;lia. }
destruct(empty_sender_set_member en fin tab(n2w 1)24 ks ns ord(n2w 0)cap (Word(n2w 1))key ret
Me T K V ltac:(discriminate) E H ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) L Out Fit (or_introl Sep) Body)as(View & Lane).
destruct(empty_table_set_ready en fin tab(n2w 1)20 24 ks ns ord(n2w 0)cap (Word(n2w 1))ret
Me T V E H ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) L Body)as(G & _).
exists ks,ns;split;[change(singleton_sender_view(state_frame t)tab ks(n2w 24)ns(n2w 1)key);rewrite Exit;exact View|].
split;[change(memory(state_frame t)(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1));rewrite Exit;exact Lane|].
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-En;exact G|].
intros a Bound;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-En.
apply(empty_setter_outside en fin tab(n2w 1)20 24 ks ns ord(n2w 0)cap (Word(n2w 1))ret Me T V E H
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) L Body);unfold outside_table;lia.
Qed.
End Qz1de8.

Module Qz1de9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Local Definition receipt_gap_region (bo arr b:word 64)(len:N):=b=bo /\len=receipt_region_size bo arr.
Import Qz1de3 Qz1de8 Qz676 Qz8c7 Qz8c5 Qz6a6 Qz6a5 Qz6a4 Qz10d5 Qz184 Qz1c7 Qz19d2 Qz600 Qz3ac Qz3ad.
Definition sender_empty_rows {F}(s:state 64 F)(tx h:word 64):=
exists fence:word 64,w2n tx+72<=w2n h /\ forall off,List.In off [8;16] ->
exists tab stop,leaf_table_slot s tx off tab /\w2n tx+72<=w2n tab /\
w2n tab+88<=w2n stop /\w2n stop<=w2n h /\(if off=?8 then w2n stop<=w2n fence else w2n fence<=w2n tab) /\empty_owned_table s stop tab 20 24 no_segments.
Lemma sender_empty_rows_frame {F}(s t:state 64 F)tx h:
memaddrs t=memaddrs s ->(forall a,w2n tx<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
sender_empty_rows s tx h ->sender_empty_rows t tx h.
Proof.
intros D Keep (fence & Top & Rows);exists fence;split;[exact Top|intros off Member].
destruct(Rows off Member)as(tab & stop & [Dom Slot] & Low & Cap & End & Ordered & Empty).
assert(O:off<=16)by(destruct Member as[<-|[<-|[]]];lia).
exists tab,stop;split;[split;[rewrite D;exact Dom|unfold gas_cell;rewrite Keep;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]]|].
split;[exact Low|split;[exact Cap|split;[exact End|split;[exact Ordered|]]]].
apply(empty_header_transport s t stop stop tab 20 24 no_segments Empty (N.le_refl _) D).
intros j J;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem initialized_sender_empty_rows {F}(start pre m:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
exists tx h,FLOOKUP(globals m)(strlit "ts")=Some(ValWord tx) /\heap_ptr_at m h /\sender_empty_rows m tx h.
Proof.
intros M B At Run;destruct(reached_fresh_tx_records start pre m M B At Run)as(tx & h & Ts & Hp & Al & Span & Rows).
destruct Rows as(r & e & LowR & (Sr & REnd & R) & EndR & o & f & LowO & (So & OEnd & O) & EndO & _).
assert(Lo:w2n tx+72<=w2n(heap_next tx(n2w 72)))by(apply(proj1(heap_next_interval tx 72 ltac:(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia)))).
exists tx,h;split;[exact Ts|split;[exact Hp|exists e;split;[lia|]]].
intros off [<-|[<-|[]]].
- exists r,e;exact(conj Sr(conj (N.le_trans _ _ _ Lo LowR)(conj REnd(conj EndR(conj(N.le_refl _)R))))).
- exists o,f;assert(L:w2n tx+72<=w2n o)by lia;exact(conj So(conj L(conj OEnd(conj EndO(conj LowO O))))).
Qed.
Theorem sender_allocation_empty_rows {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
exists h key,heap_ptr_at m h /\heap_ptr_at alloc key /\w2n h<=w2n key /\sender_empty_rows alloc tx h.
Proof.
intros FreshSite Fresh M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(initialized_sender_empty_rows start pre m M B FreshSite Fresh)as(tx0 & h & G0 & Hp & Rows).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & G & _);rewrite G0 in G;injection G as <-.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx0 log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_ & _ & Keep).
pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof Group as(hm & _ & _ & Hm & _ & Limit & _);unfold heap_ptr_at in Hm;rewrite Hp in Hm;injection Hm as <-.
destruct(observed_output_floor (mark_bind "sender" "alloc") _ m alloc sender_allocation (w2n h)
(proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)
ltac:(exists h;split;[exact Hp|lia]) R eq_refl)as(key & Hk & Low & _).
exists h,key;split;[exact Hp|split;[exact Hk|split;[exact Low|]]].
apply(sender_empty_rows_frame m alloc tx0 h (reached_domain _ _ _ _ R));[intros a Lo Hi;apply(Keep h a Hp);lia|exact Rows].
Qed.
Import Qz1de5 Qz1ddc Qz15c7 Qz16e.
Theorem admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path (binding_name "price") admission_binding p(transaction_after_fresh false)m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
exists key h,has_word p(strlit "sender")key /\aligned 3 key /\w2n key+20<=dimword 64 /\
w2n h<=w2n key /\FLOOKUP(globals p)(strlit "ts")=Some(ValWord tx) /\sender_empty_rows p tx h.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Hp & Sender & Transfer).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(sender_allocation_empty_rows start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor Site Fresh
M (declaration_base _ _ _ D) U P At Head ltac:(lia) Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap)as(h & k0 & H & Hk & Lh & Rows).
unfold heap_ptr_at in Hk;rewrite Hp in Hk;injection Hk as <-.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M (declaration_base _ _ _ D) U P At Head ltac:(lia) Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap)as(G & C & _).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((hh & sk & hdr & tab & _ & _ & _ & Ord & _) & _);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia) G C)as(Fit & [KeyFit _] & L & Sc & Words).
destruct G as(hp & os & fs & Top & Al & Limit & BsFit & _);unfold heap_ptr_at in Top;rewrite Hp in Top;injection Top as <-.
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
exists key,h;split;[exact Sender|split;[exact Al|split;[exact KeyFit|split;[exact Lh|split;[exact Ts|]]]]].
apply(sender_empty_rows_frame alloc p tx h);[|intros a Lo Hi;apply Words;lia|exact Rows].
rewrite(reached_domain _ _ _ _ (cut_path_reaches _ _ _ _ _ Path)).
symmetry;exact(reached_domain _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)).
Qed.
End Qz1de9.

Module Qz1dea.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Definition checked_account_tail := match first_sender_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example account_binding_shape:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example account_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_admission_account_regions input ctxt s0 k s t lower key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
has_word s(strlit "sender")key ->
exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
FLOOKUP(locals next)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\
forall bs pl rows n bo arr tx log buf c dir floor (regions:word 64->N->Prop),
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\
forall b len a,regions b len ->contained_word b len a ->memory next a=memory s a.
Proof.
intros D start U P At Run Cut Sender.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite account_binding_shape in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[change(FLOOKUP(locals seen)(strlit "sender")=FLOOKUP(locals s)(strlit "sender"));exact(Slots _ (or_introl eq_refl))|].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx KeyFit High Q Layout Scan.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qze50.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qze50.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len I;specialize(High b len I);lia) Low Tx KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
split;[exact Lm|split;[exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)|]].
intros b len a I A;change(memory mid a=memory s a).
rewrite(Keep b len a I A);change(memory seen a=memory s a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
Qed.
End Qz1dea.

Module Qz1deb.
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
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Import Qz19c8 Qz392 Qz38e.
Import Qz19c9 Qz38d.
Import Qz19ca Qz41b.
Import Qz19cb.
Import Qz1d7d Qz40 Qz2cb.
Import Qz44f.

Import Qz1dd2 Qz1dd3.
Import Qz184 Qz14e Qz70b Qz70e Qz10cb.
Import Qz1dd4 Qzab5.
Import Qz1dd5.
Import Qz70d.
Import Qz1dd6.
Theorem marked_singleton_pair {F}(s:state 64 F)tx readtab overlay key rk rs rn ri ok os on_ oi protect:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 8 readtab ->leaf_table_slot s tx 16 overlay ->
singleton_sender_view s readtab rk rs rn ri key ->memory s(node_field_word rn ri(n2w 8))=Word(n2w 1) ->
singleton_sender_view s overlay ok os on_ oi key ->sender_protected_pair s key protect.
Proof.
intros Ts Read Overlay Vr Mark Vo.
destruct(singleton_view_index s overlay ok os on_ oi key (fun _ _=>True) Vo Logic.I)
as(oks & ost & onodes & oroot & ol & ot & Over).
set(accept:=fun (n i:word 64)=>let lane:=node_field_word n i(n2w 8) in
memory s lane=Word(n2w 1) \/ ~protect lane /\lane<>(tx+n2w 16)%w /\~sender_search_cells overlay oks ost onodes key ol lane).
destruct(singleton_view_index s readtab rk rs rn ri key accept Vr (or_introl Mark))
as(ks & st & nodes & root & live & tag & R).
exists tx,readtab,overlay,ks,st,nodes,root,live,tag,oks,ost,onodes,oroot,ol,ot.
exact(conj Ts(conj Read(conj Overlay(conj R Over)))).
Qed.

Import Qz8c3 Qz54.
Theorem repeated_sender_mark {F}(s t:state 64 F)tx tab ks ns key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 8 tab ->
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->
memory s(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1) ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
globals t=globals s /\ forall a,memory t a=memory s a.
Proof.
intros M Ts Slot View Lane Addr Run.
destruct(returning_mark_read s t 8 "addr" tx tab key (proj1 M)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & En & SetRun & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite En;exact M).
assert(R:singleton_sender_view en tab ks(n2w 24)ns(n2w 1)key)
by(change(singleton_sender_view(state_frame en)tab ks(n2w 24)ns(n2w 1)key);rewrite En;exact View).
assert(Stored:memory en(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1))
by(change(memory(state_frame en)(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1));rewrite En;exact Lane).
destruct(resident_sender_set_idempotent en fin tab key (Word(n2w 1))ret Me T K V
(singleton_view_index en tab ks(n2w 24)ns(n2w 1)key _ R Stored) SetRun)as(G & W).
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-En;exact G|].
intros a;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-En;exact(W a).
Qed.
End Qz1deb.

Module Qz1dec.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1de9 Qz1de8 Qz1dd3 Qz10cb Qz1dd6 Qz8c3 Qz1dd1 Qz1dea Qzab5 Qz1ddd Qz14e Qz1c7.
Import Qz676 Qz6a4 Qz6a5.
Definition sender_read_before_edit {F}(s:state 64 F)tx key:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
exists tab overlay stop ks ns,leaf_table_slot s tx 8 tab /\leaf_table_slot s tx 16 overlay /\
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key /\
memory s(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1) /\
w2n overlay+88<=w2n stop /\w2n stop<=w2n key /\empty_owned_table s stop overlay 20 24 no_segments.
Theorem first_mark_before_edit {F}(s t:state 64 F)tx key h:
mapped s ->has_word s(strlit "addr")key ->aligned 3 key ->w2n key+20<=dimword 64 ->w2n h<=w2n key ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->sender_empty_rows s tx h ->
evaluate(sender_record_read,s)=(None,t) ->sender_read_before_edit t tx key.
Proof.
intros M Addr Al Fit Low Ts (boundary & Top & Tables) Run.
destruct(Tables 8(or_introl eq_refl))as(tab & endr & [Dr Sr] & Rlo & Rcap & Rend & MidR & R).
destruct(Tables 16(or_intror(or_introl eq_refl)))as(overlay & endo & [Do So] & Olo & Ocap & Oend & MidO & O).
change(w2n endr<=w2n boundary)in MidR;change(w2n boundary<=w2n overlay)in MidO.
destruct(first_sender_mark_frame s t tx tab endr key _ M Ts (conj Dr Sr) R ltac:(lia) Al Fit Addr Run)
as(ks & ns & View & Lane & G & Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[rewrite G;exact Ts|exists tab,overlay,endo,ks,ns].
assert(Hdr:forall off,off<=64 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Bound;unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
split;[split;[rewrite D;exact Dr|rewrite Hdr by lia;exact Sr]|].
split;[split;[rewrite D;exact Do|rewrite Hdr by lia;exact So]|].
split;[exact View|split;[exact Lane|split;[exact Ocap|split;[lia|]]]].
apply(empty_header_transport s t endo endo overlay 20 24 no_segments O (N.le_refl _) D).
intros j J;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(pose proof(w2n_lt endo);lia);lia.
Qed.
End Qz1dec.

Module Qz1ded.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1de9 Qz1de8 Qz1dd3 Qz10cb Qz1dd6 Qz8c3 Qz1dd1 Qz1dea Qzab5 Qz1ddd Qz14e Qz1c7.
Import Qz676 Qz6a4 Qz6a5.
Import Qz1deb Qz1dec Qzdd9 Qzcdb.
Definition sender_read_cells tx key tab ks ns overlay (a:word 64):=
a=(tx+n2w 8)%w \/a=(tx+n2w 16)%w \/singleton_sender_cells tab ks(n2w 24)ns(n2w 1)key a \/
a=node_field_word ns(n2w 1)(n2w 8) \/exists j,j<=80 /\a=(overlay+n2w j)%w.
Lemma sender_read_carry {F}(s t:state 64 F)tx key:
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall tab ks ns overlay,leaf_table_slot s tx 8 tab ->leaf_table_slot s tx 16 overlay ->
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->
forall a,sender_read_cells tx key tab ks ns overlay a ->memory t a=memory s a) ->
sender_read_before_edit s tx key ->sender_read_before_edit t tx key.
Proof.
intros G D E Keep (Ts & tab & overlay & stop & ks & ns & R & O & View & Lane & End & Low & Empty).
specialize(Keep tab ks ns overlay R O View).
split;[rewrite G;exact Ts|exists tab,overlay,stop,ks,ns].
destruct R as[Dr Sr];destruct O as[Do So].
split;[split;[rewrite D;exact Dr|unfold gas_cell;rewrite Keep by(left;reflexivity);exact Sr]|].
split;[split;[rewrite D;exact Do|unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact So]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros a C;apply Keep;right;right;left;exact C|exact View]|].
split;[rewrite Keep by(right;right;right;left;reflexivity);exact Lane|split;[exact End|split;[exact Low|]]].
apply(empty_header_transport s t stop stop overlay 20 24 no_segments Empty (N.le_refl _) D).
intros j J;unfold gas_cell;apply Keep;right;right;right;right;exists j;auto.
Qed.
Lemma sender_read_repeat {F}(s t:state 64 F)tx key:
mapped s ->has_word s(strlit "addr")key ->sender_read_before_edit s tx key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->sender_read_before_edit t tx key.
Proof.
intros M A S Run;pose proof S as(Ts & tab & overlay & stop & ks & ns & R & _ & V & Lane & _).
destruct(repeated_sender_mark s t tx tab ks ns key M Ts R V Lane A Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
apply(sender_read_carry s t tx key ltac:(rewrite G;reflexivity) D E);[intros;apply W|exact S].
Qed.
End Qz1ded.

Module Qz1dee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.

Import Qz15c7 Qz1ded Qz1dec Qz10cb Qz14e Qz674 Qz70b Qz53c.
Import lemmas.
Import Qz184 Qz67 Qz14e Qz4a Qz189 Qzf79 Qz675 Qze9a Qz378 Qz581 Qz16b Qz151.
Lemma resident_read_owned {F}(s:state 64 F)h item ks ns key x:
instance_ready s h item ->table_bytes item=20 ->table_stride item=24 ->
singleton_sender_view s (table_address item)ks(n2w 24)ns(n2w 1)key ->
singleton_sender_cells(table_address item)ks(n2w 24)ns(n2w 1)key x \/x=node_field_word ns(n2w 1)(n2w 8) ->
instance_cell item x \/query_words key 20 x.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape) Size Str V Cell.
set(a:=table_arrays_at item)in *;set(cap:=array_capacity a)in *.
assert(Ix:1<=cap)by(unfold cap,array_capacity;lia).
assert(L:exists pos,insertion_table_layout s (table_address item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (Lo & Room & Lim) & KL & KN & _ & _ & _ & _ & [_ K] & [_ N] & _).
destruct V as(_ & _ & [_ K'] & [_ N'] & _);rewrite K in K';injection K' as <-;rewrite N in N';injection N' as <-.
assert(Node:forall j,j<=24 ->instance_cell item(node_field_word(array_nodes a)(n2w 1)(n2w j))).
{ intros j J;exists(array_nodes a),((cap+1)*32);split;[right;right;left;auto|].
assert(W:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
unfold contained_word;rewrite(bounded_node_field (array_nodes a) (n2w 1) (n2w j) cap ltac:(pose proof(w2n_lt(array_order a));lia) ltac:(exact Ix) ltac:(rewrite W;lia)),W.
change(w2n(n2w 1:word 64))with 1;lia. }
destruct Cell as[[(off & Off & ->)|[->|(j & J & [->| ->])]]| ->].
- left;exists(table_address item),88;split;[left;auto|].
assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes a));lia);lia.
- left;apply Node;lia.
- left;exists(array_keys a),((cap+1)*24);split;[right;left;split;[reflexivity|rewrite Str;reflexivity]|].
destruct(row_query_segment(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia) Ix
ltac:(pose proof(w2n_lt(array_nodes a));lia))as(_ & Words).
apply Words;exists j;split;[exact J|unfold sender_leaf_key;rewrite(proj1 WORD_ADD_0);reflexivity].
- right;exists j;auto.
- left;apply Node;lia.
Qed.
Section Peers.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Definition transaction_peer_cell (s:state 64 F) x:=forall hp old fresh,
heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp regular(old++fresh) ->
exists b len,((b=tx /\len=72) \/extra b len \/exists q,List.In q fresh /\table_bytes q=20 /\instance_segments q b len) /\contained_word b len x.
Theorem sender_block_set_keeps (s t:state 64 F) tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
gas_cell s bs(record_offset account_index_table)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall x,transaction_peer_cell s x ->memory t x=memory s x.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Slot M T K V (Fit & Covered) Run x Peer.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
destruct(Peer hp old fresh H Block Tx Group)as(b & len & Own & Word).
destruct(row_binding_member s bs _ old account_index_table Block ltac:(apply in_or_app;right;left;reflexivity))
as(pre & item & post & -> & ([D Field] & Size & Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Lst:(pre++item::post)++fresh=pre++item::(post++fresh))by(rewrite <-app_assoc;reflexivity).
rewrite Lst in Unique,Full.
destruct(set_group_member s t hp combined pre item (post++fresh) key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c & n & E & C);exists c,n;split;[left;right;exact E|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M ltac:(rewrite <-Addr;exact T) K V Run)as(_ & _ & _ & _ & _ & _ & Keep).
apply(Keep b len x);[|exact Word].
destruct Own as[R|[E|(q & Q & _ & Seg)]];[left;left;right;exact R|left;right;exact E|right;exists q;split;[|exact Seg]].
apply in_or_app;right;apply in_or_app;right;exact Q.
Qed.
Lemma sender_cells_peer (s:state 64 F) key tab ks ns overlay:
w2n tx+72<dimword 64 ->query_owned extra key ->
leaf_table_slot s tx 8 tab ->leaf_table_slot s tx 16 overlay ->
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->
forall x,sender_read_cells tx key tab ks ns overlay x ->transaction_peer_cell s x.
Proof.
intros Fit [_ Query] [_ Read] [_ Over] View x Cell hp old fresh H Block Tx Group.
assert(Record:forall j,j<=64 ->exists b len,
((b=tx /\len=72) \/extra b len \/exists q,In q fresh /\table_bytes q=20 /\instance_segments q b len) /\
contained_word b len (tx+n2w j)%w).
{ intros j J;exists tx,72;split;[left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct Cell as[->|[->|[C|[C|C]]]];[apply Record;lia|apply Record;lia| | |].
1,2: destruct(row_binding_member s tx _ fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))
as(pre & item & post & Eq & ([_ Slot] & Bytes & Stride));
change(gas_cell s tx 8=Word(table_address item))in Slot;rewrite Read in Slot;injection Slot as EqTab;
assert(I:In item fresh)by(rewrite Eq;apply in_elt);
destruct(proj1 Group item (in_or_app _ _ _ (or_intror I)))as(Ready & _);
rewrite EqTab in View;try rewrite EqTab in C;
destruct(resident_read_owned s hp item ks ns key x Ready Bytes Stride View ltac:(first[left;exact C|right;exact C]))
as[(b & len & Seg & W)|Q];
[exists b,len;split;[right;right;exists item;repeat split;assumption|exact W]|
destruct(Query x Q)as(b & len & E & W);exists b,len;split;[right;left;exact E|exact W]].
destruct C as(j & J & ->).
destruct(row_binding_member s tx _ fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Eq & ([_ Slot] & Bytes & Stride)).
change(gas_cell s tx 16=Word(table_address item))in Slot;rewrite Over in Slot;injection Slot as ->.
assert(I:In item fresh)by(rewrite Eq;apply in_elt).
assert(Seg:instance_segments item(table_address item)88)by(left;auto).
destruct(proj1 Group item (in_or_app _ _ _ (or_intror I)))as(Ready & _).
destruct(instance_span s hp item _ _ Ready Seg)as(_ & Bound).
exists(table_address item),88;split;[right;right;exists item;repeat split;assumption|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem sender_after_block_mark (s t:state 64 F) key ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->mapped s ->
has_word s(strlit "addr")key ->query_owned extra key ->sender_read_before_edit s tx key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
sender_read_before_edit t tx key.
Proof.
intros L M A Q S Run.
pose proof L as((hp & old & fresh & Ptr & Al & Limit & BsFit & TxFit & Bs & Ts & Block & _) & _).
destruct(row_binding_member s bs _ old account_index_table Block ltac:(apply in_or_app;right;left;reflexivity))
as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & v & addr & Entry & Exit & Bind & T & K & V & Body).
unfold has_word in A,Bind;rewrite A in Bind;injection Bind as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Le:ordinary_mark_layout bs pl rows count bo arr tx log buf extra en)
by(change(ordinary_mark_layout bs pl rows count bo arr tx log buf extra(state_frame en));rewrite Entry;exact L).
assert(Fe:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
refine(sender_read_carry s t tx key _ D E _ S).
- change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals(state_frame s))(strlit "ts")).
rewrite Exit,<-Entry;apply(proj1(setter_layout_globals en fin hp v Me Pe Al Limit Body));right;left;reflexivity.
- intros tab ks ns overlay R O View x Cell.
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
apply(sender_block_set_keeps en fin (table_address item) key (n2w 1) v Le Fe Me T K V Q Body).
change(transaction_peer_cell(state_frame en)x);rewrite Entry.
apply(sender_cells_peer (state_frame s) key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia) Q R O View x Cell).
Qed.
End Peers.
End Qz1dee.

Module Qz1def.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz8c2 Qz6a6 Qz8c5.
Import Qz1deb Qz1dd6 Qz10cb Qz1de8 Qz676 Qz5b0 Qz425 Qz189 Qz16b Qz581 Qz199a Qze9a Qz14e Qz67 Qz151 Qz70b Qz53c.
Definition marked_sender_read {F}(s:state 64 F) tx key:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
exists tab ks ns,leaf_table_slot s tx 8 tab /\singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key /\
memory s(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1).
Definition sender_overlay_present {F}(s:state 64 F)tx key:=
marked_sender_read s tx key /\exists tab ks ns,leaf_table_slot s tx 16 tab /\singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key.
Lemma present_sender_pair {F}(s:state 64 F)tx key protect:
sender_overlay_present s tx key ->sender_protected_pair s key protect.
Proof.
intros((Ts & r & ks & ns & Sr & V & Lane) & o & ok & onode & So & O).
exact(marked_singleton_pair s tx r o key ks (n2w 24) ns (n2w 1) ok (n2w 24) onode (n2w 1) protect Ts Sr So V Lane O).
Qed.
Section Overlay.

Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation row := (Build_record_table 16 20 24 32).
Lemma overlay_set_keeps_read (s t:state 64 F) tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
gas_cell s tx 16=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall readtab ks ns,leaf_table_slot s tx 8 readtab ->singleton_sender_view s readtab ks(n2w 24)ns(n2w 1)key ->
(forall x,singleton_sender_cells readtab ks(n2w 24)ns(n2w 1)key x \/x=node_field_word ns(n2w 1)(n2w 8) ->
memory t x=memory s x) /\(forall off,off<=64 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros L;pose proof(proj1 L)as Active;destruct L as((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart).
intros Slot M T K V (Fit & Covered) Run readtab ks ns Read View.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
set(readrow:=Build_record_table 8 20 24 32).
destruct(row_binding_member s tx _ fresh readrow Tx (or_introl eq_refl))as(xs & q & ys & ReadList & ([_ ReadSlot] & Bytes & Stride)).
change(gas_cell s tx 8=Word(table_address q))in ReadSlot;rewrite (proj2 Read) in ReadSlot;injection ReadSlot as EqRead.
assert(Iq:In q fresh)by(rewrite ReadList;apply in_elt).
destruct(proj1 Group q (in_or_app _ _ _ (or_intror Iq)))as(Ready & _).
assert(Diff:readtab<>tab).
{ apply(active_distinct_transaction_slots s bs pl rows count bo arr tx log builder 0%nat 1%nat readrow row readtab tab
Active eq_refl eq_refl ltac:(discriminate) (proj2 Read) Slot). }
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh row Tx Member)
as(pre & item & post & Eq & ([_ Field] & Size & Str)).
change(gas_cell s tx 16=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Eq,app_assoc in Unique,Full.
destruct(set_group_member s t hp combined (old++pre) item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c & n & E & C);exists c,n;split;[left;right;exact E|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M ltac:(rewrite <-Addr;exact T) K V Run)as(_ & _ & _ & _ & _ & _ & Keep).
split.
- intros x Cell;rewrite EqRead in View;try rewrite EqRead in Cell.
destruct(resident_read_owned s hp q ks ns key x Ready Bytes Stride View Cell)as[(b & len & Seg & W)|Q].
+ apply(Keep b len x);[right;exists q;split;[|exact Seg]|exact W].
rewrite Eq in Iq;apply in_app_or in Iq as[Aq|[Same|Bq]].
* apply in_or_app;left;apply in_or_app;right;exact Aq.
* subst q;congruence.
* apply in_or_app;right;exact Bq.
+ destruct(Covered x Q)as(b & len & E & W);apply(Keep b len x);[left;right;exact E|exact W].
- intros j J;unfold gas_cell;apply(Keep tx 72);[left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem first_overlay_set (s t:state 64 F) tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
sender_read_before_edit s tx key ->aligned 3 key ->gas_cell s tx 16=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros Group (Ts & readtab & overlay & top & rk & rn & Read & Over & View & Lane & EndO & Low & O)
KeyAlign Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as <-.
destruct(O)as(ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *;pose proof(proj1 Q)as Fit.
pose proof Layout as((Lo & NR & Lim) & Base & KN & _).
assert(Out:forall j,j<20 ->outside_table tab ord cap(byte_align(byte_offset key j))).
{ intros j J;right;unfold byte_align;rewrite w2n_align,byte_offset_value by lia.
apply aligned_w2n in KeyAlign;change(w2n key mod 8=0)in KeyAlign;change(w2n ord+(cap+1)*8<=(w2n key+j)/8*8);lia. }
assert(Sep:w2n(slot_address ks(n2w 1)24)+20<=w2n key).
{ unfold slot_address;change(w2n(n2w 1:word 64))with 1;rewrite byte_offset_value by(pose proof(w2n_lt ns);unfold cap in *;lia);unfold cap in *;lia. }
destruct(empty_sender_set_member s t tab(n2w 1)24 ks ns ord(n2w 0)cap (Word value)key ret
M T K V ltac:(discriminate) Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Layout Out Fit (or_introl Sep) Run)as(Ov & Value).
destruct(overlay_set_keeps_read s t tab key value ret Group Slot M T K V Q Run readtab rk rn Read View)as(Keep & Header).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
pose proof Group as((hp & old & fresh & Ptr & A & Limit & _) & _).
destruct(setter_layout_globals s t hp ret M Ptr A Limit Run)as(Globals & _).
split.
- split;[rewrite Globals by(right;left;reflexivity);exact Ts|exists readtab,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ks,ns;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|exact Ov].
Qed.
End Overlay.
End Qz1def.

Module Qz1df0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz8c2 Qz6a6 Qz8c5.
Import Qz1deb Qz1dd6 Qz10cb Qz1de8 Qz676 Qz5b0 Qz425 Qz189 Qz16b Qz581 Qz199a Qze9a Qz14e Qz67 Qz151 Qz70b Qz53c.
Import Qz1def Qz70d Qz674.
Import Qz15e6 Qzd52.
Section Carry.
Context {F:Type}(bs pl rows count bo arr tx log buf key:word 64).
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation solo := (sender_regions(fun _ _=>False)key).
Local Abbreviation peer := (transaction_peer_cell bs pl rows count bo arr tx log buf solo (F:=F)).
Lemma sender_record_peer (s:state 64 F) j:
w2n tx+72<dimword 64 ->j<=64 ->peer s (tx+n2w j)%w.
Proof.
intros Fit J hp old fresh Ptr Bl Tr Gr;exists tx,72;split;[left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma sender_resident_peer (s:state 64 F) off tab ks ns x:
In (Build_record_table off 20 24 32)tx_rows ->
leaf_table_slot s tx off tab ->singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->
query_owned solo key ->
singleton_sender_cells tab ks(n2w 24)ns(n2w 1)key x \/x=node_field_word ns(n2w 1)(n2w 8) ->peer s x.
Proof.
intros Member [_ Slot] View [_ Query] C hp old fresh Ptr Bl Tr Gr.
destruct(row_binding_member s tx _ fresh _ Tr Member)as(xs & q & ys & Eq & ([_ Field] & Bytes & Stride)).
change(gas_cell s tx off=Word(table_address q))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In q fresh)by(rewrite Eq;apply in_elt).
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & _).
rewrite Addr in View,C.
destruct(resident_read_owned s hp q ks ns key x Ready Bytes Stride View C)as[(b & len & Seg & W)|Q].
- exists b,len;split;[right;right;exists q;auto|exact W].
- destruct(Query x Q)as(b & len & E & W);exists b,len;split;[right;left;exact E|exact W].
Qed.
Lemma sender_present_transport (s t:state 64 F):
w2n tx+72<dimword 64 ->query_owned solo key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,peer s x ->memory t x=memory s x) ->sender_overlay_present s tx key ->sender_overlay_present t tx key.
Proof.
intros Fit Q G D E Keep ((Ts & r & rk & rn & [Dr Sr] & Vr & Lane) & o & ok & onode & [Do So] & Vo).
assert(Frame:forall j tab ks ns,In(Build_record_table j 20 24 32)tx_rows ->j<=64 ->leaf_table_slot s tx j tab ->
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->leaf_table_slot t tx j tab /\
singleton_sender_view t tab ks(n2w 24)ns(n2w 1)key /\
memory t(node_field_word ns(n2w 1)(n2w 8))=memory s(node_field_word ns(n2w 1)(n2w 8))).
{ intros j tab ks ns Member J Slot View.
pose proof(sender_resident_peer s j tab ks ns)as Geo.
split;[split;[rewrite D;exact(proj1 Slot)|unfold gas_cell;rewrite Keep by(apply sender_record_peer;assumption);exact(proj2 Slot)]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros x C;apply Keep;apply(Geo x Member Slot View Q (or_introl C))|exact View]|].
apply Keep;apply(Geo _ Member Slot View Q (or_intror eq_refl)). }
destruct(Frame 8 r rk rn (or_introl eq_refl) ltac:(lia) (conj Dr Sr) Vr)as(Sr' & Vr' & L).
destruct(Frame 16 o ok onode (or_intror(or_introl eq_refl)) ltac:(lia) (conj Do So) Vo)as(So' & Vo' & _).
split;[split;[rewrite G;exact Ts|exists r,rk,rn;split;[exact Sr'|split;[exact Vr'|congruence]]]|exists o,ok,onode;auto].
Qed.
Theorem sender_peer_extent (s:state 64 F)(extra:word 64->N->Prop) hp:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->heap_ptr_at s hp ->extra key 24 ->
w2n log+journal_bytes<=w2n tx ->w2n tx<=w2n key ->
forall x,peer s x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes).
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Hp Own Before After x Geo.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End).
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span s hp q b len Ready Seg)as(_ & Bound).
assert(Away:segment_apart log journal_bytes b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;left;right;auto|exact Seg]. }
unfold segment_apart in Away;lia.
Qed.
End Carry.
End Qz1df0.

Module Qz1df1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz8c2 Qz6a6 Qz8c5.
Import Qz1deb Qz1dd6 Qz10cb Qz1de8 Qz676 Qz5b0 Qz425 Qz189 Qz16b Qz581 Qz199a Qze9a Qz14e Qz67 Qz151 Qz70b Qz53c.
Import Qz1def Qz70d Qz674.
Import Qz15e6 Qzd52.
Import Qz1df0.
Definition sender_phase {F}(live:bool)(s:state 64 F)tx key:=
if live then sender_overlay_present s tx key else sender_read_before_edit s tx key.
Lemma sender_phase_older {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra hp key live:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->heap_ptr_at s hp ->extra key 24 ->aligned 3 key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->sender_phase live s tx key ->sender_phase live t tx key.
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Hp Own Al G D E Keep Phase.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,transaction_peer_cell bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(instance_span s hp q b len (proj1(proj1 Gr q (in_or_app _ _ _ (or_intror I)))) Seg);lia. }
destruct live.
- exact(sender_present_transport bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia) Q G D E Cells Phase).
- refine(sender_read_carry s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(sender_cells_peer bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Q R O Vw x X).
Qed.
End Qz1df1.

Module Qz1df2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz8c2 Qz6a6 Qz8c5.
Import Qz1deb Qz1dd6 Qz10cb Qz1de8 Qz676 Qz5b0 Qz425 Qz189 Qz16b Qz581 Qz199a Qze9a Qz14e Qz67 Qz151 Qz70b Qz53c.
Import Qz1def Qz70d Qz674.
Import Qz15e6 Qzd52.
Import Qz1df0.
Import Qz1df1.
Lemma sender_phase_between {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory t x=memory s x) ->sender_phase live s tx key ->sender_phase live t tx key.
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,transaction_peer_cell bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply(Keep hp Hp).
2:{ destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(instance_span s hp q b len (proj1(proj1 Gr q (in_or_app _ _ _ (or_intror I)))) Seg);lia. }
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span s hp q b len Ready Seg)as(B & Top).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
destruct live.
- exact(sender_present_transport bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia) Q G D E Cells Phase).
- refine(sender_read_carry s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(sender_cells_peer bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Q R O Vw x X).
Qed.
End Qz1df2.

Module Qz1df3.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qze0 Qz2e9 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qzfe8.
Import Qzfea Qz1d0.
Import Qz1058.
Import Qz1059 Qz13a3 Qzfc Qzf7 Qzbb4 Qz327 Qz31f Qzae5 Qz1057 Qz330 Qzef Qzfe5 Qz318.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import Qz15e8 Qz38a.
Import Qz15e9 Qz15ed Qz63 Qz15ee Qzbb5 Qz69 Qz161b Qzbb1 Qze3 Qzbb3 Qz1252.
Import Qz19cd Qz19be Qz19bf Qz19cc Qz19c0 Qz19bd Qz1068 Qz161e Qz1e Qz1393 Qz1643 Qz473 Qz1392 Qzd50 Qz17c Qz1da Qz15e7 Qze50 Qz161c Qz15ea Qz1615 Qz615 Qz479 Qz164a.
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Import Qz121e Qz624 Qz105f.
Definition price_family:=Eval vm_compute in fwd_iter 16 [strlit "calculate_blob_gas_price"].
Definition price_member f:=memb f price_family.
End Qz1df3.

Module Qz1df4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1df3 Qz121e Qz19cc Qzc85 Qz876 Qz1197 Qz32a Qzccc Qz6ad Qz10aa Qz17c Qz1c3 Qz140b Qzd51.
Local Abbreviation body:=(blob_price_body).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example keep_names:writer_keys_ok price_member names body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_admission_price input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body s ->
w2n bs<=floor ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall a,w2n bs<=w2n a ->memory t a=memory s a.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(owner & ws & B & W & Space).
pose proof Layout as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _ & _ & Bs & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzccc.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qzccc.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as <-.
assert(Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)
by(intros a Above;exact(blob_price_high_words start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;
specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Grp:active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(active_table_frame s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl))))
Dom Byte (fun a L _=>High a L)). }
split;[exact(ordinary_mark_layout_older s t bs pl rows n bo arr tx log buf extra h h Layout Grp H Ht (N.le_refl _) Dom Byte (fun a L _=>High a L))|].
split;[|exact High].
exact(scan_catalog_above_block s t bs pl rows n bo arr tx log buf cell dir floor h h Ms Group Scan Floor H Ht A ltac:(lia)
Dom Byte (fun a L _=>High a L)(fun nm I=>Names nm (or_intror I))).
Qed.
End Qz1df4.

Module Qz1df5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_admission_suffix_regions (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v) ->
(forall u v r,reached checked_account_tail s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros pair D start Out Site Floor Cell Buf Early End Own DataWatch CodeWatch PriceWatch Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr (L & C & W);split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(DataWatch u v (f_equal (@memory _ _)Fr) W)]. }
assert(Calls:lexical_frame_calls checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as(L & Scan & W).
apply(Frame z (state_frame z) eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code_regions input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Cell Buf Early End Own L Scan Exec)as(Lz & Cz & Words);exact(conj Lz(conj Cz(CodeWatch en z val Inner Me L W Exec Words))).
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);exact(conj Lz(conj Cz(PriceWatch en z val Seen Exec L Keep W))).
- rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);exact(conj Lz(conj Cz(DataWatch en z (f_equal fst Data) W))). }
apply(Frame (state_frame t) t eq_refl).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I (Frame s (state_frame s) eq_refl Initial)).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control checked_account_tail s pair p Sp).
Qed.
Theorem ordinary_admission_suffix_words input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->w2n bs<=w2n a ->w2n(block_key_address bs)+52<=w2n a ->
memory t a=memory s a.
Proof.
intros D start Out Site Floor Cell Buf Early End Own Run L C.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->contained_word b len a ->
w2n bs<=w2n a ->w2n(block_key_address bs)+52<=w2n a ->memory v a=memory s a).
apply(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End Own).
- intros u v Eq W b len a O A Lo Hi;rewrite Eq;exact(W b len a O A Lo Hi).
- intros u v r R Mu Lu W Exec Words b len a O A Lo Hi.
rewrite(Words b len a O A (or_intror Hi));exact(W b len a O A Lo Hi).
- intros u v r R Exec Lu Words W b len a O A Lo Hi.
rewrite(Words a Lo);exact(W b len a O A Lo Hi).
- exact Run.
- exact(conj L(conj C(fun _ _ _ _ _ _ _=>eq_refl))).
Qed.

Theorem ordinary_admission_suffix_calls (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v r,reached checked_account_tail s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Init.
refine(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End _ DataWatch _ PriceWatch Run Init).
- intro Low;left;split;[apply Qzdef.active_key_region|exact Low].
- intros u v r R Mu L W Exec _;exact(CodeWatch u v r R Mu L W Exec).
Qed.

Theorem ordinary_admission_suffix_observed (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v,ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Initial.
exact(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key
D Out Site Floor Cell Buf Early End DataWatch CodeWatch (fun u v r _ _ L Keep W=>PriceWatch u v L Keep W) Run Initial).
Qed.
End Qz1df5.

Module Qz1df6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Local Abbreviation check := (function_body guestFn_check_transaction).



Local Example check_decl:FLOOKUP guest_table(strlit "check_transaction")=
Some([(strlit "tx",One);(strlit "sender",One)],(check,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma check_sender_argument {F}(s:state 64 F) vs pc ls rt:
code s=guest_table ->extra.OPT_MMAP(eval s)tx_args=Some vs ->
lookup_code(code s)(strlit "check_transaction")vs=Some(pc,(ls,rt)) ->
FLOOKUP ls(strlit "sender")=FLOOKUP(locals s)(strlit "sender").
Proof.
intros Code;unfold tx_args;cbn [extra.OPT_MMAP eval loc].
destruct(FLOOKUP(locals s)(strlit "tx"))as[x|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "sender"))as[y|];[|discriminate].
intros [= <-] Look;unfold lookup_code in Look;rewrite Code,check_decl in Look.
destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate];reflexivity.
Qed.

Theorem price_check_path input ctxt s0 k out p e lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
exists bound en z value,child_run admission_binding p after_check bound /\
caller_path environment_mark environment_allocation e after_check bound /\
reached output_init out check en /\evaluate(check,en)=(Some(panSem.Return value),z) /\lower<=clock z /\
state_frame en=state_frame p /\state_frame bound=state_frame z /\
FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender") /\
FLOOKUP(locals bound)(strlit "sender")=FLOOKUP(locals p)(strlit "sender").
Proof.
intros D start Out Site Path Cut.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
eexists;exists en,z,value;exact(conj Edge(conj Tail(conj Here(conj Run(conj (N.le_trans _ _ _ Cut Time)(conj eq_refl(conj eq_refl(conj Slot eq_refl)))))))).
Qed.
End Qz1df6.

Module Qz1df7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz17c Qz3 Qz8e8 Qzab6 Qz6ad.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Import Qz15c8 Qz1de1 Qz13b7.
Theorem ordinary_optional_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr storage rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra(F:=HostMemory.HostMemory)).
set(Scan:=fun u=>withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell directory floor (F:=HostMemory.HostMemory)).
refine(proj2(proj2(owned_catalog_optional_observer extra (fun u=>Layout u /\Scan u /\storage_root_cells tx storage u)
_ _ _ s t addr rv Ms (conj L(conj C Empty)) Q Addr _ Run))).
- intros u v Frame (Lu & Cu & E);split;[change(Layout(state_frame v));rewrite Frame;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(storage_root_cells tx storage (state_frame v));rewrite Frame;exact E.
- intros u v a Mu (Lu & Cu & E) Qu A Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a Mu Lu Cu A Qu Mark)as(Lv & Cv & _).
exact(conj Lv(conj Cv (ordinary_transaction_mark_storage bs pl rows n bo arr tx log buf storage extra u v a Mu Lu A Qu Mark E))).
- intros u v a r Mu (Lu & Cu & E) Qu A Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a r Mu Lu Cu A Qu Mark)as(Lv & Cv & _).
exact(conj Lv(conj Cv (ordinary_record_mark_storage bs pl rows n bo arr tx log buf storage extra u v a r Mu Lu A Qu Mark E))).
- intros u v r Here (Lu & Cu & E) Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
pose proof(reached_trans _ _ _ _ _ _ At Here)as Full.
destruct(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D Full Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & _).
split;[exact Lv|split;[exact Cv|]].
pose proof Lu as((h & _ & _ & Hp & _ & High & _) & _).
apply(storage_root_older bs pl rows n bo arr tx log buf storage extra u v h Lu Hp Low Above E).
intros x Lo End;apply(witness_word_kept u v x r (path_code _ _ (proj1 M) _ _ Full));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v h nib x lower r D Full Hp High End Nu ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
Qed.
End Qz1df7.

Module Qz1df8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz15c8 Qz1194 Qzab5 Qzbfc Qzddd Qz109b Qz450 Qz3 Qz906 Qz1c6 Qz1c3 Qz64.
Local Abbreviation account := (function_body guestFn_get_account).
Import Qz1ddd Qz1de1 Qz1df7 Qzef.
Theorem ordinary_account_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr storage rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(ordinary_optional_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr storage v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time Low Above Empty)as Ez.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time)as(Lz & Cz & _).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
change(storage_root_cells tx storage (state_frame t));rewrite Result;change(storage_root_cells tx storage mid).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Ez].
assert(E:reached Qz1e.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
exact(storage_root_older bs pl rows n bo arr tx log buf storage extra b mid hp Lb Ptr Low Above Ez (fun a _ H=>Keep a H)).
Qed.
End Qz1df8.

Module Qz1df9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6 Qz1099.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Definition second_account_tail:=match second_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example shape_checks:first_before mark environment_mark after_check=Some second_account_site /\
arithmetic_prefix mark after_check=true /\spine_slot mark(strlit "sender")after_check=true /\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]second_account_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1df8 Qz1de1 Qz158.
Theorem second_account_regions input ctxt s0 k out p e lower key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
has_word p(strlit "sender")key ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor (regions:word 64->N->Prop),
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\
(forall b len a,regions b len ->contained_word b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze50.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+ intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+ intros storage Below Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia) Below Above Ee).
Qed.
End Qz1df9.

Module Qz1dfa.
Import alignment.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz784 Qz1dd0 Qz1dd7 Qz1dd6 Qz19d2 Qz1dcf Qz159 Qz670 Qz1dd9 Qz15e7 Qz19bf Qz1615 Qze50 Qzf7 Qz19ce Qz161e Qz161d Qze0 Qzfc Qz150 Qz1744 Qz63 Qz5d5.
Import Qz15c7 Qz15e6 Qz1df1 Qz1df2 Qz1def Qz1ddb Qzad2 Qzb04 Qz1dec Qz1df9 Qz17c Qz1623.
Example environment_sender_slots:
spine_slot environment_mark(strlit "sender")second_account_tail=true /\
spine_slot mark_msg(strlit "sender")environment_allocation=true /\
keeps_key(strlit "ts")preserves_transaction_pointer environment_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem sender_at_creation {F}(start e a u:state 64 F)bs pl rows count bo arr tx log buf key (mv:word 64) extra:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->reached msg_node a creation_branch u ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
ordinary_mark_layout bs pl rows count bo arr tx log buf extra e ->extra key 24 ->aligned 3 key ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n key ->has_word e(strlit "sender")key ->
sender_overlay_present e tx key ->has_word u(strlit "sender")key /\sender_overlay_present u tx key.
Proof.
intros M B At Path Site Bound Sender Keep Layout Own Al Floor Key Name Present.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ R Site)as All.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(path_mapped _ _ _ _ Me All)as Mu.
destruct environment_sender_slots as(_ & Slot & Ts).
split;[unfold has_word;rewrite Sender,(spine_slot_sound _ _ _ _ _ _ Path Slot);exact Name|].
apply(sender_phase_between e u bs pl rows count bo arr tx log buf extra key true Layout Own Al Key);[| | | |exact Present].
- exact(proj2(reached_keeps_key _ _ (proj1 message_transaction_pointer) _ _ _ _ (proj1 Me) Ts All)).
- rewrite(proj2 Mu);exact(eq_sym(proj2 Me)).
- exact(Qze50.reached_byte_order _ _ _ _ All).
- intros h H x Above Below.
pose proof Layout as((hp & old & fresh & Ptr & _ & Lim & _) & _).
unfold heap_ptr_at in Ptr;pose proof H as H';unfold heap_ptr_at in H';rewrite H' in Ptr;injection Ptr as <-.
rewrite(Keep x ltac:(change(w2n sponge_frontier)with 2701132496 in Floor;lia) ltac:(pose proof(Bound h H);lia)).
exact(environment_message_word e a h _ _ x Me H Lim (initialized_environment_sponge start e M B At) Path ltac:(lia) Below).
Qed.
End Qz1dfa.

Module Qz1dfb.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz3b8 Qz4f9 Qz44a Qz31e Qz19d2 Qz19ce Qz19cd Qzad2.
Section Route.
Variable mark:prog 64->bool.
Variable allowed:funname->bool.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Fixpoint binding_route_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],DecCall _ _ f _ q=>mark p &&allowed f &&excludes_site mark allowed q
|seq_first::r,Seq a b=>negb(mark p) &&excludes_site mark allowed b &&binding_route_check r a
|seq_second::r,Seq a b=>negb(mark p) &&excludes_site mark allowed a &&binding_route_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(mark p) &&binding_route_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(mark p) &&allowed f &&binding_route_check r b
|_,_=>false end.
Theorem binding_route_sound {F} ds:forall p(s w:state 64 F) q,binding_route_check ds p=true ->code s=guest_table ->reached p s q w ->mark q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[binding_route_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end.
destruct(reach_first _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(child_code _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(excluded_reach _ _ closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(reach_first _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[binding_route_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _] end;
apply negb_true_iff in Chk;congruence. }
pose proof(child_code _ _ _ _ C Step)as Ct.
destruct d,p;cbn[binding_route_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end;
inversion Step;subst;
try(exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(excluded_reach _ _ closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
End Route.
Definition address_table_path:=binding_tail::List.repeat seq_second 7.
Example address_table_check:
forallb(excluded_entry aa_binding preserves_transaction_pointer)(functions guestAst)=true /\
binding_route_check aa_binding preserves_transaction_pointer address_table_path msg_node=true /\aa_binding aa_node=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_address_table {F}(a sn:state 64 F):
code a=guest_table ->reached msg_node a aa_node sn ->follows_route address_table_path msg_node a aa_node sn.
Proof.
destruct address_table_check as(Closed & Path & Mark);intros C R.
exact(binding_route_sound _ _ Closed _ _ _ _ _ Path C R Mark).
Qed.
End Qz1dfb.

Module Qz1dfc.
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
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz161d.
Import Qz1d7a Qz18 Qz4a Qz1c Qze0 Qze3.
Definition record_store_offset key(p:prog 64):option(word 64*exp 64):=match p with
|Store(Op asm.Add[Var Local k;Const off])rhs=>if decide(k=key) then Some(off,rhs)else None
|_=>None end.
Lemma record_store_offset_sound key p off rhs:record_store_offset key p=Some(off,rhs) ->p=Store(increment key off)rhs.
Proof.
destruct p;try discriminate;intros Found;unfold record_store_offset in Found.
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v eqn:? in Found;try discriminate end;
try (destruct(decide _)as[->|]in Found;[|discriminate]);injection Found as <- <-;unfold increment;congruence.
Qed.
Fixpoint record_store_prefix(n:nat)(key:mlstring)(bytes:N)(mark:prog 64->bool)(p:prog 64):option(prog 64):=
match n with O=>Some p|S rest=>match p with Seq put tail=>
if mark p then None else match record_store_offset key put with Some(off,_)=>if w2n off<?bytes then record_store_prefix rest key bytes mark tail else None|None=>None end
|_=>None end end.
Theorem record_store_prefix_word {F} n key bytes mark p tail:
record_store_prefix n key bytes mark p=Some tail ->forall(s cut:state 64 F)base a,
mapped s ->has_word s key base ->w2n a<w2n base ->w2n base+bytes<dimword 64 ->
evaluate(before_mark mark p,s)=(None,cut) ->
exists u,reached p s tail u /\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s /\globals u=globals s /\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn [record_store_prefix];intros Found s cut base a M K Low Fit Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(record_store_offset key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(w2n w<?bytes)eqn:Bound in Found;[apply N.ltb_lt in Bound|discriminate Found].
cbn [before_mark]in Run;rewrite Off in Run;destruct(seq_done _ _ _ _ Run)as(mid & Put & Rest).
pose proof(record_store_offset_sound _ _ _ _ Id)as ->.
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply frame_slot_offset;lia).
destruct(mapped_store_effect_before _ _ _ _ _ a None M (increment_eval s _ _ w K) ltac:(rewrite D;lia) Put)as(L & G & W).
assert(Km:has_word mid key base)by(unfold has_word;rewrite L;exact K).
destruct(IH _ Found mid cut base a (mapped_preserved _ _ _ _ Put M) Km Low Fit Rest)as(u & Site & E & Lu & Gu & Wu).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
End Qz1dfc.

Module Qz1dfd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz874 Qz873 Qz6aa Qzd4 Qz3 Qzcf0 Qz18 Qz2ac Qz81 Qzefe Qze97 Qz137c Qz5 Qz670 Qzdf2 Qzd65 Qz1 Qz675 Qze99 Qzc08 Qz6a5 Qz159 Qzc06 Qze96 Qz8c5 Qz4f.
Open Scope N_scope.

Import Qzebc Qzeed Qz770 Qz4a2 Qz63 Qzef0.
Import panProps.
Local Opaque evaluate guest_table.




Import panLang.
Import SourceSemantics.
Import Qz450 Qz23 Qz1e Qze1 Qze3 Qz8ae Qz6f8 Qz8ad Qz776 Qz173 Qz4a6 Qz3b8 Qz4f9 Qz3de Qz67.
Local Opaque guestAst.
Local Definition fields(p:prog 64):=match p with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
End Qz1dfd.

Module Qz1dfe.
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
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz161d.
Import Qz1d7a Qz18 Qz4a Qz1c Qze0 Qze3.
Import Qz330 Qz51 Qz1dfc Qz3b8 Qz4f9.
Theorem record_stores_keep_older_cells {F} n key bytes mark p tail:
record_store_prefix n key bytes mark p=Some tail ->forall(s u:state 64 F)base,
follows_route (List.repeat seq_second n) p s tail u ->
mapped s ->has_word s key base ->w2n base+bytes<dimword 64 ->
locals u=locals s /\globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\
forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
revert p;induction n as[|n IH];intros p;cbn[record_store_prefix];intros Found s u base Path M K Fit.
- destruct Path as(_ & ->);auto.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(record_store_offset key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(w2n w<?bytes)eqn:Bound in Found;[apply N.ltb_lt in Bound|discriminate Found].
destruct Path as(q & mid & [= <-] & Edge & Tail).
apply seq_child_cases in Edge as[(Eq & ->)|(Eq & Put)];[exact(IH _ Found s u base Tail M K Fit)|].
pose proof(record_store_offset_sound _ _ _ _ Id)as Shape;subst p1.
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply frame_slot_offset;lia).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & Glob).
assert(Km:has_word mid key base)by(unfold has_word;rewrite Loc;exact K).
destruct(IH _ Found mid u base Tail (mapped_preserved _ _ _ _ Put M) Km Fit)as(L & G & Dom & Byte & Older).
destruct(evaluate_invariants _ _ _ _ Put)as(D0 & _ & B0 & _).
split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]].
intros cell Low;rewrite Older by exact Low.
exact(proj2(proj2(mapped_store_effect_before _ _ _ _ _ cell None M (increment_eval s _ _ w K) ltac:(rewrite D;lia) Put))).
Qed.


Import SourceSemantics.
Import Qz1dfd Qz4a6 Qz159 Qzde Qz4f Qz63 Qzebc Qzeed Qzc06 Qze99 Qze97 Qzc08 Qz670 Qz8ad Qz23 Qz2ac.
End Qz1dfe.

Module Qz1dff.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qz19d2 Qz3b8 Qz1628 Qz1d7a Qzd4 Qz4a Qze1 Qz81 Qz18 Qz23 Qzf7 Qz159 Qz31e Qz1 Qz1c5 Qz19ce.
Open Scope N_scope.

Local Definition not_store(p:prog 64):=match p with Store _ _=>false|_=>true end.
Local Lemma initial_store_frame {F}(l:list(N*exp 64))k ds(s t:state 64 F) target mv cell:
not_store k=true ->mapped s ->has_word s(strlit "m")mv ->
(forall off e,List.In(off,e)l ->w2n cell<w2n mv+off<dimword 64) ->
follows_route(List.repeat seq_second(List.length l)++ds)(seq_stores l k)s target t ->
exists u,mapped u /\locals u=locals s /\memory u cell=memory s cell /\follows_route ds k u target t.
Proof.
revert s;induction l as[|[o e]l IH];intros s K M Msg Bounds Path.
- exists s;auto.
- cbn[List.length List.repeat List.app seq_stores]in Path.
assert(Diff:m_store o e<>seq_stores l k).
{ destruct l as[|[j val]l];cbn[seq_stores];[intros <-;discriminate K|discriminate]. }
destruct(route_after_seq _ _ _ _ _ _ Path Diff)as(mid & Put & Rest).
destruct(Bounds o e(or_introl eq_refl))as(Lo & Hi).
destruct(mapped_store_effect_before _ _ _ _ _ cell None M (increment_eval s _ _ (n2w o) Msg)
ltac:(rewrite off_word by exact Hi;exact Lo) Put)as(L & G & Word).
destruct(IH mid K(mapped_preserved _ _ _ _ Put M) ltac:(unfold has_word;rewrite L;exact Msg)
(fun off rhs In=>Bounds off rhs(or_intror In)) Rest)as(u & Mu & Loc & Keep & End).
exists u;split;[exact Mu|split;[congruence|split;[congruence|exact End]]].
Qed.

Local Definition leading_fields:=List.firstn 3 msg_store_list.
Local Definition trailing_fields:=List.skipn 4 msg_store_list.
Local Definition after_target:=seq_stores trailing_fields aa_node.
Local Definition target_store:=m_store 24(tx_load 152).
Local Example target_fields:msg_cont=seq_stores leading_fields(Seq target_store after_target).
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_target_store {F}(s sn:state 64 F) mv tx r:
mapped s ->has_word s(strlit "m")mv ->has_word s(strlit "tx")tx ->
w2n tx+160<=w2n mv ->w2n mv+176<dimword 64 ->gas_cell s tx 152=Word r ->
follows_route(List.repeat seq_second 7)msg_cont s aa_node sn ->gas_cell sn mv 24=Word r.
Proof.
intros M Msg Tx Fit Limit Cell Route.
assert(Old:w2n(tx+n2w 152)%w=w2n tx+152)by(apply off_word;lia).
assert(Field:w2n(mv+n2w 24)%w=w2n mv+24)by(apply off_word;lia).
rewrite target_fields in Route.
destruct(initial_store_frame leading_fields (Seq target_store after_target) (seq_second::List.repeat seq_second 3)
s sn aa_node mv (tx+n2w 152)%w eq_refl M Msg ltac:(intros off e I;cbn[leading_fields msg_store_list List.firstn List.In]in I;
destruct I as[E|[E|[E|[]]]];injection E as <- <-;lia) Route)as(u & Mu & Lu & Older & Rest).
destruct(route_after_seq _ _ _ _ _ _ Rest ltac:(discriminate))as(v & Put & Tail).
assert(MuMsg:has_word u(strlit "m")mv)by(unfold has_word;rewrite Lu;exact Msg).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite Lu;exact Tx).
destruct(m_store_frame u v 24(tx_load 152)mv Put MuMsg (fun val Ev=>scalar_load_word _ _ _ Ev))
as(w & Eval & _ & Stored & _ & Lv & _).
pose proof(read_cell_word u _ _ _ (increment_eval u _ _ (n2w 152) Tu) Eval)as W.
rewrite Older in W;unfold gas_cell in Cell;rewrite Cell in W;injection W as <-.
destruct(initial_store_frame trailing_fields aa_node [] v sn aa_node mv (mv+n2w 24)%w eq_refl
(mapped_preserved _ _ _ _ Put Mu) ltac:(unfold has_word;rewrite Lv;exact MuMsg)
ltac:(intros off e In;cbn[trailing_fields msg_store_list List.skipn List.In]in In;
destruct In as[E|[E|[E|[]]]];injection E as <- <-;lia) Tail)as(last & _ & _ & Same & _ & ->).
unfold gas_cell;rewrite Same;exact Stored.
Qed.
End Qz1dff.
