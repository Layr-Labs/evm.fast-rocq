From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0006 ProofBatch0018 ProofBatch0007 ProofBatch0002 ProofBatch0012 ProofBatch0001 ProofBatch0021 ProofBatch0028 ProofBatch0025 ProofBatch0004 ProofBatch0014 ProofBatch0020 ProofBatch0009 ProofBatch0005 ProofBatch0010 ProofBatch0008 ProofBatch0011 ProofBatch0023 ProofBatch0026 ProofBatch0024 ProofBatch0027.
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

Module Qz3a0.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39d Qz70 Qz18f Qzca.
Definition auth_fields:=match prefix_target (decl_name "a") [] (list_decoder_body guestFn_decode_authorizations) with
|Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition auth_base_key:=strlit "a".
Definition field_reader (f:mlstring):=bool_decide(f=strlit "tx_scalar_u256" \/f=strlit "tx_scalar_word" \/f=strlit "tx_fixed_bytes").
Definition write_offset (e:exp 64):option N:=match e with
|Op asm.Add [Var Local key;Const off]=>if decide(key=auth_base_key) then Some(w2n off) else None
|_=>None end.
Fixpoint writes_record (p:prog 64):bool:=match p with
|Seq l r=>Qz3e.framed auth_base_key l && writes_record l && writes_record r
|DecCall k _ f _ q=>bool_decide(k<>auth_base_key) && field_reader f && writes_record q
|Call (Some(Some(Local,_),None)) f _=>field_reader f
|Store dst _=>match write_offset dst with Some k=>k <? 120|None=>false end
|Assign Local _ _=>true|_=>false end.
Example checked_auth_fields:writes_record auth_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scalar_word_preserves {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_tx_scalar_word,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & z & u & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_item,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(read_only_sound _ (@no_reads_sound F) q eq_refl st u _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Tail end.
exact(eq_trans Tail (scalar_decoder_preserves (set_locals ls(dec_clock s)) z _ C Call)).
Qed.
Lemma field_reader_frame {F} f (vs:list(panSem.v 64)) pc ls sh (s t:state 64 F) ret:
field_reader f=true ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->code s=guest_table ->
evaluate(pc,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros Read L C E;unfold field_reader in Read;apply bool_decide_spec in Read;destruct Read as [->|[->| ->]].
all:rewrite <-C in L.
- assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_u256,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->;exact(signature_scalar_preserves s t ret C E).
- assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_word")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)],(function_body guestFn_tx_scalar_word,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->;exact(scalar_word_preserves s t ret C E).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->;exact(fixed_bytes_frame s t ret C E).
Qed.

Lemma write_offset_value {F} (s:state 64 F) e off base:
write_offset e=Some off ->has_word s auth_base_key base ->eval s e=Some(ValWord(base+n2w off)%w).
Proof.
intro E;unfold write_offset in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end.
injection E as <-;subst;rewrite n2w_w2n;apply increment_eval.
Qed.

Definition below_record {F} (s t:state 64 F) (base:word 64):=globals t=globals s /\
forall a,w2n a<w2n base ->memory t a=memory s a.
Lemma data_below_record {F} (s t:state 64 F) (base:word 64):
memory_globals t=memory_globals s ->below_record s t base.
Proof. intros H;unfold memory_globals in H;injection H as G M;split;[congruence|intros;congruence]. Qed.
Lemma below_trans {F} (s u t:state 64 F) (base:word 64):
below_record s u base ->below_record u t base ->below_record s t base.
Proof. intros (Gu & Mu) (Gt & Mt);split;[congruence|intros a A;rewrite Mt,Mu by assumption;reflexivity]. Qed.
Theorem checked_writes_record {F} pr:writes_record pr=true ->forall (s t:state 64 F) base,
mapped s ->has_word s auth_base_key base ->w2n base+120<=dimword 64 ->
evaluate(pr,s)=(None,t) ->below_record s t base.
Proof.
induction pr;cbn [writes_record];intros Check s0 t base M A Room Run;try discriminate Check.
- destruct v;try discriminate Check;destruct(assignment_state _ _ _ _ Run) as (x & _ & ->);apply data_below_record;reflexivity.
- destruct(write_offset e) as [off|] eqn:Of;[|discriminate Check];apply N.ltb_lt in Check.
split;[exact(proj2(store_keeps_bindings _ _ _ _ Run))|eapply store_above;[exact M|eapply write_offset_value;eassumption|rewrite frame_slot_offset by lia;lia|exact Run]].
- apply Bool.andb_true_iff in Check as (Both & R);apply Bool.andb_true_iff in Both as (Frame & L).
destruct(seq_done _ _ _ _ Run) as (u & E & End);apply(below_trans _ u _ _).
+ exact(IHpr1 L _ _ _ M A Room E).
+ apply(IHpr2 R _ _ _ (mapped_preserved _ _ _ _ E M));[unfold has_word;rewrite(Qz3e.framed_sound _ _ Frame _ _ _ E Logic.I);exact A|exact Room|exact End].
- destruct o as [[[[kind dst]|] [handler|]]|];try discriminate Check;destruct kind;try discriminate Check.
destruct(assignment_call _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & _ & L & Call & ->).
rewrite(proj1 M) in L;apply data_below_record;exact(field_reader_frame _ _ _ _ _ (set_locals ls(dec_clock s0)) _ _ Check L (proj1 M) Call).
- apply Bool.andb_true_iff in Check as (Both & Rest);apply Bool.andb_true_iff in Both as (Ne & Read);apply bool_decide_spec in Ne.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s0)) _ _ Call M).
assert(Ab:has_word bound auth_base_key base) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact A).
apply(below_trans s0 bound last base);[apply data_below_record;exact(field_reader_frame _ _ _ _ _ (set_locals ls(dec_clock s0)) _ _ Read L (proj1 M) Call)|exact(IHpr Rest _ _ _ Mb Ab Room Body)].
Qed.

Definition auth_row:=list_decoder_body guestFn_decode_authorizations.
Definition bind_row:=Dec auth_base_key One (indexed_address(strlit "recs")(strlit "i")120) auth_fields.
Example auth_row_path:prefix_target(decl_name "a")[strlit "recs";strlit "i"] auth_row=Some bind_row.
Proof. reflexivity. Qed.
Example auth_row_prefix:prefix_protects(decl_name "a")auth_row=true.
Proof. reflexivity. Qed.
Import Qz392.
Theorem auth_row_preserves {F} (s t:state 64 F) p i n cell:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->w2n i<n ->
w2n p+120*n<=dimword 64 ->w2n cell+8<=w2n p ->
evaluate(auth_row,s)=(None,t) ->protected_transition s t cell.
Proof.
intros M P I Lt Fit Low Run hp fp sp Ptr O Below.
destruct(normal_prefix_path _ _ _ _ auth_row_path _ _ _ _ (reached_root _ s) Run) as (k & last & Path & R & Slots & Body).
destruct(checked_protection _ _ _ _ _ _ Path auth_row_prefix M _ _ _ Ptr O Below) as (q & Q & Ok & Grow & Mem).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Pk:has_word k(strlit "recs")p) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact P).
assert(Ik:has_word k(strlit "i")i) by (unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact I).
pose proof(indexed_eval k _ _ p i 120 Pk Ik) as Value.
destruct(normal_decl _ _ _ _ _ _ Body) as (v & u & V & Fields & End);rewrite Value in V;injection V as <-.
set(base:=indexed_word p i 120).
assert(Addr:w2n base=w2n p+w2n i*120).
{ assert(Mul:w2n(i*n2w 120)%w=w2n i*120) by (unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n i*120<dimword 64);lia).
unfold base,indexed_word,word_add;rewrite w2n_n2w,Mul,N.mod_small by lia;reflexivity. }
assert(A:has_word(set_var auth_base_key(ValWord base)k)auth_base_key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_writes_record _ checked_auth_fields (set_var auth_base_key(ValWord base)k) u base Mk A ltac:(rewrite Addr;lia) Fields) as (G & Kept).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (z & E & Exit);rewrite Run in E;injection E as <-;subst last.
assert(Gt:globals t=globals u) by exact(f_equal snd Exit).
exists q;split;[unfold arena_pointers;rewrite Gt,G;exact Q|split;[exact Ok|split;[exact Grow|]]].
exact(eq_trans(f_equal(fun mg=>fst mg cell)Exit)(eq_trans(Kept cell ltac:(rewrite Addr;lia))Mem)).
Qed.

Lemma auth_loop_preserves {F} (s t:state 64 F) p i n cell:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
eval s list_count_expr=Some(ValWord n) ->w2n p+120*w2n n<=dimword 64 ->w2n cell+8<=w2n p ->
evaluate(While list_guard auth_row,s)=(None,t) ->protected_transition s t cell.
Proof.
remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> M P I Count Fit Low Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
assert(G:eval s list_guard=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by (unfold list_guard;cbn [eval];rewrite I;fold(eval s list_count_expr);rewrite Count;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in Run;destruct(N.ltb_spec(w2n i)(w2n n)) as [Lt|Ge].
2:{ injection Run as <-;intros hp fp sp Ptr O B;exists hp;split;[exact Ptr|split;[exact O|split;reflexivity]]. }
cbn [ValWord] in Run;destruct(clock s=?0) eqn:Zero;[discriminate Run|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in Run.
destruct(evaluate(auth_row,dec_clock s)) as [[res|] u] eqn:Row.
{ pose proof(ordinary_or_raise_sound auth_row eq_refl _ _ _ Row) as Flow;destruct res;contradiction || discriminate Run. }
pose proof(evaluate_clock _ _ _ _ Row) as Used;cbn [dec_clock set_clock clock] in Used.
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "recs") auth_row eq_refl _ _ _ Row Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") auth_row 1 eq_refl (dec_clock s) i I) as Inc;rewrite Row in Inc.
assert(Cu:eval u list_count_expr=Some(ValWord n)) by (unfold list_count_expr in *;cbn [eval] in Count |- *;rewrite(Qz3e.framed_sound(strlit "lst") auth_row eq_refl _ _ _ Row Logic.I);exact Count).
eapply(transitive_protection s u t);[exact(auth_row_preserves(dec_clock s) _ _ _ _ _ M P I Lt Fit Low Row)|].
exact(IH(clock u) ltac:(lia) u t _ eq_refl (mapped_preserved _ (dec_clock s) _ _ Row M) Pu Inc Cu Fit Low Run).
Qed.

Theorem decoded_authorizations_protect {F} (s t:state 64 F) ret cell:
mapped s ->evaluate(function_body guestFn_decode_authorizations,s)=(Some(panSem.Return ret),t) ->
protected_transition s t cell.
Proof.
intros M E hp fp sp P0 O0 Low;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(bounded_slices_frame (set_locals ls(dec_clock s)) mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & Prefix) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[list_count_expr;Const(n2w 120)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval bound list_count_expr) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound list_count_expr=Some(ValWord n)) by (unfold bound,list_count_expr;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq (While list_guard auth_row) decoder_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) (While list_guard auth_row)) by (intros st fin val Q;exact(ordinary_or_raise_sound (While list_guard auth_row) eq_refl _ _ _ Q)).
destruct(seq_return_after (While list_guard auth_row) decoder_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "recs")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapB:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry list_count_expr=Some(ValWord count)) by (unfold list_count_expr in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Size:w2n(count*n2w 120)%w=w2n count*120).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*120<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room;pose proof(w2n_lt(heap_next p(count*n2w 120)%w)) as Max.
destruct(auth_loop_preserves entry finish p (n2w 0) count cell Map P I Ne ltac:(lia) ltac:(lia) Loop _ _ _ Ptr Ok ltac:(lia)) as (next & Final & Ordered & Grow & Safe).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [decoder_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
exists next;split;[change(arena_pointers end_ next fp sp);unfold arena_pointers;rewrite(f_equal snd Mem : globals end_=globals finish);exact Final|split;[exact Ordered|split;[lia|]]].
change(memory end_ cell=memory s cell);rewrite(f_equal fst Mem : memory end_=memory finish),Safe;change(memory allocated cell=memory s cell).
rewrite AllocMem;apply Prefix;lia.
Qed.
End Qz3a0.

Module Qz3a1.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Lemma install_authorization_result {F} (s t:state 64 F) tx p count:
has_word s(strlit "tx")tx ->
FLOOKUP(locals s)(au_key)=Some(panSem.RStruct[ValWord p;ValWord count]) ->
evaluate(store_result,s)=(None,t) ->
gas_cell t tx 272=panSem.Word p /\gas_cell t tx 280=panSem.Word count /\
globals t=globals s /\forall a,a<>(tx+n2w 272)%w ->a<>(tx+n2w 280)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & End).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
destruct(store_keeps_bindings _ _ _ _ A) as (Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B) as (_ & Gv).
assert(V:eval s (RField 0(Var Local(au_key)))=Some(ValWord p)) by (cbn [eval];rewrite Pair;reflexivity).
assert(Tu:has_word u(strlit "tx")tx) by (unfold has_word;rewrite Lu;exact Tx).
assert(W:eval u (RField 1(Var Local(au_key)))=Some(ValWord count)) by (cbn [eval];rewrite Lu,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tx) V A) as (_ & Ap & Af).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tu) W B) as (_ & Bn & Bf).
assert(Ne:(tx+n2w 272)%w<>(tx+n2w 280)%w) by (intro Eq;apply(proj1(offset_equal tx 272 280 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.


Theorem authorizations_preserve_cell {F} (s t:state 64 F) cell tx:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 4) ->
cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->evaluate(tagged_arm,s)=(None,t) ->
protected_transition s t cell.
Proof.
intros M Tx Tag N1 N2 E;unfold tagged_arm in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(G:eval s tag_test=Some(ValWord(n2w 1))) by (unfold tag_test;cbn [eval];rewrite Tag;reflexivity).
rewrite G in E;change(evaluate(list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & last & _ & L & Call & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(au:=st) in * end.
assert(Ma:mapped au) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
rewrite(proj1 M) in L;pose proof(protected_callee (strlit "tx_list_item") _ _ _ _ (set_locals ls(dec_clock s)) mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto) L M Call) as Prefix.
destruct(normal_bind _ _ _ _ _ _ _ Body) as (args & b & ls' & rt & pair & z & u & Args & Look & Decode & Writes & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_authorizations")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_authorizations,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ma) Fn Look) as ->.
lazymatch type of Decode with evaluate(_,?child)=_=>pose proof(decoded_authorizations_protect child z pair cell Ma Decode) as Protect;
idtac end.
assert(Shape:shape_of pair=Comb[One;One]).
{ pose proof Body as Check;unfold read_au in Check;rewrite evaluate_eqn in Check;cbn [evaluate_body] in Check;rewrite Args,Look in Check;destruct(clock au=?0);[discriminate|];rewrite fix_clock_evaluate,Decode in Check.
destruct(_ && _)%bool eqn:Sh in Check;[|discriminate];apply Bool.andb_true_iff in Sh as (Sh & _);apply bool_decide_spec in Sh;exact Sh. }
destruct(shaped_pair _ Shape) as (p & n & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,au,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)au_key=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_authorization_result _ _ _ _ _ Tb Pair Writes) as (_ & _ & Gt & Keep).
intros hp fp sp Ptr O Low;destruct(Prefix _ _ _ Ptr O Low) as (q & Q & Ok & Grow & Clean).
destruct(Protect _ _ _ Q Ok ltac:(lia)) as (r & Rp & Ord & Grow' & Clean').
exists r;split;[change(arena_pointers u r fp sp);unfold arena_pointers;rewrite Gt;exact Rp|split;[exact Ord|split;[lia|]]].
exact(eq_trans(Keep _ N1 N2)(eq_trans Clean' Clean)).
Qed.

Theorem authorized_table {F} (s t:state 64 F) tx hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 4) ->
w2n tx+400<=w2n hp ->installed_table s tx hp fp sp ->evaluate(tagged_arm,s)=(None,t) ->
installed_table t tx hp fp sp.
Proof.
intros M Tx Tag Before (p & n & ws & B & Nn & Len & Size & Stored & next & Ptr & Ord & Start & Region) E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->
exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory t cell=memory s cell).
{ intros;apply(authorizations_preserve_cell s t cell tx M Tx Tag);assumption. }
assert(Field:forall k,k<272 ->exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\gas_cell t tx k=gas_cell s tx k).
{ intros k K;apply Preserve.
- rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia.
- intro Eq;apply(proj1(offset_equal tx k 272 ltac:(change(k<18446744073709551616);lia) ltac:(vm_compute;reflexivity))) in Eq;lia.
- intro Eq;apply(proj1(offset_equal tx k 280 ltac:(change(k<18446744073709551616);lia) ltac:(vm_compute;reflexivity))) in Eq;lia. }
destruct(Field 208 ltac:(lia)) as (q & Q & Ok & Grow & F1);destruct(Field 216 ltac:(lia)) as (_ & _ & _ & _ & F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(transport_widths(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;lia)) as (Lo & Hi).
assert(Ne:forall k,k<=280 ->row_field p(n2w j)<>(tx+n2w k)%w) by (intros k K Eq;rewrite Eq in Lo;rewrite frame_slot_offset in Lo by (pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi (Ne 272 ltac:(lia))(Ne 280 ltac:(lia))) as (_ & _ & _ & _ & Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.



Definition blob_arm:=match after_access with Seq a _=>a|_=>Skip end.
Example following_access:after_access=Seq blob_arm (Seq tagged_arm signature_fields).
Proof. reflexivity. Qed.




Lemma signature_globals {F} (s t:state 64 F) tx ret:
code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros C Tx E;change(evaluate(signature_entry 0 288(signature_entry 1 320(signature_entry 2 352
(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t)) in E.
unfold signature_entry in E.
repeat lazymatch type of E with evaluate(Seq(signature_call ?es)(Seq(signature_write ?off)?tail),?st)=_ =>
let a:=fresh in let b:=fresh in let A:=fresh in let B:=fresh in let K:=fresh in let X:=fresh in
let M:=fresh in let N:=fresh in let Tb:=fresh in let Cb:=fresh in
destruct(returning_sequence(signature_call es)_ _ _ _ eq_refl E) as (a & A & K);
clear E;destruct(returning_sequence(signature_write off)_ _ _ _ eq_refl K) as (b & B & E);
destruct(signature_value es st a tx ltac:(assumption) ltac:(assumption) A) as (X & M & _);
pose proof(eq_trans(proj2(store_keeps_bindings _ _ _ _ B))(f_equal snd M):globals b=globals st) as N;
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx")(signature_write off)eq_refl _ _ _ B Logic.I);exact X);
assert(Cb:code b=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);assumption)
end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval _ _) in E;[|discriminate E];destruct(_ <=? _) in E;[injection E as _ <-|discriminate E].
cbn [empty_locals set_locals globals];congruence.
Qed.
Definition table_heap_location {F} (s:state 64 F) (tx p n:word 64):=
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
forall j,w2n j<w2n n ->w2n(row_field p j)+8<=w2n hp.















Import Qz394.



Lemma table_field_read {F} (s:state 64 F) tx off w:
has_word s(strlit "tx")tx ->eval s(tx_field off)=Some(ValWord w) ->gas_cell s tx off=panSem.Word w.
Proof. intros Tx E;exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Tx) E). Qed.
End Qz3a1.

Module Qz3a2.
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
Import Qz191 Qz248 Qz7e.
Lemma caller_path_arenas {F} allow mark target (u:state 64 F) p s :
@arena_env F allow -> caller_path mark target u p s ->
arena_check allow (before_mark mark p)=true -> mapped s -> guest_arenas s -> guest_arenas u.
Proof.
intros Env Path;induction Path as [On|k sh e b s v Off V Sh P IH|a b s mid Off Run P IH|
k sh f args q s pc ls rt v mid Off Enter Run Sh Rt P IH];intros Check M A;[exact A| | |].
all:cbn [before_mark] in Check;rewrite Off in Check;cbn [arena_check] in Check.
- exact (IH Check M A).
- apply Bool.andb_true_iff in Check as [Left Right].
exact (IH Right (mapped_preserved _ _ _ _ Run M) (arena_check_sound _ Env _ Left s mid None M A Run I)).
- apply Bool.andb_true_iff in Check as [Call Tail];destruct Enter as (vs & Args & Lookup & Clock).
rewrite (proj1 M) in Lookup.
apply (IH Tail);[exact (mapped_preserved _ _ _ _ Run (M:mapped(set_locals ls (dec_clock s))))|].
exact (Env _ Call _ _ _ _ Lookup (dec_clock s) mid v M A Run).
Qed.
End Qz3a2.

Module Qz3a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz387 Qz19f.
Definition result_offset (key:mlstring) (e:exp 64):option(word 64):=match e with
|Op Add [Var Local name;Const w]=>if bool_decide(name=key) then Some w else None | _=>None end.
Definition single_word (e:exp 64):=match e with Const _|Op _ _|panLang.Shift _ _ _|panLang.Load One _=>true|_=>false end.
Definition typed_word (keys:list mlstring)(e:exp 64):=match e with Var Local k=>existsb(fun n=>bool_decide(n=k))keys|_=>single_word e end.
Definition word_locals {F} keys (s:state 64 F):=forall k,List.In k keys ->exists w,has_word s k w.
Fixpoint local_slot_check key offsets (keys:list mlstring) (p:prog 64):bool:=match p with
|panLang.Skip|panLang.Return _=>true
|Dec k _ e q=>bool_decide(k<>key)&&typed_word keys e&&local_slot_check key offsets (k::keys) q
|Assign Local k e=>bool_decide(k<>key)&&typed_word keys e
|Store a v=>match result_offset key a with Some w=>existsb(fun i=>bool_decide(w=n2w i))offsets && typed_word keys v |None=>false end
|While _ b=>ordinary_or_raise b && local_slot_check key offsets keys b
|If _ a b|Seq a b=>local_slot_check key offsets keys a && local_slot_check key offsets keys b
|_=>false end.
Definition writes_local_slots key offsets:=local_slot_check key offsets [].
Lemma single_word_value {F} (s:state 64 F) e v:single_word e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn [single_word];try discriminate.
- intros _ [= <-];eauto.
- destruct s0;try discriminate;intros _ V;exact(scalar_load_word s _ _ V).
- intros _ V;eapply op_returns_word;exact V.
- intros _ V;exact(scalar_rhs_value (panLang.Shift s0 e1 e2) s v eq_refl V).
Qed.
Lemma typed_word_value {F} keys (s:state 64 F) e v:word_locals keys s ->typed_word keys e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;destruct e;try (apply single_word_value);destruct v0;[|apply single_word_value].
cbn [typed_word];intros H V;apply existsb_exists in H as (k & I & Eq);apply bool_decide_spec in Eq;subst.
destruct(Env _ I) as (w & P);change(FLOOKUP(locals s)m=Some v) in V;unfold has_word in P;exists w;congruence.
Qed.
Lemma word_locals_bind {F} keys (s:state 64 F) k w:word_locals keys s ->word_locals(k::keys)(set_var k (ValWord w)s).
Proof.
intros Env x [<-|I];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;eauto.
Qed.
Lemma word_locals_leave {F} keys (s t:state 64 F) k:word_locals keys s ->word_locals(k::keys)t ->word_locals keys (leave_local s t k).
Proof.
intros Before After x I;destruct(decide(k=x)) as [->|D].
- destruct(Before x I) as (w & W);exists w;unfold has_word,leave_local;cbn [set_locals locals];unfold res_var;rewrite W,FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(After x (or_intror I)) as (w & W);exists w;eapply leave_word;eassumption.
Qed.
Lemma result_offset_value {F} (s:state 64 F) key ptr a w:
result_offset key a=Some w ->has_word s key ptr ->eval s a=Some(ValWord(ptr+w)%w).
Proof.
intros A P;unfold result_offset in A.
repeat first [discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>
destruct(bool_decide Q) eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A] end|
match type of A with context[match ?x with _=>_ end]=>destruct x end].
injection A as ->;exact(increment_eval s key ptr w P).
Qed.
Definition finishes {a} (r:option(result a)):=r=None \/exists v,r=Some(panSem.Return v).
Lemma local_slot_check_sound {F} key offsets p:forall keys,
local_slot_check key offsets keys p=true ->forall (s t:state 64 F) r ptr addr,
has_word s key ptr ->word_locals keys s ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->
finishes r ->evaluate(p,s)=(r,t) ->(r=None ->has_word t key ptr /\word_locals keys t) /\ memory t addr=memory s addr.
Proof.
induction p;cbn [local_slot_check];intros keys Check;try discriminate Check;intros s0 t r ptr addr P Env Sep OK Run.
- rewrite evaluate_eqn in Run;injection Run as <- <-;auto.
- apply Bool.andb_true_iff in Check as (Both & Q);apply Bool.andb_true_iff in Both as (Key & Sc);apply bool_decide_spec in Key.
destruct OK as [->|(value & ->)].
+ destruct(normal_decl _ _ _ _ _ _ Run) as (val & u & V & E & ->).
destruct(typed_word_value _ _ _ _ Env Sc V) as (w & ->).
assert(K:has_word(set_var m (ValWord w) s0)key ptr) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(IHp _ Q _ _ _ _ _ K (word_locals_bind _ _ _ _ Env) Sep (or_introl eq_refl) E) as (B & Mem);destruct(B eq_refl) as (Ptr & En).
split;[intro;split;[apply leave_word;assumption|apply word_locals_leave;assumption]|exact Mem].
+ destruct(returned_decl _ _ _ _ _ _ _ Run) as (val & u & V & E & ->).
destruct(typed_word_value _ _ _ _ Env Sc V) as (w & ->).
assert(K:has_word(set_var m (ValWord w) s0)key ptr) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(IHp _ Q _ _ _ _ _ K (word_locals_bind _ _ _ _ Env) Sep (or_intror(ex_intro _ _ eq_refl)) E) as (_ & Mem);split;[discriminate|exact Mem].
- destruct v;try discriminate Check;apply Bool.andb_true_iff in Check as (Key & Sc);apply bool_decide_spec in Key.
destruct OK as [->|(value & ->)];[|pose proof(ordinary_code_sound (Assign Local m e) eq_refl _ _ _ Run);contradiction].
destruct(assignment_state _ _ _ _ Run) as (val & V & ->);destruct(typed_word_value _ _ _ _ Env Sc V) as (w & ->).
split;[intro;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P|intros x I;apply(word_locals_bind _ _ m w Env x (or_intror I))]|reflexivity].
- destruct(result_offset key e) as [w|] eqn:D;try discriminate Check;apply Bool.andb_true_iff in Check as (I & Scalar).
apply existsb_exists in I as (i & In & Q);apply bool_decide_spec in Q;subst w.
destruct OK as [->|(value & ->)];[|pose proof(ordinary_code_sound (Store e e0) eq_refl _ _ _ Run);contradiction].
destruct(stored_value _ _ _ _ Run) as (val & V);destruct(typed_word_value _ _ _ _ Env Scalar V) as (value & ->).
destruct(stored_word _ _ _ _ _ _ (result_offset_value _ _ _ _ _ D P) V Run) as (_ & _ & Keep).
split;[intro;unfold word_locals,has_word in *;rewrite(proj1(store_keeps_bindings _ _ _ _ Run));auto|apply Keep,Sep,In].
- apply Bool.andb_true_iff in Check as (A & B);rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s0)) as [[value|] u] eqn:L.
+ injection Run as <- <-;exact(IHp1 _ A _ _ _ _ _ P Env Sep OK L).
+ destruct(IHp1 _ A _ _ _ _ _ P Env Sep (or_introl eq_refl) L) as (U & Mem);destruct(U eq_refl) as (Up & Ue).
destruct(IHp2 _ B _ _ _ _ _ Up Ue Sep OK Run) as (Ptr & Cell);split;[exact Ptr|congruence].
- apply Bool.andb_true_iff in Check as (A & B);rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s0 e) as [[[w]| |]|];try solve[injection Run as <- <-;auto].
destruct(negb _);[exact(IHp1 _ A _ _ _ _ _ P Env Sep OK Run)|exact(IHp2 _ B _ _ _ _ _ P Env Sep OK Run)].
- apply Bool.andb_true_iff in Check as (Flow & Ch).
remember(clock s0) as ticks eqn:Rank;revert s0 t P Env Run Rank.
induction ticks as [ticks IH] using (well_founded_induction N.lt_wf_0).
intros s0 t P Env Run ->;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s0 e) as [[[w]| |]|];try solve[injection Run as <- <-;split;[discriminate|reflexivity]].
destruct(negb _) in Run;[|injection Run as <- <-;auto].
destruct(clock s0=?0) eqn:Cl;[injection Run as <- <-;split;[discriminate|reflexivity]|apply N.eqb_neq in Cl].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s0)) as [[res|] u] eqn:Body.
+ pose proof(ordinary_or_raise_sound p Flow _ _ _ Body) as Exit.
destruct res;try contradiction;injection Run as <- <-;destruct OK as [Bad|[rv Bad]];discriminate Bad.
+ destruct(IHp keys Ch (dec_clock s0) u None ptr addr P Env Sep (or_introl eq_refl) Body) as (B & Mem).
destruct(B eq_refl) as (Pu & En);pose proof(evaluate_clock _ _ _ _ Body) as Used;cbn [clock set_clock dec_clock] in Used.
destruct(IH (clock u) ltac:(lia) u t Pu En Run eq_refl) as (K & M);split;[exact K|exact(eq_trans M Mem)].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s0 e);[destruct(_<=?_)|];injection Run as <- <-;split;auto;discriminate.
Qed.
Lemma local_slots_sound {F} key offsets p:
writes_local_slots key offsets p=true ->forall (s t:state 64 F) r ptr addr,
has_word s key ptr ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->
finishes r ->evaluate(p,s)=(r,t) ->(r=None ->has_word t key ptr) /\ memory t addr=memory s addr.
Proof.
intros Q s t r ptr addr P Sep OK Run.
destruct(local_slot_check_sound key offsets p [] Q s t r ptr addr P ltac:(intros x []) Sep OK Run) as (B & Mem).
split;[intro E;exact(proj1(B E))|exact Mem].
Qed.
End Qz3a3.

Module Qz3a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3a3 Qz51 Qz63 Qz8c Qz19b Qz195.
Definition frame_results:=match function_body guestFn_process_message_call with
|Seq _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Seq _ q))))=>q|_=>panLang.Skip end.
Definition result_copies:list(N*N):=[(0,64);(32,160);(40,120);(48,128);(56,72);(64,184)].
Fixpoint skip_copies n (p:prog 64):=match n,p with S k,Seq _ q=>skip_copies k q|_,_=>p end.
Definition after_copies:=skip_copies 6 frame_results.
Definition result_suffix:=match after_copies with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition result_load i:=panLang.Load One (increment(strlit "frame")(n2w i)).
Fixpoint copy_fields (rows:list(N*N))(q:prog 64):=match rows with
|[]=>q |(dst,src)::tl=>Seq(Store(increment(strlit "out")(n2w dst))(result_load src))(copy_fields tl q) end.
Example result_shape:frame_results=copy_fields result_copies after_copies /\
after_copies=DecCall(strlit "fsg") One (strlit "frame_state_gas_used")[Var Local(strlit "frame")] result_suffix /\
writes_local_slots(strlit "out")[72;16;24;8;80;88]result_suffix=true.
Proof. vm_compute;auto. Qed.

Lemma known_result_load {F} (s:state 64 F) frame i v w:
has_word s (strlit "frame") frame ->gas_cell s frame i=panSem.Word w ->
eval s (result_load i)=Some v ->v=ValWord w.
Proof.
intros P Cell;unfold result_load;cbn [eval];rewrite(increment_eval s _ _ _ P);
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold gas_cell in Cell;rewrite Cell;intros [= <-];reflexivity|discriminate].
Qed.




Import Qz1a2 Qz191 Qz7e Qz50.
End Qz3a4.

Module Qz3a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3a3 Qz51 Qz63 Qz8c Qz19b Qz195.
Import extra.
Import option.
Import Qz58 Qz3a4 Qz2a3 Qz191 Qz321 Qz19b Qz7e Qz1a2 Qzc Qz10 Qz11 Qz248 Qz8f Qzca Qz1a3 Qz17.
Definition message_wrapper:=function_body guestFn_process_message_call.
Definition route_mark (p:prog 64):=match p with Seq(If _ _ _) _=>true|_=>false end.
Definition route_site:=match prefix_target route_mark [] message_wrapper with Some q=>q|_=>panLang.Skip end.
Definition route_guard:=match route_site with Seq(If g _ _) _=>g|_=>Const(n2w 0) end.
Definition create_branch:=match route_site with Seq(If _ p _) _=>p|_=>panLang.Skip end.
Definition process_call:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_message")[Var Local(strlit "msg")].
Example wrapper_route:prefix_target route_mark [] message_wrapper=Some route_site /\
route_site=Seq(If route_guard create_branch process_call)frame_results.
Proof. split;reflexivity. Qed.

Lemma result_pointers {F} (s t:state 64 F) rv:evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
exists out frame,has_word s (strlit "out")out /\has_word s (strlit "frame")frame.
Proof.
intros Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & W & _).
rewrite evaluate_eqn in W;cbn [evaluate_body] in W.
lazymatch type of W with context[eval s ?a]=>change a with (increment(strlit "out")(n2w 0)) in W end.
destruct(eval s (increment(strlit "out")(n2w 0))) as [[[a]| |]|] eqn:A;try discriminate W.
change(eval s (Op Add [Var Local(strlit "out");Const(n2w 0)])=Some(ValWord a)) in A.
destruct(Qz58.addition_inputs _ _ _ _ A) as (out & _ & O & _).
lazymatch type of W with context[eval s ?e]=>change e with (result_load 64) in W end.
destruct(eval s (result_load 64)) eqn:V;[|discriminate W].
unfold result_load in V;cbn [eval] in V;destruct(eval s (increment(strlit "frame")(n2w 64))) as [[[f]| |]|] eqn:Fr;try discriminate V.
destruct(Qz58.addition_inputs _ _ _ _ Fr) as (frame & _ & Fm & _).
exists out,frame;auto.
Qed.






Import ProtectedGlobal Qz2a5.
Lemma prefix_global_binding {F} key allow (Env:@global_env key F allow) mark target (u:state 64 F) p s:
caller_path mark target u p s ->code s=guest_table ->globals_check key allow (before_mark mark p)=true ->
FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intro Path;induction Path as [Hit|k sh e q s v Off V Shape Path IH|a b s mid Off Run Path IH|k sh f args q s pc ls rt v mid Off Call Run Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn [before_mark] in Check;rewrite Off in Check;exact(IH C Check).
- cbn [before_mark] in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as (A & B).
rewrite(IH (eq_trans(evaluate_code_invariant _ _ _ _ Run) C) B);exact(globals_check_sound key _ Env _ A s mid None C Run).
- cbn [before_mark] in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as (A & B).
destruct Call as (vs & _ & Look & _);rewrite C in Look.
assert(Cm:code mid=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
rewrite(IH Cm B);exact(Env f A vs pc ls rt Look (set_locals ls(dec_clock s)) mid _ C Run).
Qed.


Local Opaque frame_results.



Import Qz1c8 Qz14d Qz7d Qzce.
Definition wrapper_prefix:=before_mark route_mark message_wrapper.
Definition alloc_quote:=guest_quote statement_steps 3 (function_body guestFn_alloc).
Definition wrapper_callees name:=if bool_decide(name=strlit "alloc") then alloc_quote else None.
Definition prefix_cap:=match scan_site_quote wrapper_callees wrapper_prefix with Some k=>k|None=>0 end.
Example prefix_price:scan_site_quote wrapper_callees wrapper_prefix=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
End Qz3a5.

Module Qz3a6.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Definition decoder_arenas:=fold_left add_arena_routine (map strlit
["tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item"]) setup_arena_env.
Lemma decoder_arenas_sound {F}:@arena_env F decoder_arenas.
Proof. exact(@fold_arena_env F _ _ (@setup_arena_checked F)). Qed.
Definition decoder_heap_readers:=fold_left(check_name heap_key)(map strlit
["rlp_decode_fully";"memzero";"bswap64";"u256_from_be";"tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_to_item";"tx_bytes_item"]) heap_readers.
Lemma decoder_heap_sound {F}:@global_env heap_key F(enabled decoder_heap_readers).
Proof. apply(fold_property(check_name heap_key)(fun tab=>@global_env heap_key F(enabled tab)));[apply check_name_sound|apply heap_readers_sound]. Qed.

Definition binding_continuation (pr:prog 64):=match pr with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition transaction_alloc:=match prefix_target(binding_name "tx")[] rlp_decoder with Some q=>q|_=>Skip end.
Definition after_tx_alloc:=binding_continuation transaction_alloc.
Definition slices_binding:=match prefix_target(binding_name "lst")[strlit "tx"]after_tx_alloc with Some q=>q|_=>Skip end.
Definition after_slices:=binding_continuation slices_binding.
Example tx_alloc_path:prefix_target(binding_name "tx")[]rlp_decoder=Some(DecCall(strlit "tx")One(strlit "alloc")[Const(n2w 400)]after_tx_alloc).
Proof. reflexivity. Qed.
Example slices_decoder_path:prefix_target(binding_name "lst")[strlit "tx"]after_tx_alloc=
Some(DecCall(strlit "lst")(Comb[One;One])slices_name[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]after_slices).
Proof. reflexivity. Qed.
Example after_slices_path:prefix_target mark_access [strlit "tx"] after_slices=Some(Seq optional_access after_access).
Proof. reflexivity. Qed.
Example decoder_prefix_checks:
arena_check decoder_arenas (before_mark(binding_name "tx")rlp_decoder)=true /\
arena_check decoder_arenas (before_mark(binding_name "lst")after_tx_alloc)=true /\
arena_check decoder_arenas (before_mark mark_access after_slices)=true /\
call_global_check heap_key(enabled decoder_heap_readers)(before_mark(binding_name "lst")after_tx_alloc)=true /\
call_global_check heap_key(enabled decoder_heap_readers)(before_mark mark_access after_slices)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_heap_slot {F} mark q (u:state 64 F) p s:
caller_path mark q u p s ->code s=guest_table ->
call_global_check heap_key(enabled decoder_heap_readers)(before_mark mark p)=true ->
FLOOKUP(globals u)heap_key=FLOOKUP(globals s)heap_key.
Proof.
intro Path;induction Path as [Hit|k sh e b s v Off V Sh Path IH|a b s mid Off Step Path IH|k sh f args b s pc ls rt v mid Off Enter Call Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn [before_mark] in Check;rewrite Off in Check;exact(IH C Check).
- cbn [before_mark] in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as (L & R).
rewrite(IH (eq_trans(evaluate_code_invariant _ _ _ _ Step)C) R);exact(full_globals_sound heap_key _ (@decoder_heap_sound F) _ L _ _ _ C Step).
- cbn [before_mark] in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as (L & R).
destruct Enter as (vs & _ & Look & _);rewrite C in Look;rewrite(IH (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) R).
exact(decoder_heap_sound f L _ _ _ _ Look (set_locals ls(dec_clock s)) _ _ C Call).
Qed.











Definition tx_decoder_body:=function_body guestFn_decode_transaction.
Theorem transaction_decoder_call_frame {F} (s t:state 64 F) rv:
mapped s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists (entry finish:state 64 F),evaluate(rlp_decoder,entry)=(Some(panSem.Return rv),finish) /\
mapped entry /\memory_globals entry=memory_globals s /\memory_globals t=memory_globals finish.
Proof.
intros M Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st) in * end.
rewrite evaluate_eqn in T;cbn [evaluate_body] in T;rewrite fix_clock_evaluate in T.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in T;cbn [evaluate_body] in T.
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate T].
assert(C:code caller=guest_table) by apply M.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(evaluate(rlp_decoder,set_locals ls(dec_clock caller))) as [[res|] child] eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _) in T;[discriminate T|];destruct(is_valid_value _ _ _ _) in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn [evaluate_body eval set_kvar set_var set_locals locals] in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _) in T;[injection T as <- <-|discriminate T].
exists(set_locals ls(dec_clock caller)),child;split;[exact Call|split;[exact M|split;reflexivity]].
- destruct(bool_decide _) in T;[destruct(FLOOKUP _ _) in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn (Raise _ _)) in T;cbn [evaluate_body] in T;destruct(FLOOKUP _ _) in T;[|discriminate T];destruct(eval _ _) in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.
End Qz3a6.

Module Qz3a7.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39d Qz70 Qz18f Qzca.

(** A successful allocation protects every complete word below its entry cursor,
    even when the allocation size is computed by the guest. *)
Lemma allocation_protects_cell {F} vs pc ls sh (s t:state 64 F) ret cell:
lookup_code guest_table(strlit "alloc")vs=Some(pc,(ls,sh)) ->mapped s ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.
Proof.
intros L M E hp fp sp P O Low;pose proof L as K;unfold lookup_code in K;rewrite alloc_lookup_fields in K.
destruct(_ && _)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as [[size]| |];try discriminate A.
destruct(alloc_array_call _ _ _ _ s t hp fp sp ret (proj1 M) P O L E) as (_ & Fit & Ptr & Ord & Mem).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|rewrite Mem;reflexivity]]].
Qed.

Definition header_frame {F} (p:prog 64):=forall (s t:state 64 F) tab cell ret,
mapped s ->has_word s(strlit "t")tab ->w2n cell+8<=w2n tab ->w2n tab+88<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.

Lemma header_return {F} e:@header_frame F (panLang.Return e).
Proof.
intros s t tab cell ret M T Low Fit E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[|discriminate E];destruct(_ <=? _) in E;[injection E as _ <-|discriminate E].
intros hp fp sp P O L;exists hp;split;[exact P|split;[exact O|split;reflexivity]].
Qed.
Lemma header_local {F} k sh e q:k<>strlit "t" ->@header_frame F q ->@header_frame F (Dec k sh e q).
Proof.
intros Ne IH s t tab cell ret M T Low Fit E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & z & _ & Body & ->).
assert(Tb:has_word(set_var k v s)(strlit "t")tab) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact T).
exact(IH (set_var k v s) z tab cell ret M Tb Low Fit Body).
Qed.
Lemma header_allocate {F} k sh f args q:f=strlit "alloc" ->k<>strlit "t" ->
@header_frame F q ->@header_frame F (DecCall k sh f args q).
Proof.
intros -> Ne IH s t tab cell ret M T Low Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L;lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "t")tab) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact T).
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
exact(transitive_protection s bound last cell (allocation_protects_cell _ _ _ _ (dec_clock s) _ _ _ L M Call)(IH bound last tab cell ret Mb Tb Low Fit Body)).
Qed.
Import Qz15d.
Lemma header_store {F} e off q:off<88 ->@header_frame F q ->
@header_frame F (Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab cell ret M T Low Fit E;destruct(return_after_store _ _ _ _ _ _ E) as (u & Write & End).
destruct(store_keeps_bindings _ _ _ _ Write) as (Lu & Gu).
assert(Tu:has_word u(strlit "t")tab) by (unfold has_word;rewrite Lu;exact T).
assert(Clean:memory u cell=memory s cell) by (eapply(store_above s u (increment(strlit "t")(n2w off)) e (tab+n2w off)%w (w2n tab));[exact M|apply increment_eval;exact T|rewrite frame_slot_offset by lia;lia|exact Write|lia]).
intros hp fp sp P O B;assert(Pu:arena_pointers u hp fp sp) by (unfold arena_pointers;rewrite Gu;exact P).
destruct(IH _ _ _ _ _ (mapped_preserved _ _ _ _ Write M) Tu Low Fit End _ _ _ Pu O B) as (q' & Q & Ord & Grow & Mem).
exists q';split;[exact Q|split;[exact Ord|split;[exact Grow|congruence]]].
Qed.
Lemma header_read {F} a q:falls_through a=true ->read_only no_reads a=true ->Qz3e.framed(strlit "t")a=true ->
@header_frame F q ->@header_frame F (Seq a q).
Proof.
intros Flow Read Frame IH s t tab cell ret M T Low Fit E;destruct(returning_sequence _ _ _ _ _ Flow E) as (u & A & B).
pose proof(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ (proj1 M) A) as MG.
assert(Tu:has_word u(strlit "t")tab) by (unfold has_word;rewrite(Qz3e.framed_sound _ _ Frame _ _ _ A Logic.I);exact T).
intros hp fp sp P O H;assert(Pu:arena_pointers u hp fp sp) by (unfold arena_pointers;rewrite(f_equal snd MG:globals u=globals s);exact P).
destruct(IH _ _ _ _ _ (mapped_preserved _ _ _ _ A M) Tu Low Fit B _ _ _ Pu O H) as (r & Q & Ord & Grow & Mem).
exists r;split;[exact Q|split;[exact Ord|split;[exact Grow|rewrite Mem,(f_equal fst MG:memory u=memory s);reflexivity]]].
Qed.
Definition constructor_tail:=match function_body guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma checked_header_frame {F}:@header_frame F constructor_tail.
Proof.
unfold constructor_tail,function_body;cbn [guestFn_htab_new body].
repeat first [apply header_return|apply header_local;[discriminate|]|eapply header_allocate;[reflexivity|discriminate|]|
lazymatch goal with |- header_frame (Seq(Store(Op asm.Add [_;Const(n2w ?off)])?e)?q)=>
apply(header_store e off q);[vm_compute;reflexivity|] end|apply header_read;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem htab_new_preserves {F} (s t:state 64 F) ret cell:mapped s ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.
Proof.
intros M E hp fp sp P O Low;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & mid & last & Args & L & Call & Body & ->).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 M) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp v (proj1 M) P O L Call) as (-> & Room & Ptr & Ord & Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(T:has_word bound(strlit "t")hp) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(w2n(n2w 88:word 64)) with 88 in Room.
destruct(checked_header_frame bound last hp cell ret (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) T Low ltac:(pose proof(w2n_lt(heap_next hp(n2w 88)));lia) Body _ _ _ Ptr Ord ltac:(lia)) as (r & Q & Ok & Grow & Kept).
exists r;split;[exact Q|split;[exact Ok|split;[lia|exact(eq_trans Kept (f_equal(fun m=>m cell)Mem))]]].
Qed.
End Qz3a7.

Module Qz3a8.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39d Qz70 Qz18f.

Import Qz3a7 Qz15d Qzca.
Definition ts_key:=strlit "ts".
Definition fresh_tail_frame {F} (p:prog 64):=forall (s t:state 64 F) base cell ret,
mapped s ->FLOOKUP(globals s)ts_key=Some(ValWord base) ->w2n cell+8<=w2n base ->w2n base+72<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.
Definition ts_address off:exp 64:=Op asm.Add [Var Global ts_key;Const(n2w off)].
Lemma ts_eval {F} (s:state 64 F) base off:FLOOKUP(globals s)ts_key=Some(ValWord base) ->
eval s(ts_address off)=Some(ValWord(base+n2w off)%w).
Proof.
intro V;cbn [ts_address eval OPT_MMAP];rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma fresh_store {F} off e q:off<72 ->@fresh_tail_frame F q ->
@fresh_tail_frame F (Seq(Store(ts_address off)e)q).
Proof.
intros Off IH s t base cell ret M T Low Fit E;destruct(return_after_store _ _ _ _ _ _ E) as (u & Write & End).
pose proof(proj2(store_keeps_bindings _ _ _ _ Write)) as G.
assert(Clean:memory u cell=memory s cell) by (eapply(store_above s u (ts_address off) e (base+n2w off)%w (w2n base));[exact M|apply ts_eval;exact T|rewrite frame_slot_offset by lia;lia|exact Write|lia]).
intros hp fp sp P O L;assert(Pu:arena_pointers u hp fp sp) by (unfold arena_pointers;rewrite G;exact P).
destruct(IH u t base cell ret (mapped_preserved _ _ _ _ Write M) ltac:(rewrite G;exact T) Low Fit End _ _ _ Pu O L) as (q' & Q & Ok & Grow & Kept).
exists q';split;[exact Q|split;[exact Ok|split;[exact Grow|congruence]]].
Qed.
Definition new_table_name:=strlit "htab_new".
Lemma new_table_effect {F} (s z:state 64 F) vs pc ls rt v cell:
lookup_code(code s)new_table_name vs=Some(pc,(ls,rt)) ->mapped s ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
protected_transition s z cell /\ FLOOKUP(globals z)ts_key=FLOOKUP(globals s)ts_key.
Proof.
intros L M E;assert(Fn:FLOOKUP guest_table new_table_name=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
split;[exact(htab_new_preserves (set_locals ls(dec_clock s)) z v cell M E)|].
rewrite(proj1 M) in L;apply(checked_keys_sound ts_key new_table_name ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) E).
Qed.
Lemma fresh_bind {F} key es q:@fresh_tail_frame F q ->@fresh_tail_frame F(DecCall key One new_table_name es q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & last & _ & L & Call & Body & ->).
destruct(new_table_effect _ _ _ _ _ _ _ cell L M Call) as (Pre & G).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base)) by exact(eq_trans G Ts).
exact(transitive_protection s bound last cell Pre (IH bound last base cell ret (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Tb Low Fit Body)).
Qed.
Lemma fresh_call {F} key es q:@fresh_tail_frame F q ->
@fresh_tail_frame F(Seq(Call(Some(Some(Local,key),None))new_table_name es)q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(returning_sequence (Call(Some(Some(Local,key),None))new_table_name es) q s t ret eq_refl E) as (u & Done & Tail).
destruct(assignment_call _ _ _ _ _ Done) as (vs & pc & ls & rt & v & z & _ & L & Call & ->).
destruct(new_table_effect _ _ _ _ _ _ _ cell L M Call) as (Pre & G).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base)) by exact(eq_trans G Ts).
exact(transitive_protection s bound t cell Pre (IH bound t base cell ret (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Tb Low Fit Tail)).
Qed.
Lemma independent_global_arenas {F} (s:state 64 F) key v hp fp sp:
key<>strlit "heap_ptr" ->key<>strlit "frame_mem_ptr" ->key<>strlit "scratch_ptr" ->
arena_pointers s hp fp sp ->arena_pointers(set_global key v s)hp fp sp.
Proof.
intros H1 H2 H3 (P & Fp & S);unfold arena_pointers;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat split;repeat destruct(decide _);congruence.
Qed.
Lemma fresh_return {F}:@fresh_tail_frame F (Seq(Assign Global(strlit "journal_n")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros s t base cell ret M Ts Low Fit E;destruct(returning_sequence (Assign Global(strlit "journal_n")(Const(n2w 0))) _ s t ret eq_refl E) as (u & A & B).
rewrite evaluate_eqn in A;cbn [evaluate_body eval] in A;destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
rewrite evaluate_eqn in B;cbn [evaluate_body eval] in B;injection B as _ <-.
intros hp fp sp P O L;exists hp;split;[apply independent_global_arenas;discriminate || exact P|split;[exact O|split;reflexivity]].
Qed.
Definition fresh_tail:=match function_body guestFn_state_fresh_tx with Seq _ q=>q|_=>Skip end.
Lemma checked_fresh_tail {F}:@fresh_tail_frame F fresh_tail.
Proof.
unfold fresh_tail,function_body;cbn [guestFn_state_fresh_tx body].
repeat first [apply fresh_return|apply fresh_bind|apply fresh_call|
lazymatch goal with |- fresh_tail_frame (Seq(Store(Op asm.Add [_;Const(n2w ?off)])?e)?q)=>
apply(fresh_store off e q);[vm_compute;reflexivity|] end].
Qed.

Theorem fresh_transaction_preserves {F} (s t:state 64 F) ret cell:
mapped s ->evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.
Proof.
intros M E hp fp sp Ptr O Below;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first fresh_tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence first fresh_tail s t ret eq_refl E) as (u & Allocate & Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)]) as [[pc [ls sh]]|] eqn:L;[|discriminate Allocate];destruct(clock s=?0) in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _) in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _) in Allocate;[injection Allocate as <-|discriminate Allocate].
rewrite(proj1 M) in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp v (proj1 M) Ptr O L Call) as (-> & Room & Q & Ok & Mem).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp)) by (unfold bound;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pb:arena_pointers bound (heap_next hp(n2w 72)) fp sp) by (apply (independent_global_arenas (set_locals(locals s)z) ts_key (ValWord hp));[discriminate|discriminate|discriminate|exact Q]).
change(w2n(n2w 72:word 64)) with 72 in Room.
destruct(checked_fresh_tail bound t hp cell ret Mb Ts Below ltac:(pose proof(w2n_lt(heap_next hp(n2w 72)));lia) Finish _ _ _ Pb Ok ltac:(lia)) as (next & Pt & Ot & Grow & Clean).
exists next;split;[exact Pt|split;[exact Ot|split;[lia|exact(eq_trans Clean(f_equal(fun m=>m cell)Mem))]]].
Qed.
End Qz3a8.

Module Qz3a9.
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
Import Qz5 Qz3 Qz1 Qz13 Qz3f Qz60 Qz58 Qz1b Qz4c Qza4 Qza3 Qz131 Qzd7 Qz46 Qz49 Qz8c Qz5b Qz4b.
Open Scope N_scope.
Local Opaque evaluate.
Definition be_cursor:=strlit "i".
Definition be_address:exp 64:=Op asm.Add [Var Local(strlit "dst");Var Local be_cursor].
Definition be_iteration:=match function_body guestFn_rlp_put_be with Dec _ _ _ (Seq (While _ b) _)=>b|_=>Skip end.

Lemma be_iteration_range {F} (s t:state 64 F) dst i size:
has_word s(strlit "dst")dst ->has_word s be_cursor i ->0<w2n i<=size ->
w2n dst+size<=dimword 64 ->evaluate(be_iteration,s)=(None,t) ->
has_word t(strlit "dst")dst /\has_word t be_cursor (i-n2w 1)%w /\
globals t=globals s /\unchanged_around_bytes s t (w2n dst) size.
Proof.
intros D I Range Fit E.
destruct(seq_done _ _ _ _ E) as (u & Down & Rest).
destruct(assignment_state _ _ _ _ Down) as (v & V & ->).
cbn [eval OPT_MMAP] in V;rewrite I in V;injection V as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(u:=st) in * end.
assert(Du:has_word u(strlit "dst")dst) by (unfold has_word,u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Iu:has_word u be_cursor(i-n2w 1)%w) by (unfold has_word,u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(seq_done _ _ _ _ Rest) as (z & Store & SetV).
assert(A:eval u be_address=Some(ValWord(dst+(i-n2w 1))%w)) by (cbn [be_address eval OPT_MMAP];rewrite Du,Iu;change (Some(ValWord(dst+((i-n2w 1)+n2w 0))%w)=Some(ValWord(dst+(i-n2w 1))%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1) by (rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
assert(Bound:w2n dst<=w2n(dst+(i-n2w 1))%w<w2n dst+size).
{ replace (i-n2w 1)%w with (n2w(w2n(i-n2w 1)%w):word 64) by apply n2w_w2n.
rewrite frame_slot_offset by lia;lia. }
destruct(byte_write_range _ _ u z _ _ _ A Bound Store) as (L & G & Mem).
destruct(assignment_state _ _ _ _ SetV) as (w & W & ->).
split;[|split;[|split;[exact G|exact Mem]]];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;assumption.
Qed.

Lemma be_loop_range {F} size dst:
w2n dst+size<=dimword 64 ->forall i (s t:state 64 F),
has_word s(strlit "dst")dst ->has_word s be_cursor i ->w2n i<=size ->
evaluate(While(positive_guard be_cursor)be_iteration,s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n dst) size.
Proof.
intros Fit i;remember(w2n i) as k eqn:Rank;revert i Rank.
induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros i -> s t D I Range E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s (positive_guard be_cursor)) as [[[w]| |]|] eqn:Test;try discriminate E.
destruct(negb _) eqn:Taken;[|injection E as <-;split;[reflexivity|intros a _;reflexivity]].
apply Bool.negb_true_iff in Taken.
assert(Nonzero:w<>n2w 0) by (intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(positive_guard_word _ _ _ Test Nonzero) as (j & J & Pos).
unfold has_word in J;rewrite I in J;injection J as <-.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(be_iteration,dec_clock s)) as [[r|] u] eqn:Run.
{ pose proof(byte_assign_exit be_iteration eq_refl _ _ _ Run);destruct r;contradiction || discriminate E. }
destruct(be_iteration_range (dec_clock s) u dst i size D I (conj Pos Range) Fit Run) as (Du & Iu & Gu & Mu).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1) by (rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
destruct(IH (w2n(i-n2w 1)%w) ltac:(rewrite Pred;lia) _ eq_refl u t Du Iu ltac:(lia) E) as (Gt & Mt).
split;[exact(eq_trans Gt Gu)|intros a A;exact(eq_trans(Mt a A)(Mu a A))].
Qed.

Theorem rlp_put_be_output {F} (s t:state 64 F) dst len ret:
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n dst+w2n len<=dimword 64 ->
evaluate(function_body guestFn_rlp_put_be,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n dst) (w2n len).
Proof.
intros D Narg Fit E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & last & Value & Run & ->).
change(FLOOKUP(locals s)(strlit "n")=Some v) in Value;rewrite Narg in Value;injection Value as <-.
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ be_iteration a b w eq_refl) Run) as (u & Loop & Ret).
pose proof(return_zero_state _ _ _ Ret) as ->.
eapply(be_loop_range (w2n len) dst Fit len (set_var be_cursor (ValWord len) s) u);[| |lia|exact Loop];
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D || reflexivity.
Qed.

Import Qz2e Qz2f.
Lemma be_length_count {F} fuel:forall (s t:state 64 F) w n,
has_word s(strlit "v")w ->has_word s(strlit "n")(n2w n) ->w2n w<256^fuel ->
evaluate(be_len_loop,s)=(None,t) ->exists len,has_word t(strlit "n")(n2w len) /\len<=n+fuel.
Proof.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s t w n W Count Bound E;unfold be_len_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body nonzero_guard eval] in E;rewrite W in E;cbn [ValWord asm.word_cmp] in E.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;injection E as <-;exists n;split;[exact Count|lia].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
assert(Nz:0<w2n w) by (destruct(N.eq_dec(w2n w)0) as [Q|];[assert(w=n2w 0) as Eq by (apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _)) in Eq;congruence|lia]).
assert(Pos:fuel<>0) by (intros ->;cbn in Bound;lia).
assert(Small:w2n(word_lsr w 8)<256^(fuel-1)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;change(w2n w<256*256^(fuel-1)).
rewrite <-N.pow_succ_r';replace(N.succ(fuel-1)) with fuel by lia;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) in *.
destruct(evaluate(b,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(byte_assign_exit b eq_refl _ _ _ Body);destruct r;contradiction || discriminate E. }
pose proof(shift_byte_step (strlit "v") (be_tail guestFn_rlp_be_len) (dec_clock s) w W eq_refl) as V;fold b in V;rewrite Body in V.
pose proof(counter_effect_sound (strlit "n") b 1 eq_refl (dec_clock s) (n2w n) Count) as Inc;rewrite Body in Inc;cbn [effect_post] in Inc;rewrite word_add_n2w in Inc.
destruct(IH (fuel-1) ltac:(lia) u t _ (n+1) V Inc Small E) as (len & L & B).
exists len;split;[exact L|lia].
Qed.

Theorem rlp_be_length_result {F} (s t:state 64 F) w ret:
has_word s(strlit "v")w ->evaluate(function_body guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->
exists len,ret=ValWord(n2w len) /\len<=8.
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & last & [= <-] & Run & ->).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ (Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) a b w eq_refl) Run) as (u & Loop & Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s) in *.
assert(V:has_word start(strlit "v")w) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:has_word start(strlit "n")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(be_length_count 8 start u w 0 V Nn (w2n_lt w) Loop) as (len & L & Bound).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;rewrite L in Ret;destruct(_ <=? _) in Ret;[injection Ret as <- _|discriminate Ret];exists len;auto.
Qed.
End Qz3a9.

Module Qz3aa.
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
Import Qz5 Qz3 Qz1 Qz13 Qz3f Qz60 Qz58 Qz1b Qz4c Qza4 Qza3 Qz131 Qzd7 Qz46 Qz49 Qz8c Qz5b Qz4b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz3a9 Qz2e Qz2f Qz7b Qzc Qz10 Qz7d Qzce Qzd5 Qzbc Qzd2 Qz7c Qzd0 Qzd4 Qz2 Qz31 Qz6 Qz8e Qz17 Qzcf Qz107.
Definition be_return:prog 64:=panLang.Return(Const(n2w 0)).
Lemma effect_countdown_work {F} key rest b:counter_effect key rest=Some 0 ->
let body:=Seq(subtract_one key)rest in @fine_budget F statement_steps body b ->
let loop:=While(Qzd0.positive_guard key)body in forall (s:state 64 F) r t k,mapped s ->
evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps loop s=Some k ->
k<=statement_steps loop+(statement_steps loop+b)*ordered_index w2n s key.
Proof.
intros Keep body Paid loop s r t k M E Ok W.
eapply(ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st key) b);
[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st j v res u [Map ->] G Nz _ Run Good;split;[intros h H;exact(Paid (dec_clock st) _ _ _ Map Run Good H)|].
destruct(positive_guard_taken _ _ _ G Nz) as (w & Local & Pos);rewrite(ordered_index_word _ _ _ _ Local).
pose proof(countdown_step key rest (dec_clock st) w Local Keep) as Step;fold body in Step;rewrite Run in Step.
assert(Pred:w2n(w-n2w 1)%w=w2n w-1) by (rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n w);lia]).
destruct res as [[]|];try exact Pos;try contradiction.
exists(w2n w-1);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|rewrite(ordered_index_word _ _ _ _ Step);lia]].
Qed.

Definition be_writer_price n:=2+(1+((4+(4+15)*n)+2)).
Lemma rlp_put_be_work {F} (s:state 64 F) len:
mapped s ->has_word s(strlit "n")len ->
work_at s (function_body guestFn_rlp_put_be) (be_writer_price(w2n len)).
Proof.
intros M Len r t k E ok W;unfold be_writer_price.
change(function_body guestFn_rlp_put_be) with (Dec be_cursor One (Var Local(strlit "n")) (Seq be_put_loop be_return)) in E,W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change(FLOOKUP(locals s)(strlit "n")=Some v) in Init;rewrite Len in Init;injection Init as <-.
set(entry:=set_var be_cursor(ValWord len)s).
apply(sequence_work_at be_put_loop be_return _ 2 entry M).
- intros res last j Run nt J.
pose proof(effect_countdown_work be_cursor (be_tail guestFn_rlp_put_be) 15 eq_refl
(@normal_quote_sound F no_prices empty_prices_sound be_iteration 15 eq_refl) entry res last j M Run nt J) as Cost.
assert(I:has_word entry be_cursor len) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(ordered_index_word _ _ _ _ I) in Cost;exact Cost.
- exact(@normal_quote_sound F no_prices empty_prices_sound be_return 2 eq_refl).
Qed.
End Qz3aa.

Module Qz3ab.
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
Import Qz5 Qz3 Qz1 Qz13 Qz3f Qz60 Qz58 Qz1b Qz4c Qza4 Qza3 Qz131 Qzd7 Qz46 Qz49 Qz8c Qz5b Qz4b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz3a9 Qz2e Qz2f Qz7b Qzc Qz10 Qz7d Qzce Qzd5 Qzbc Qzd2 Qz7c Qzd0 Qzd4 Qz2 Qz31 Qz6 Qz8e Qz17 Qzcf Qz107.
Import Qz3aa Qzfe Qz106 Qz11.
Definition word_encoder:=function_body guestFn_rlp_encode_word.
Definition word_guards:=match word_encoder with Seq a (Seq b _)=>(a,b)|_=>(Skip,Skip) end.
Definition word_long:=match word_encoder with Seq _ (Seq _ b)=>b|_=>Skip end.
Definition word_payload:=match word_long with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition word_prefix:=match word_payload with Seq a _=>a|_=>Skip end.
Definition word_write:=match word_payload with Seq _ (Seq a _)=>a|_=>Skip end.
Definition word_result:=match word_payload with Seq _ (Seq _ b)=>b|_=>Skip end.
Local Opaque guest_table affine_prices.
Lemma plain_call_price {F} (s:state 64 F) f es price:
(forall vs p ls sh, OPT_MMAP(eval s) es=Some vs ->lookup_code(code s) f vs=Some(p,(ls,sh)) ->
work_at(set_locals ls(dec_clock s)) p price) ->
work_at s (Call(Some(None,None)) f es) (statement_steps(Call(Some(None,None)) f es)+price).
Proof.
intros Paid r t k E Ok W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection W as <-;lia].
destruct(lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|injection W as <-;lia].
destruct(clock s=?0);[injection W as <-;lia|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s)) in *.
destruct(evaluate(p,entry)) as [res u] eqn:R.
assert(Good:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps p entry) as (j & J);rewrite J in W.
pose proof(Paid _ _ _ _ eq_refl L res u j R Good J);destruct res as [[]|];injection W as <-;lia.
Qed.

Lemma length_price {F}:@fine_budget F statement_steps (function_body guestFn_rlp_be_len) 113.
Proof.
eapply (@add_with_ticks_sound F (affine_prices 1) (strlit "rlp_be_len") (@affine_prices_sound F 1) (strlit "rlp_be_len") [(strlit "v",One)] _ One);
vm_compute;reflexivity.
Qed.

Lemma word_writer_site {F} (s:state 64 F) n:mapped s ->has_word s(strlit "ll")(n2w n) ->n<=8 ->
work_at s word_write (6+161).
Proof.
intros M Len Bound;unfold word_write,word_payload,word_long,word_encoder;cbn [function_body guestFn_rlp_encode_word body].
apply plain_call_price;intros vs pc ls sh Args Look.
cbn [OPT_MMAP] in Args;destruct(eval s (Op asm.Add _)) as [dst|] in Args;[|discriminate Args].
destruct(eval s (Var Local(strlit "w"))) as [w|] in Args;[|discriminate Args].
change(eval s (Var Local(strlit "ll"))=Some(ValWord(n2w n))) in Len;rewrite Len in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(function_body guestFn_rlp_put_be,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros r t k E Ok W;eapply N.le_trans;[refine(rlp_put_be_work _ (n2w n) _ _ _ _ _ E Ok W);[exact M|]|].
- unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold be_writer_price;rewrite w2n_n2w,N.mod_small by (change(n<18446744073709551616);lia);lia.
Qed.
End Qz3ab.

Module Qz3ac.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Definition encoded_range {F} (s t:state 64 F) (dst:word 64) (ret:panSem.v 64):=
exists n,1<=n<=9 /\ret=ValWord(n2w n) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) n.
Lemma encoding_return {F} (s t:state 64 F) e w ret:
eval s e=Some(ValWord w) ->evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->ret=ValWord w /\t=empty_locals s.
Proof. intros V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E;destruct(_ <=? _) in E;[injection E as <- <-;auto|discriminate E]. Qed.

Lemma short_encoding_arm {F} (s t:state 64 F) g value tail ret dst:
has_word s(strlit "dst")dst ->
evaluate(Seq(If g (Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1)))) Skip)tail,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret \/ evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intros D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;right;exact E. }
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(StoreByte(loc "dst")value,s)) as [[err|] u] eqn:Store.
{ rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;change(eval s(loc "dst")=Some(ValWord dst)) in D;rewrite D in Store.
destruct(eval s value) as [[[v]| |]|] in Store;try discriminate E;try (injection Store as <- _;discriminate E).
cbn [ValWord] in Store;destruct(mem_store_byte _ _ _ _ _) in Store;[discriminate Store|injection Store as <- _;discriminate E]. }
rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- <-.
destruct(byte_write_range (loc "dst") value s u dst (w2n dst) 1 D ltac:(lia) Store) as (_ & G & Mem).
left;exists 1;split;[lia|split;[reflexivity|split;[exact G|exact Mem]]].
Qed.

Definition put_be_field key:=Call(Some(None,None))(strlit "rlp_put_be")
[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"].
Definition sized_be_payload prefix key:=Seq(StoreByte(loc "dst")prefix)(Seq(put_be_field key)word_result).
Definition measured_be_payload prefix key:=DecCall(strlit "ll") One (strlit "rlp_be_len")[Var Local key](sized_be_payload prefix key).

Lemma payload_writer_range {F} key (s t:state 64 F) dst n:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "ll")(n2w n) ->
n<=8 ->w2n dst+9<=dimword 64 ->evaluate(put_be_field key,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst+1) n.
Proof.
intros C D Len Small Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & v & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"]=Some vs) in Args.
cbn [OPT_MMAP] in Args;rewrite(increment_eval _ _ _ _ D) in Args.
destruct(eval s(Var Local key)) as [w|] in Args;[|discriminate Args].
change(eval s(loc "ll")=Some(ValWord(n2w n))) in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(function_body guestFn_rlp_put_be,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:has_word entry(strlit "dst")(dst+n2w 1)%w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1) by (rewrite frame_slot_offset by lia;reflexivity).
assert(Length:w2n(n2w n:word 64)=n) by (rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
destruct(rlp_put_be_output entry z _ _ _ B Nn ltac:(rewrite Start,Length;lia) Run) as (G & Outside).
rewrite Start,Length in Outside;split;[reflexivity|split;[exact G|exact Outside]].
Qed.

Lemma encoded_payload_range {F} prefix key (s t:state 64 F) dst n ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "ll")(n2w n) ->
n<=8 ->w2n dst+9<=dimword 64 ->evaluate(sized_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
Proof.
intros C D Len Small Fit E;destruct(after_byte_store _ _ _ _ _ _ E) as (u & Store & Rest).
destruct(returning_sequence (put_be_field key) word_result u t ret eq_refl Rest) as (z & Write & Ret).
destruct(byte_write_range (loc "dst") _ s u dst (w2n dst) 1 D ltac:(lia) Store) as (Lu & Gu & First).
assert(Du:has_word u(strlit "dst")dst) by (unfold has_word;rewrite Lu;exact D).
assert(Nu:has_word u(strlit "ll")(n2w n)) by (unfold has_word;rewrite Lu;exact Len).
destruct(payload_writer_range key u z dst n (eq_trans(evaluate_code_invariant _ _ _ _ Store) C) Du Nu Small Fit Write) as (Lz & Gz & RestBytes).
assert(Nz:has_word z(strlit "ll")(n2w n)) by (unfold has_word;rewrite Lz;exact Nu).
assert(Rv:eval z (Op asm.Add [Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ cbn [eval loc OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(encoding_return _ _ _ _ _ Rv Ret) as (-> & ->);exists(1+n);split;[lia|split;[reflexivity|split;[exact(eq_trans Gz Gu)|]]].
intros a Outside;change(memory z a=memory s a);rewrite RestBytes by (destruct Outside;[left|right];lia);apply First;destruct Outside;[left|right];lia.
Qed.

Lemma measured_be_output {F} prefix key (s t:state 64 F) dst w ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s key w ->
w2n dst+9<=dimword 64 ->evaluate(measured_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->encoded_range s t dst ret.
Proof.
intros C D W Fit Long.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Long) as (vs & pc & ls & sh & len & mid & last & Args & Look & Measure & Write & ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs) in Args;cbn [OPT_MMAP loc eval] in Args;rewrite W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_be_length_result entry mid w len V Measure) as (n & -> & Small).
pose proof(read_only_sound no_reads (@no_reads_sound F) (function_body guestFn_rlp_be_len) eq_refl entry mid _ C Measure) as Data.
lazymatch type of Write with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "ll")(n2w n)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoded_payload_range prefix key bound last dst n ret (eq_trans(evaluate_code_invariant _ _ _ _ Measure) C) Db Nb Small Fit Write) as (k & K & R & G & Outside).
exists k;split;[exact K|split;[exact R|split;[exact(eq_trans G (f_equal snd Data))|]]].
intros a A;change(memory last a=memory s a);rewrite Outside by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.

Theorem rlp_word_output_range {F} (s t:state 64 F) dst w ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "w")w ->
w2n dst+9<=dimword 64 ->evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->encoded_range s t dst ret.
Proof.
intros C D W Fit E;destruct(short_encoding_arm _ _ _ _ _ _ _ D E) as [Done|Rest];[exact Done|].
destruct(short_encoding_arm _ _ _ _ _ _ _ D Rest) as [Done|Long];[exact Done|].
exact(measured_be_output (Op asm.Add[Const(n2w 128);loc "ll"]) (strlit "w") s t dst w ret C D W Fit Long).
Qed.

Theorem rlp_header_output_range {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n dst+9<=dimword 64 ->evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->encoded_range s t dst ret.
Proof.
intros C D Len Fit E;destruct(short_encoding_arm _ _ _ _ _ _ _ D E) as [Done|Long];[exact Done|].
exact(measured_be_output (Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n") s t dst len ret C D Len Fit Long).
Qed.
End Qz3ac.

Module Qz3ad.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Definition start_fresh : prog 64 := Call (Some(None,None)) (strlit "state_fresh_tx") [].
Definition set_balance_index : prog 64 := Assign Global (strlit "bal_index") (Op asm.Add [loc "index";Const(n2w 1)]).
Definition from_encoding:=match tx_body with Seq _ (Seq _ q)=>q|_=>Skip end.
Lemma setup_shape:tx_body=Seq start_fresh (Seq set_balance_index from_encoding).
Proof. reflexivity. Qed.

Import ProtectedGlobal Qz2a5.
Lemma fresh_block_pointer {F} (s t:state 64 F) ret :
code s=guest_table ->evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo").
Proof.
intros C E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first fresh_tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence first fresh_tail s t ret eq_refl E) as (u & A & Tail).
pose proof(full_globals_sound (strlit "bo") _ (@preserves_key_sound F (strlit "bo") 8) fresh_tail ltac:(vm_compute;reflexivity)
u t _ (eq_trans(evaluate_code_invariant _ _ _ _ A) C) Tail) as End;rewrite End.
unfold first in A;rewrite evaluate_eqn in A;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in A.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate A];destruct(clock s=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:B;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;rewrite C in L.
exact(preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) z _ C B).
Qed.
Theorem transaction_encoding_frame {F} (s t:state 64 F) ret:
mapped s -> evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists enc,reached tx_body s from_encoding enc /\
evaluate(from_encoding,enc)=(Some(panSem.Return ret),t) /\ locals enc=locals s /\
FLOOKUP(globals enc)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") /\
(forall cell,protected_transition s enc cell).
Proof.
intros M E;rewrite setup_shape in E.
destruct(returning_sequence start_fresh _ s t ret eq_refl E) as (u & Fresh & Tail).
destruct(returning_sequence set_balance_index _ u t ret eq_refl Tail) as (enc & Wrote & Run).
assert(R:reached tx_body s from_encoding enc).
{ rewrite setup_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|apply seq_right_run;exact Wrote]. }
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I) as (vs & pc & ls & sh & v & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
unfold set_balance_index in Wrote;rewrite evaluate_eqn in Wrote;cbn [evaluate_body] in Wrote.
destruct(eval _ _) as [idx|] in Wrote;[|discriminate Wrote];destruct(is_valid_value _ _ _ _) in Wrote;[injection Wrote as <-|discriminate Wrote].
eexists;split;[exact R|split;[exact Run|split;[reflexivity|split]]].
- cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact(fresh_block_pointer (set_locals ls(dec_clock s)) z v (proj1 M) Body).
-

intro a;intros hp fp sp Ptr Ok Low.
destruct(fresh_transaction_preserves (set_locals ls(dec_clock s)) z v a M Body hp fp sp Ptr Ok Low)
as (next & P & O & Grow & Cell).
exists next;split;[|split;[exact O|split;assumption]].
exact(independent_global_arenas (set_locals(locals s)z) (strlit "bal_index") idx _ _ _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) P).
Qed.
End Qz3ad.

Module Qz3ae.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Fixpoint length_reader allow (p:prog 64):bool:=match p with
| Seq a b=>length_reader allow a && length_reader allow b
| Call None f _=>allow f
| _=>read_only allow p end.

Lemma length_reader_sound {F} allow (Env:@read_env F allow) p:
length_reader allow p=true ->@preserves_data F p.
Proof.
induction p;try solve [apply(read_only_sound _ Env)].
- cbn [length_reader];intros Q s t r C E;apply andb_true_iff in Q as (A & B).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s)) as [o u] eqn:U;pose proof(IHp1 A _ _ _ C U) as Data.
destruct o;[injection E as <- <-;exact Data|].
exact(eq_trans(IHp2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ U) C) E) Data).
- destruct o;[apply(read_only_sound _ Env)|].
intros Q s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:U;pose proof(Env _ Q _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C U) as Data.
destruct o as [[]|];try solve [injection E as <- <-;exact Data].
destruct(negb _);injection E as <- <-;exact Data.
Qed.

Fixpoint reader_env (names:list mlstring):mlstring->bool:=
match names with []=>no_reads|f::tail=>grant f (reader_env tail) end.
Fixpoint check_readers (names:list mlstring):bool:=
match names with []=>true|f::tail=>check_readers tail &&
match FLOOKUP guest_table f with Some(_,(body,_))=>length_reader(reader_env tail)body|None=>false end end.
Lemma checked_readers_sound {F} names:
check_readers names=true ->@read_env F (reader_env names).
Proof.
induction names as [|f names IH];[intros _;apply no_reads_sound|].
cbn [check_readers reader_env];intros H;apply andb_true_iff in H as (Tail & Head).
apply grant_sound;[auto|];intros vs pc ls sh Look.
unfold lookup_code in Look;destruct(FLOOKUP guest_table f) as [[ps [b shape]]|] eqn:D;[|discriminate Head].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
apply(length_reader_sound _ (IH Tail) _ Head).
Qed.
Definition sizing_readers:=map strlit ["auth_list_payload_len";"auth_payload_len";"rlp_word_encoded_len";
"tx_u256_encoded_len";"u256_byte_length";"u256_bit_length";"bit_length64";"access_list_payload_len";
"rlp_list_header_len";"rlp_header_len";"rlp_be_len"].
Lemma sizing_readers_checked:check_readers sizing_readers=true.
Proof. vm_compute;reflexivity. Qed.
Theorem encoding_bound_read_only {F}:@preserves_data F (function_body guestFn_tx_encode_bound).
Proof.
apply(length_reader_sound _ (checked_readers_sound sizing_readers sizing_readers_checked));vm_compute;reflexivity.
Qed.

Definition encoding_program:=function_body guestFn_tx_encode_generic.
Definition encoding_writes:=match encoding_program with DecCall _ _ _ _ (DecCall _ _ _ _ body)=>body|_=>Skip end.
Definition allocate_encoding:=DecCall(strlit "buf") One (strlit "alloc")[loc "bound"] encoding_writes.
Lemma encoding_allocation_shape:
encoding_program=DecCall(strlit "bound") One (strlit "tx_encode_bound")[loc "tx"] allocate_encoding.
Proof. reflexivity. Qed.






Import Qz3ad Qz12e.
End Qz3ae.

Module Qz3af.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Lemma u256_byte_length_bound {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_u256_byte_length,s)=(Some(panSem.Return ret),t) ->
exists n,ret=ValWord n /\w2n n<=32.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & bits & mid & last & Args & Look & Call & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "u256_bit_length")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_bit_length,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
destruct(u256_bit_length_bound (set_locals ls(dec_clock s)) mid bits C Call) as (w & -> & Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Nn:has_word entry(strlit "n")w) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(n:=word_lsr (w+n2w 7)%w 3).
assert(Result:eval entry (panLang.Shift ast.Lsr (increment(strlit "n")(n2w 7)) (Const(n2w 3)))=Some(ValWord n)).
{ cbn [eval];rewrite(increment_eval _ _ _ _ Nn);reflexivity. }
destruct(encoding_return _ _ _ _ _ Result Run) as (-> & _);exists n;split;[reflexivity|].
unfold n;rewrite w2n_lsr,frame_slot_offset by (change(dimword 64) with 18446744073709551616;lia);change((w2n w+7)/8<=32);lia.
Qed.

Import Qza3 Qz2 Qz31.
Definition scalar_bytes:=function_body guestFn_u256_to_be_min.
Definition scalar_iteration:=match scalar_bytes with DecCall _ _ _ _ (Dec _ _ _ (Seq(While _ b)_))=>b|_=>Skip end.
Definition scalar_loop:=While(Cmp asm.Lower(loc "i")(loc "len"))scalar_iteration.
Lemma scalar_iteration_ordinary {F} (s t:state 64 F) r:evaluate(scalar_iteration,s)=(r,t) ->ordinary_exit r.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [scalar_iteration scalar_bytes function_body guestFn_u256_to_be_min body evaluate_body] in E.
destruct(eval s _) as [v|];[destruct(bool_decide _)|];try solve[injection E as <- _;exact Logic.I].
lazymatch type of E with context[evaluate(?b,?st)]=>destruct(evaluate(b,st)) as [o u] eqn:Bind end;injection E as <- <-.
rewrite evaluate_eqn in Bind;cbn [evaluate_body] in Bind.
destruct(OPT_MMAP _ _) in Bind;[destruct(lookup_code _ _ _) as [[p [ls sh]]|] in Bind|];try solve[injection Bind as <- _;exact Logic.I].
destruct(clock _=?0) in Bind;[injection Bind as <- _;exact Logic.I|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(p,_)) as [[res|] z] eqn:Run in Bind;try destruct res;try solve[injection Bind as <- _;exact Logic.I].
destruct(_ && _)%bool in Bind;[|injection Bind as <- _;exact Logic.I].
lazymatch type of Bind with context[evaluate(?b,?st)]=>destruct(evaluate(b,st)) as [a w] eqn:Tail;injection Bind as <- _;exact(byte_assign_exit b eq_refl _ _ _ Tail) end.
Qed.
Lemma scalar_iteration_frame {F} (s t:state 64 F) dst i len:
code s=guest_table ->has_word s(strlit "out")dst ->has_word s(strlit "i")i ->
w2n i<len ->w2n dst+len<=dimword 64 ->evaluate(scalar_iteration,s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n dst) len.
Proof.
intros C D I Inside Fit E;destruct(normal_decl _ _ _ _ _ _ E) as (pos & last & _ & Bind & ->).
destruct(normal_bind _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & limb & mid & z & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "u256_limb")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "i",One)],(function_body guestFn_u256_limb,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (C:code(set_var(strlit "pos")pos s)=guest_table) Fn Look) as ->.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) (function_body guestFn_u256_limb) eq_refl entry mid _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(staged:=st) in * end.
assert(Dst:has_word staged(strlit "out")dst) by (unfold staged,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Idx:has_word staged(strlit "i")i) by (unfold staged,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
destruct(seq_done _ _ _ _ Body) as (u & Store & End).
assert(A:eval staged(Op asm.Add[loc "out";loc "i"])=Some(ValWord(dst+i)%w)) by
(cbn [eval loc OPT_MMAP];rewrite Dst,Idx;change(Some(ValWord(dst+(i+n2w 0))%w)=Some(ValWord(dst+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(R:w2n dst<=w2n(dst+i)%w<w2n dst+len) by (assert(H:w2n(dst+i)%w=w2n dst+w2n i) by (rewrite <-(n2w_w2n i) at 1;apply frame_slot_offset;lia);lia).
destruct(byte_write_range _ _ staged u _ _ _ A R Store) as (_ & G & Mem).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
split;[exact(eq_trans G (f_equal snd Data))|intros a Out;change(memory u a=memory s a);rewrite Mem by exact Out;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity].
Qed.

Lemma scalar_loop_frame {F} (s t:state 64 F) dst len:
code s=guest_table ->has_word s(strlit "out")dst ->has_word s(strlit "len")len ->
w2n dst+w2n len<=dimword 64 ->evaluate(scalar_loop,s)=(None,t) ->
has_word t(strlit "len")len /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(w2n len).
Proof.
remember(clock s) as fuel;revert s t Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t -> C D Len Fit E;unfold scalar_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|] eqn:G;try discriminate E;destruct(negb _) eqn:Test.
2:{ injection E as <-;split;[exact Len|split;[reflexivity|intros a _;reflexivity]]. }
apply Bool.negb_true_iff in Test;assert(Nz:w<>n2w 0) by (intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz) as (i & upper & I & U & Inside);change(FLOOKUP(locals s)(strlit "len")=Some(ValWord upper)) in U;rewrite Len in U;injection U as <-.
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(scalar_iteration,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(scalar_iteration_ordinary _ _ _ Step);destruct r;contradiction || discriminate E. }
destruct(scalar_iteration_frame (dec_clock s) u dst i (w2n len) C D I Inside Fit Step) as (G1 & Mem1).
pose proof(nested_stride_sound (strlit "len") scalar_iteration 0 eq_refl (dec_clock s) len Len) as Lu.
pose proof(nested_stride_sound (strlit "out") scalar_iteration 0 eq_refl (dec_clock s) dst D) as Du.
rewrite Step,(proj1 WORD_ADD_0) in Lu,Du.
pose proof(evaluate_clock _ _ _ _ Step) as T;change(clock u<=clock s-1) in T.
destruct(IH (clock u) ltac:(lia) u t eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Du Lu Fit E) as (L & G2 & Mem2).
split;[exact L|split;[exact(eq_trans G2 G1)|intros a A;exact(eq_trans(Mem2 a A)(Mem1 a A))]].
Qed.

Theorem scalar_bytes_output {F} (s t:state 64 F) dst ret:
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(scalar_bytes,s)=(Some(panSem.Return ret),t) ->
exists len,ret=ValWord len /\ w2n len<=32 /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(w2n len).
Proof.
intros C D Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & mid & done_ & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_byte_length,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
set(entry:=set_locals ls(dec_clock s)) in *.
destruct(u256_byte_length_bound entry mid v C Call) as (len & -> & Small).
pose proof(length_reader_sound _ (@checked_readers_sound F sizing_readers sizing_readers_checked) (function_body guestFn_u256_byte_length) eq_refl entry mid _ C Call) as Data.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (v & last & [= <-] & Both & ->).
destruct(seq_return_after scalar_loop _ _ _ _ (fun a b w H=>ordinary_while _ _ (@scalar_iteration_ordinary F) a b _ H) Both) as (u & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(L:has_word start(strlit "len")len) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P:has_word start(strlit "out")dst) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
destruct(scalar_loop_frame start u dst len (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) P L ltac:(lia) Loop) as (Lu & Gu & Mem).
destruct(encoding_return u last (loc "len") len ret Lu Ret) as (-> & ->).
exists len;split;[reflexivity|split;[exact Small|split;[exact(eq_trans Gu(f_equal snd Data))|]]].
intros a A;change(memory u a=memory s a);rewrite Mem by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.
End Qz3af.

Module Qz3b0.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Definition small_header_post {F} (s t:state 64 F) dst ret:=
ret=ValWord(n2w 1:word 64) /\globals t=globals s /\unchanged_around_bytes s t (w2n(dst:word 64)) 1.
Lemma return_single_byte {F} value (s t:state 64 F) ret dst:
has_word s(strlit "dst")dst ->
evaluate(Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1))),s)=(Some(panSem.Return ret),t) ->
small_header_post s t dst ret.
Proof.
intros D E;destruct(after_byte_store _ _ _ _ _ _ E) as (u & B & Ret).
destruct(encoding_return u t (Const(n2w 1)) (n2w 1) ret eq_refl Ret) as (-> & ->).
destruct(byte_write_range (loc "dst") value s u dst (w2n dst) 1 D ltac:(lia) B) as (_ & G & Mem);split;[reflexivity|split;assumption].
Qed.

Lemma short_header_output {F} (s t:state 64 F) dst len ret:
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n len<=55 ->
evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->
small_header_post s t dst ret.
Proof.
intros D Len Small E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_write_header body evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Len in E;cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64)) with 55 in E.
assert(No:(55 <? w2n len)=false) by (apply N.ltb_ge;lia);rewrite No in E;cbn [negb] in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s)) as [[r|] u] eqn:B end.
{ injection E as -> ->;eapply return_single_byte;[exact D|exact B]. }
destruct(seq_done _ _ _ _ B) as (z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
Qed.

Definition encode_bytes:=function_body guestFn_rlp_encode_bytes.
Definition string_long:=match encode_bytes with Seq _ q=>q|_=>Skip end.
Definition string_copy:=match string_long with DecCall _ _ _ _ (Seq c _)=>c|_=>Skip end.
Lemma string_copy_range {F} (s t:state 64 F) dst len:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "h")(n2w 1) ->
has_word s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->
evaluate(string_copy,s)=(None,t) ->locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst+1)(w2n len).
Proof.
intros C D H Len Small Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w 1)%w)) by
(cbn [eval loc OPT_MMAP];rewrite D,H;reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs) in Args.
cbn [OPT_MMAP] in Args;rewrite A in Args;destruct(eval s(loc "src")) as [src|] in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len)) in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")(dst+n2w 1)%w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w(w2n len))) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1) by (apply frame_slot_offset;lia).
split;[reflexivity|split;[exact(memcpy_globals entry z _ C Call)|]].
rewrite <-Start;exact(copied_range entry z _ (w2n len) val Base Nn ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(rewrite Start;lia) Call).
Qed.

Lemma short_string_long {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n len<=55 ->
w2n dst+56<=dimword 64 ->evaluate(string_long,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+w2n len)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(1+w2n len).
Proof.
intros C D Len Small Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn [OPT_MMAP eval] in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_header_output _ _ _ _ _ Base Nn Small Header) as (-> & G & Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence string_copy _ bound last ret eq_refl Tail) as (u & Copy & Ret).
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "n")len) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:has_word bound(strlit "h")(n2w 1)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(string_copy_range bound u dst len (eq_trans(evaluate_code_invariant _ _ _ _ Header) C) Db Hb Nb Small Fit Copy) as (L & G' & Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(1+w2n len)))).
{ cbn [eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w 1+(len+n2w 0))%w)=Some(ValWord(n2w(1+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(encoding_return u last _ _ _ V Ret) as (-> & ->).
split;[reflexivity|split;[exact(eq_trans G' G)|]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by (destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.

Lemma byte_string_cases {F} (s t:state 64 F) dst len ret (post:Prop):
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
(small_header_post s t dst ret ->post) ->
(forall u:state 64 F,code u=code s ->memaddrs u=memaddrs s ->has_word u(strlit "dst")dst ->has_word u(strlit "n")len ->
globals u=globals s ->memory u=memory s ->evaluate(string_long,u)=(Some(panSem.Return ret),t) ->post) ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->post.
Proof.
intros D Len Early Fallback E.
rewrite evaluate_eqn in E;cbn [encode_bytes function_body guestFn_rlp_encode_bytes body evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[w]| |]|] eqn:Cond;try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;exact(Fallback s eq_refl eq_refl D Len eq_refl eq_refl E). }
rewrite(evaluate_eqn(Dec _ _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval s (LoadByte(Var Local(strlit "src")))) as [v|] eqn:Byte in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
set(bound:=set_locals(locals s |+ (strlit "b",v)) s) in *.
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval bound _) as [[[test]| |]|] eqn:Cmp;try discriminate E;destruct(negb _).
- lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound)) as [[r|] u] eqn:Arm end.
+ injection E as -> <-;destruct(return_single_byte _ _ _ _ _ Db Arm) as (V & G & Mem);apply Early;exact(conj V(conj G Mem)).
+ destruct(seq_done _ _ _ _ Arm) as (z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E;lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st) in * end.
apply(Fallback resumed eq_refl eq_refl);[| |reflexivity|reflexivity|exact E].
all:unfold resumed,bound,has_word;cbn [set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D || exact Len.
Qed.

Theorem short_bytes_output {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n len<=55 ->
w2n dst+56<=dimword 64 ->evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=1+w2n len /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros C D Len Small Fit E;eapply(byte_string_cases s t dst len ret);[exact D|exact Len| | |exact E].
- intros (R & G & Mem);exists 1;split;[lia|auto].
- intros u Cu _ Du Nu G M Run;destruct(short_string_long _ _ _ _ _ (eq_trans Cu C) Du Nu Small Fit Run) as (Ret & Gu & Mem).
exists(1+w2n len);split;[lia|split;[exact Ret|split;[congruence|intros a A;rewrite <-M;exact(Mem a A)]]].
Qed.
End Qz3b0.

Module Qz3b1.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Definition cursor_advance:prog 64:=Assign Local(strlit "p")(Op asm.Add[loc "p";loc "w"]).
Definition emit_word e:=Seq(Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";e]) cursor_advance.
Lemma word_emission_range {F} (s t:state 64 F) p e:
code s=guest_table ->has_word s(strlit "p")p ->w2n p+9<=dimword 64 ->
evaluate(emit_word e,s)=(None,t) ->
exists n,1<=n<=9 /\has_word t(strlit "p")(p+n2w n)%w /\globals t=globals s /\unchanged_around_bytes s t (w2n p) n.
Proof.
intros C P Fit E;destruct(seq_done _ _ _ _ E) as (u & Call & Advance).
rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;cbn [OPT_MMAP loc eval] in Call;rewrite P in Call.
destruct(eval s e) as [v|] eqn:V in Call;[|discriminate Call].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by (vm_compute;reflexivity).
cbn [OPTION_BIND] in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_ && _)%bool eqn:Accept in Call;[|discriminate Call].
apply Bool.andb_true_iff in Accept as [_ Types];apply bool_decide_spec in Types;inversion Types as [|? ? ? ? _ Tail];inversion Tail as [|? ? ? ? Shape _];subst;destruct v as [[w]| |];try discriminate Shape.
destruct(clock s=?0) in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(word_encoder,?st)]=>set(entry:=st) in * end.
destruct(evaluate(word_encoder,entry)) as [[r|] z] eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _) in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _) in Call;[injection Call as <-|discriminate Call].
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z p w _ C D W Fit Run) as (n & Bound & -> & Glob & Mem).
destruct(assignment_state _ _ _ _ Advance) as (v & Add & ->).
cbn [eval loc OPT_MMAP set_var set_locals locals] in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as <-.
exists n;split;[exact Bound|split;[|split;[exact Glob|exact Mem]]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.

Definition chain_word:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0))) (emit_word(tx_field 8)) Skip.
Definition after_chain_word:=match encoding_writes with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ rest))))=>rest|_=>Skip end.
End Qz3b1.

Module Qz3b2.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3af Qz3b0 Qz1ad.
Lemma release_heap_state {F} (s t:state 64 F) hp ret:
has_word s(strlit "m")hp ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return ret),t) ->
globals t=globals s |+ (strlit "heap_ptr",ValWord hp) /\memory t=memory s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body function_body guestFn_heap_release body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _)) in E;cbn [evaluate_body eval lookup_kvar] in E;rewrite H in E;destruct(is_valid_value _ _ _ _) in E;[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;injection E as _ <-;split;reflexivity.
Qed.

Definition scalar_emitter:=function_body guestFn_tx_put_u256.
Theorem scalar_emitter_output {F} (s t:state 64 F) dst hp ret:
code s=guest_table ->has_word s(strlit "dst")dst ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->w2n dst+56<=dimword 64 ->
evaluate(scalar_emitter,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=33 /\ret=ValWord(n2w k) /\globals t=globals s /\
forall a,(w2n a+8<=w2n dst \/w2n dst+k<=w2n a) ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C D Hp Hi Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?st)=_=>set(m:=st) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?st)=_=>set(alloc:=st) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w 32)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem1 & Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
lazymatch type of E1 with evaluate(_,?st)=_=>set(a1:=st) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E1) as (vs & p2 & ls2 & sh2 & size & z2 & t2 & Args2 & L2 & Convert & E2 & ->).
assert(C1:code a1=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
assert(D2:FLOOKUP guest_table(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(scalar_bytes,One))) by (vm_compute;reflexivity).
assert(Tmp:has_word a1(strlit "tmp")hp) by (unfold a1,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP eval] in Args2;destruct(FLOOKUP(locals a1)(strlit "v")) as [arg|] in Args2;[|discriminate Args2];rewrite Tmp in Args2;injection Args2 as <-.
unfold lookup_code in L2;rewrite C1,D2 in L2;destruct(_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>set(conv:=st) in * end.
assert(Out:has_word conv(strlit "out")hp) by (unfold conv,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room32:w2n hp+32<=dimword 64) by (specialize(Room Hi);change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room;pose proof(w2n_lt(heap_next hp(n2w 32)));lia).
destruct(scalar_bytes_output conv z2 hp size C1 Out Room32 Convert) as (len & -> & Small & Gl2 & Mem2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(a2:=st) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E2) as (vs & p3 & ls3 & sh3 & width & z3 & t3 & Args3 & L3 & Encode & E3 & ->).
assert(C2:code a2=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Convert) C1).
assert(D3:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by (vm_compute;reflexivity).
assert(Addr:has_word a2(strlit "dst")dst) by (unfold a2,a1,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Source:has_word a2(strlit "tmp")hp) by (unfold a2,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tmp).
assert(Count:has_word a2(strlit "n")len) by (unfold a2,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP eval] in Args3;rewrite Addr,Source,Count in Args3;injection Args3 as <-.
unfold lookup_code in L3;rewrite C2,D3 in L3;destruct(_ && _)%bool in L3;[injection L3 as <- <- <-|discriminate L3].
lazymatch type of Encode with evaluate(_,?st)=_=>set(enc:=st) in * end.
assert(De:has_word enc(strlit "dst")dst) by (unfold enc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ne:has_word enc(strlit "n")len) by (unfold enc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output enc z3 dst len width C2 De Ne ltac:(lia) Fit Encode) as (k & Bound & -> & Gl3 & Mem3).
lazymatch type of E3 with evaluate(_,?st)=_=>set(a3:=st) in * end.
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[loc "mark"]) _ a3 t3 ret eq_refl E3) as (u & Release & Ret).
destruct(ordinary_call_exit _ _ _ _ _ Release Logic.I) as (vs & p4 & ls4 & sh4 & rv & z4 & Args4 & L4 & Exit & _ & ->).
assert(C3:code a3=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode) C2).
assert(Saved:has_word a3(strlit "mark")hp) by (unfold a3,a2,a1,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP loc eval] in Args4;rewrite Saved in Args4;injection Args4 as <-.
unfold lookup_code in L4;rewrite C3,heap_release_entry in L4;destruct(_ && _)%bool in L4;[injection L4 as <- <- <-|discriminate L4].
lazymatch type of Exit with evaluate(_,?st)=_=>set(rel:=st) in * end.
assert(MarkArg:has_word rel(strlit "m")hp) by (unfold rel,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(release_heap_state rel z4 hp rv MarkArg Exit) as (Gl4 & Mem4).
assert(Width:has_word (set_locals(locals a3)z4)(strlit "w")(n2w k)) by (unfold a3,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return _ _ (loc "w") (n2w k) _ Width Ret) as (-> & ->).
exists k;split;[lia|split;[reflexivity|split]].
- change(globals z4=globals s);change(globals z4=globals z3 |+ (strlit "heap_ptr",ValWord hp)) in Gl4.
change(globals z3=globals z2) in Gl3;change(globals z2=globals z1) in Gl2;rewrite Gl4,Gl3,Gl2,Gl1,FUPDATE_EQ.
apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|];[subst key;symmetry;exact Hp|reflexivity].
- intros cell A B;change(memory z4 cell=memory s cell);rewrite Mem4;change(memory z3 cell=memory s cell);rewrite Mem3 by exact A.
change(memory z2 cell=memory s cell);rewrite Mem2 by (destruct B;[left|right];lia);change(memory z1 cell=memory s cell);rewrite Mem1;reflexivity.
Qed.
End Qz3b2.

Module Qz3b3.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3af Qz3b0 Qz1ad.
Import Qz3b1 Qz3b2.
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
End Qz3b3.

Module Qz3b4.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3af Qz3b0 Qz1ad.
Import Qz3b1 Qz3b2.
Import Qz3b3.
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
End Qz3b4.

Module Qz3b5.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3af Qz3b0 Qz1ad.
Import Qz3b1 Qz3b2.
Import Qz3b3.
Import Qz3b4.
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
End Qz3b5.

Module Qz3b6.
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
Import Qz5 Qz3 Qz1 Qz195 Qz17 Qz3ac Qz3b5 Qz3b1 Qza4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3a9 Qz63.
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
End Qz3b6.

Module Qz3b7.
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
End Qz3b7.

Module Qz3b8.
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
End Qz3b8.

Module Qz3b9.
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
Import Qz3b7 Qz3ae Qz51.
Definition value_size_expr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 168)).
Definition value_ptr_expr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 160)).
Definition value_add:=DecCall(strlit "vl2")One(strlit "rlp_value_encoded_len")[value_ptr_expr;value_size_expr]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "vl2")])).
Definition branch_sizes:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq child_size_loop value_add).




Definition scan_readers:=map strlit ["node_ref_len";"mpt_fail"].
Lemma scan_keeps_data {F}:@preserves_data F child_size_loop.
Proof. apply(length_reader_sound (reader_env scan_readers) (checked_readers_sound scan_readers ltac:(vm_compute;reflexivity)));
vm_compute;reflexivity. Qed.
End Qz3b9.

Module Qz3ba.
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








Definition fill_bytes:exp 64:=Op asm.Add [Var Local(strlit "hl");Var Local(strlit "payload")].
Definition buffer_tail:=match function_body guestFn__node_rlp_finish with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p)))))))=>p|_=>Skip end.
Definition fill_buffer:=DecCall(strlit "buf")One(strlit "alloc")[fill_bytes]buffer_tail.
End Qz3ba.

Module Qz3bb.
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
Import Qz3b7 Qz3ae Qz51.
Import Qz3b9 Qz3ba.
Definition extension_size_expr:=panLang.Load One(increment(strlit "node")(n2w 48)):exp 64.
Definition extension_sizes:=DecCall(strlit "rl")One(strlit "node_ref_len")[extension_size_expr]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "rl")])).
Definition when_tag tag (p:prog 64):=If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w tag)))p panLang.Skip.
End Qz3bb.

Module Qz3bc.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz3c Qz0 Qz22 Qz14.

Import Qz74.
Import Qza3 Qz387 Qz8c Qz75 Qz131 Qz2a0 Qz49 Qz3e Qz2a.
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
End Qz3bc.

Module Qz3bd.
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
Lemma finish_field_word {F} (s:state 64 F) key ptr off w got:
has_word s key ptr ->memory s(ptr+n2w off)%w=panSem.Word w ->
eval s (panLang.Load One(increment key(n2w off)))=Some(ValWord got) ->got=w.
Proof.
intros Ptr Cell Read;cbn [eval] in Read;rewrite(increment_eval _ _ _ _ Ptr) in Read;
cbn [ValWord mem_load mem_load_f] in Read.
destruct(classical_dec _);[rewrite Cell in Read;now injection Read|discriminate].
Qed.
End Qz3bd.

Module Qz3be.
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
End Qz3be.

Module Qz3bf.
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
Import Qz3be.
Definition extend_prepare:=match function_body guestFn__node_rlp_begin with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (If _ p _) _))))=>p|_=>panLang.Skip end.
End Qz3bf.
