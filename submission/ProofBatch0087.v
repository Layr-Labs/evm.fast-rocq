From Candidate Require Import ProofBatch0029 ProofBatch0038 ProofBatch0003 ProofBatch0033 ProofBatch0000 ProofBatch0001 ProofBatch0005 ProofBatch0059 ProofBatch0058 ProofBatch0002 ProofBatch0021 ProofBatch0072 ProofBatch0012 ProofBatch0083 ProofBatch0028 ProofBatch0084 ProofBatch0024 ProofBatch0086 ProofBatch0061 ProofBatch0013 ProofBatch0023 ProofBatch0011 ProofBatch0063 ProofBatch0006 ProofBatch0007 ProofBatch0066 ProofBatch0056 ProofBatch0039 ProofBatch0045 ProofBatch0032 ProofBatch0042 ProofBatch0035 ProofBatch0077 ProofBatch0034 ProofBatch0074 ProofBatch0036 ProofBatch0060 ProofBatch0004 ProofBatch0044 ProofBatch0020 ProofBatch0040 ProofBatch0075 ProofBatch0051 ProofBatch0046 ProofBatch0054 ProofBatch0026 ProofBatch0055 ProofBatch0073 ProofBatch0053 ProofBatch0018 ProofBatch0048 ProofBatch0052 ProofBatch0031 ProofBatch0025 ProofBatch0082 ProofBatch0043 ProofBatch0022 ProofBatch0076 ProofBatch0008 ProofBatch0014 ProofBatch0027 ProofBatch0009 ProofBatch0030 ProofBatch0037 ProofBatch0064 ProofBatch0010 ProofBatch0049 ProofBatch0057 ProofBatch0070 ProofBatch0041 ProofBatch0069 ProofBatch0068 ProofBatch0067 ProofBatch0081 ProofBatch0080 ProofBatch0079 ProofBatch0047 ProofBatch0050 ProofBatch0062 ProofBatch0078 ProofBatch0071 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qz1e00.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3a9 Qz5e4 Qz7e Qz431 Qz1 Qz3 Qz5 Qz1b Qz3f Qz60 Qza3 Qz101c Qzfb8 Qz46 Qz2b7 Qz16e1.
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
End Qz1e00.

Module Qz1e01.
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
Import Qz195 Qz1e00 Qz3ac Qz3a9 Qz3ab Qz5e4 Qz7e Qz431 Qz5 Qz3 Qz1 Qz46 Qz101c Qz1b Qz2b7 Qz1c7b Qz100e Qz384 Qz1c8a Qz31f.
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
destruct(Qz1c7b.entry3 u _ _ _ _ _ _ vs _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Write) C) Fn Av Entry)as(d & v & n & -> & -> & ->)end.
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
End Qz1e01.

Module Qz1e02.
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
Import Qz1e01 Qz1dfa Qz3ab Qz1c81 Qz100d Qz31f Qz7e Qz431 Qz5e4 Qz2b7 Qz16b1 Qz100e Qz1 Qz5 Qz3.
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
Qz7e.entry_call st f xs b ls rt ->(f=strlit "rlp_encode_word" \/f=strlit "rlp_encode_list_header") ->
scratchStart<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C HA Lex Here Entry Kind High;pose proof(lreach_code _ _ _ _ C Lex)as Cs;pose proof Entry as(vs & Av & _).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One)))by(vm_compute;reflexivity).
destruct(Qz16b1.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst & w & -> & -> & ->).
pose proof(nonce_destination en st p xs dst w C HA Lex Here Av).
apply(word_writes _ dst w addr);[exact Cs|param_word|param_word|lia].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(Qz16b1.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst & n & -> & -> & ->).
pose proof(header_destination en st p xs dst n C HA Lex Here Av).
apply(list_header_writes _ dst n addr);[exact Cs|param_word|param_word|lia].
Qed.
End Qz1e02.

Module Qz1e03.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.

Import alist.

Import Qz1dfb Qzee6 Qz1dff Qz1250 Qz1e02 Qz1dfe Qz3b0 Qz1df7 Qz1df9 Qz1c8f Qz1c78 Qz1c77 Qz1c8c.
Example recovery_calls_checked:forall p,forallb(fun f=>
bool_decide(f=strlit "secp256k1_recover") || bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") || bool_decide(f=strlit "rlp_encode_list_header")) || bool_decide(f=strlit "rlp_encode_bytes") || bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "memcpy") ||
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)(callees ra_body)=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Lemma recovery_address_writes {F}(en st:state 64 F) p xs b ls rt addr:
code en=guest_table ->lreach ra_body en p st ->calls_here p(strlit "rlp_encode_bytes")xs ->
Qz7e.entry_call st(strlit "rlp_encode_bytes")xs b ls rt ->
rlp_only st(strlit "rlp_encode_bytes")xs ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C Lex Here Entry Room High.
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]];pose proof Entry as(vs & Av & _).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
destruct(Qz1c7b.entry3 st _ _ _ _ _ _ vs b ls rt Cs Fn Av Entry)as(dst & src & n & -> & -> & ->).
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
reached Qz1d.entry_call start ra_body en ->code en=guest_table ->lreach ra_body en p st ->
calls_here p(strlit "rlp_put_u256")xs ->Qz7e.entry_call st(strlit "rlp_put_u256")xs b ls rt ->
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
assert(At:reached Qz1d.entry_call start p st)by(exact(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))).
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ (lreach_reached _ _ _ _ Alloc))as Site.
destruct(initialized_allocation_room input ctxt s0 k _ _ _ _ u D Site)as(hp & Ptr & _ & Low & _);exists hp;auto.
Qed.
Theorem initialized_recovery_writes input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start ra_body en ->scratchStart<=w2n addr ->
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
destruct(Qz1c7b.entry3 st _ _ _ _ _ xs vs b ls rt(lreach_code _ _ _ _ C Lex) k_decls Av Entry)as(a & n & out & -> & _ & _).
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
End Qz1e03.

Module Qz1e04.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.

Import Qz1df0 Qz1df7.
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
End Qz1e04.

Module Qz1e05.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.
Import Qz434 Qz5e2 Qz1d Qz43a Qz436 Qz22 Qz435 Qz400 Qz5dc Qz78e.
Import Qz466 Qz1233 Qz195d Qz51 Qz45b Qz45f Qz1e03 Qz1e04 Qz1df0 Qz1df1 Qz93f Qz2b8.

Definition recovery_leaf (q:prog 64):=neutral_statement q || match q with StoreByte _ _=>true|_=>false end.
Definition recovery_pending f:=bool_decide(f=strlit "secp256k1_recover") ||
bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||
bool_decide(f=strlit "rlp_encode_list_header")) || bool_decide(f=strlit "rlp_encode_bytes").
Example recovery_control_checked:invariant_check recovery_leaf (fun _=>true) recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_older_cells {F}(start en:state 64 F) cell:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->
(forall q f xs u b ls rt out t,recovery_pending f=true ->lreach recovery_body en q u ->
calls_here q f xs ->Qz7e.entry_call u f xs b ls rt ->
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
+ exact(ProofBatch0063.Qz1233.neutral_statement_sound _ _ P Move C q N).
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
(Qz2b8.checked_callee _ _ _ _ _ _ Cu Enter) _ v Ev (N.le_0_l _)).
split;[intros a val st dst vv R _;exact(Ws _ _ _ _ _ R)|intros a val st dst R _;exact(Bs _ _ _ _ R)]. }
destruct Mark as[[[Rest|Hash]|Copy]|Read].
+ exact(Pending _ _ _ _ _ _ _ _ _ Rest Lex Here Enter Ev Good).
+ apply bool_decide_spec in Hash;subst f;exact(recovery_hash_older_word _ _ _ _ _ _ _ _ _ _ _ M Base Root Floor Above Lex Here Enter Ev Good).
+ apply bool_decide_spec in Copy;subst f;apply Cell;exact(recovery_copy_older_word _ _ _ _ _ _ _ _ C Floor Lex Here Enter).
+ apply Cell;exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) recovery_body en cell C ltac:(intros;discriminate)
12 q u f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Enter).
Qed.
End Qz1e05.

Module Qz1e06.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.

Import Qz1df0 Qz1df7.
Import alist.
Import Qz1e04 Qz17ee Qz482 Qz484 Qz45b Qza4 Qz1e02.
Definition header_site_form (p:prog 64):=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "rlp_encode_list_header"))|_=>true end.
Example header_site_forms:forallb header_site_form(subs recovery_body)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_header_older_word {F}(en u t:state 64 F) q xs b ls rt out cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en q u ->calls_here q(strlit "rlp_encode_list_header")xs ->
Qz7e.entry_call u(strlit "rlp_encode_list_header")xs b ls rt ->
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
destruct(Qz16b1.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst & n & -> & -> & ->).
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "start");Var Local(strlit "payload")]])in I.
destruct I as[<-|[]];cbn[OPT_MMAP eval]in Av;rewrite Start in Av;destruct(FLOOKUP _ _)in Av;[injection Av as <- _|discriminate Av].
lazymatch type of Run with evaluate(_,?s)=_=>destruct(list_header_output_range s t ptr n rv Cu
ltac:(param_word)ltac:(param_word) ltac:(pose proof(w2n_lt heap_limit);lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);left;lia.
Qed.
End Qz1e06.

Module Qz1e07.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.

Import Qz1df0 Qz1df7.
Import alist.
Import Qz1e04 Qz17ee Qz482 Qz484 Qz45b Qza4 Qz1e02.
Import Qz1dfa Qz3b0 Qz3ab Qz1c7b Qz1250 Qz3b6 Qz1dfe.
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
Qz7e.entry_call u(strlit "rlp_encode_bytes")xs b ls rt ->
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
destruct(Qz1c7b.entry3 u _ _ _ _ _ _ vs b ls rt Cu Fn Av Enter)as(dst & src & n & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed & _ & Len);cbn[eval]in Len,Ed;rewrite Pc in Ed;injection Ed as <-;injection Len as <-.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(short_bytes_output s t p (n2w 20) rv Cu ltac:(param_word)ltac:(param_word)
ltac:(change(20<=55);lia) ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);left;lia.
Qed.
End Qz1e07.

Module Qz1e08.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.

Import Qz1df0 Qz1df7.
Import alist.
Import Qz1e04 Qz17ee Qz482 Qz484 Qz45b Qza4 Qz1e02.
Import Qz3b0 Qz3ab Qz1c7b Qz1250 Qz3b6 Qz1dfe.
Import Qz1e07 Qz1df8 Qz1dfa Qz1df9 Qz3ac.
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
Qz7e.entry_call u(strlit "rlp_encode_word")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(lreach_code _ _ _ _ C Lex)as Cu;pose proof Enter as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(evm_safe_callee_sound 6 (strlit "rlp_encode_word") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One)))by(vm_compute;reflexivity).
destruct(Qz16b1.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst & w & -> & -> & ->).
destruct(recovery_nonce_interval en u _ _ _ _ _ C Floor Lex Here Av)as(Lo & Hi).
lazymatch type of Run with evaluate(_,?s)=_=>destruct(rlp_word_output_range s t dst w rv Cu ltac:(param_word)ltac:(param_word)
ltac:(change scratchStart with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia) Run)as(k & _ & _ & _ & Cells)end.
apply(Cells cell);now left.
Qed.
End Qz1e08.

Module Qz1e09.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.

Import Qz1df0 Qz1df7.
Import alist.
Import Qz1e04 Qz17ee Qz482 Qz484 Qz45b Qza4 Qz1e02.
Import Qz1dfa Qz3b0 Qz3ab Qz1c7b Qz1250 Qz3b6 Qz1dfe.
Import list.
Import Qz10c9 Qz39b Qz3b0 Qz3af Qz3ac Qz2a0 Qz2f9 Qzd7.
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
pose proof(fun H=>Qz2a0.returning_sequence _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5 & Rel & Ret).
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
End Qz1e09.

Module Qz1e0a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.

Import Qz1df0 Qz1df7.
Import alist.
Import Qz1e04 Qz17ee Qz482 Qz484 Qz45b Qza4 Qz1e02.
Import Qz1dfa Qz3b0 Qz3ab Qz1c7b Qz1250 Qz3b6 Qz1dfe.
Import list.
Import Qz10c9 Qz39b Qz3b0 Qz3af Qz3ac Qz2a0 Qz2f9 Qzd7.
Import Qz1e09 Qz1dff Qz1df0.
Theorem recovery_scalar_older_word {F}(e u t:state 64 F) q args b ls rt out cell:
code e=guest_table ->allocated_through (w2n cell+8)(globals e) ->
lreach recovery_body e q u ->calls_here q(strlit "rlp_put_u256")args ->
Qz7e.entry_call u(strlit "rlp_put_u256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros Ce Floor R Here Entry Run Flow;pose proof(lreach_code _ _ _ _ Ce R)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Entry as(vs & _ & Look & _);rewrite Cu in Look;exfalso.
exact(evm_safe_callee_sound 9 (strlit "rlp_put_u256") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock u)) t err Cu Run). }
unfold recovery_body in R.
pose proof(Qz100d.lr0(function_body guestFn_recover_authority)e)as P.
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
End Qz1e0a.

Module Qz1e0b.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Definition before_digit_output_calls(f:funname):=before_database_calls f ||bool_decide(f=strlit "u256_ws_init").
Definition written_workspace_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "written" /\ f=strlit "htab_new")|_=>false end.
Example written_workspace_exclusion:
forallb(excluded_entry written_workspace_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_floor_writers:forallb(excluded_entry written_workspace_mark Qz43b.writer_family)(functions guestAst)=true.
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
written_workspace_mark p=true ->reached Qz1d.entry_call s p u ->
exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)workspace_key=Some(ValWord ws)) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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
End Qz1e0b.

Module Qz1e0c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1df1 Qz1e05 Qz1e06 Qz1e07 Qz1e08 Qz1e0a Qz45b Qz117c Qz436 Qz435 Qz78e Qz5dc Qz5e2 Qz5d9 Qz5dd Qz40a Qzee6 Qz1c93.

Import Qz5ea Qz5eb Qz1e0b.
Definition written_binding:=DecCall(strlit "written") One(strlit "htab_new")authorization_table_args written_tail.
Theorem written_allocation_origin {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists pre,reached Qz1d.entry_call start written_binding pre /\heap_ptr_at pre written /\reached written_binding pre after_set_for gate.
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
End Qz1e0c.

Module Qz1e0d.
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
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz433 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz9e3 Qz630 Qz3a5 Qz19d.
Import Qzaea Qz9e2 Qz99a Qz99b Qz46b Qzfdc Qz634 Qz6b7 Qzfd7 Qz5d9 Qz5db Qz62f Qz60f Qz34b Qz2f7 Qz5f9 Qz436 Qz5f Qz29d Qzc81 Qz4b Qz17 Qz19b Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz72 Qz1a3.
Local Opaque guestAst.
Import Qz1e0c Qz1e0b.
Theorem written_nibble_workspace {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start written_binding u ->heap_ptr_at u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached written_binding u p st ->
FLOOKUP(globals st)nibble_key=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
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
End Qz1e0d.

Module Qz1e0e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1df1 Qz1e05 Qz1e06 Qz1e07 Qz1e08 Qz1e0a Qz45b Qz117c Qz436 Qz435 Qz78e Qz5dc Qz5e2 Qz5d9 Qz5dd Qz40a Qzee6 Qz1c93.

Import Qz5ea Qz5eb Qz1e0b Qz1e0c.
Theorem written_workspace_for_gate {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists ws,w2n ws+640<=w2n written /\forall p u,reached after_set_for gate p u ->FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros M Base Root Zero Path W.
destruct(written_allocation_origin start en gate written M Base Root Path W)as(pre & At & Ptr & Rest).
destruct(authorization_digit_workspace start pre written_binding M Base Zero eq_refl At)as(ws & Keep & top & H & Bound).
change(heap_ptr_at pre top)in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists ws;split;[exact(proj1 Bound)|intros p u R;exact(Keep p u(reached_trans _ _ _ _ _ _ Rest R))].
Qed.
End Qz1e0e.

Module Qz1e0f.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812 Qz46.
Import Qz1c93 Qz1df0 Qz180b Qz180c.
Theorem authorization_decompression_output {F}(start s u:state 64 F) low:code start=guest_table ->
reached Qz1d.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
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
reached Qz1d.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
reached recovery_body s(point_use_site k)u ->exists b,has_word u(point_key k)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(reached_allocated_slot recovery_body (point_use_route k)(point_use_mark k)(point_alloc_mark k)(point_key k)
96(point_alloc_tail k)(point_use_site k)start s u low U ltac:(destruct k;vm_compute;reflexivity) Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.

Theorem authorization_point_entry {F}wide(start s u:state 64 F)low:code start=guest_table ->
reached Qz1d.entry_call start recovery_body s ->pointer_property(above_floor low)s ->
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
End Qz1e0f.

Module Qz1e10.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812 Qz46.
Import Qz1c93 Qz180b Qz180c.
Import Qz101c Qz4c1 Qz1bcb Qze7a Qz1813 Qz1df0 Qz1250 Qz1247 Qz100d Qz93e.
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
code start=guest_table ->reached Qz1d.entry_call start curve_recovery e ->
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
End Qz1e10.

Module Qz1e11.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812 Qz46.
Import Qz1c93 Qz1df0 Qz180b Qz180c.
Import Qz40a Qz1e0f Qz1e10 Qz1813 Qz16d7 Qz16d0 Qz180e Qz5ea Qz5eb Qz5f7 Qz16c7 Qz3ff Qz5e4 Qzee6 Qz1250 Qz101c Qz1918 Qz45b Qz484 Qz482 Qz1247 Qz100d Qz168c Qz1c81.

Theorem recovery_curve_older_word {F}(start en u t:state 64 F) q xs b ls rt out cell ws:
mapped start ->reached Qz1d.entry_call start recovery_body en ->allocated_through (w2n cell+8)(globals en) ->
w2n ws+640<=w2n cell ->(forall p z,reached recovery_body en p z ->FLOOKUP(globals z)workspace_key=Some(ValWord ws)) ->
lreach recovery_body en q u ->calls_here q(strlit "secp256k1_recover")xs ->
Qz7e.entry_call u(strlit "secp256k1_recover")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->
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
End Qz1e11.

Module Qz1e12.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz5ea Qz1e0e Qz1e11 Qz1df1 Qz1e05 Qz1e06 Qz1e07 Qz1e08 Qz1e0a Qz45b Qz117c Qz436 Qz435 Qz78e Qz5dc Qz5e2 Qz5d9 Qz5dd Qz40a Qzee6 Qz1c93.

Import Qz1e0c.

Theorem written_above_sponge {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->w2n sponge_frontier<=w2n written.
Proof.
intros M Base Root Path W.
destruct(written_allocation_origin start en gate written M Base Root Path W)as(pre & At & Ptr & _).
destruct(proj1(authorization_runtime_layout start pre written_binding M Base eq_refl At))as(top & H & Bound).
change(heap_ptr_at pre top)in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H as <-.
Qed.

Theorem recovery_cells_at_gate {F}(start en gate:state 64 F)site xs written second:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body en ->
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
End Qz1e12.

Module Qz1e13.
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
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz3a5 Qz1 Qza4 Qz39b Qz638.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Import Qz10a3 Qz1e0d Qz1e0c Qz1d92 Qze7e Qz866 Qz8c Qz65a Qzfdf Qz659 Qz45b.
Lemma witness_nibble_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached query en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy receipt_family_member (proj1 Qz10a3.lookup_nibble_arguments)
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

Import Qz1da3 Qz1df1 Qz1e12 Qz5db Qz5d9 Qz7 Qz436 Qz435 Qz1da7 Qz1da6 Qz1c93 Qz100d Qz6c4 Qz1dac.
Definition witness_decoder {F}(en:state 64 F)cell:=
returning_frame_calls witness_optional en (fun v=>holds(word_points_to cell(memory en cell))(memory v))
(fun f=>bool_decide(f=strlit "decode_account_from_leaf")).

Theorem initialized_witness_word {F}(start parent gate en t:state 64 F)written cell out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body parent ->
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
all:first[exact(N.le_refl _)|pose proof(written_above_sponge _ _ _ _ M Base Root Prefix W);lia|intros v P;exact(proj2(authorization_runtime_layout start v Qz6ca.account_hash M Base eq_refl (reached_trans _ _ _ _ _ _ All P)))].
Qed.
End Qz1e13.

Module Qz1e14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzd0e Qz634 Qz5db Qz5d9 Qz5f9.
Lemma source_sole_parent {F} root mark parent (start wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
mark root=false ->reached Qz1d.entry_call start root wrapper ->code start=guest_table ->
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
allocmark bind=true ->(forallb(excluded_entry allocmark Qz5da.writer_family)(functions guestAst)=true) ->
reached Qz1d.entry_call start root wrapper ->output_tail_floor_check root=true ->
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
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(heap_ptr_at en dst)in Old;unfold heap_ptr_at in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.


Import Qz1d92 Qz10b5 Qzd13 Qz977 Qzd10 Qz97b Qz2f0 Qz65a Qz39b Qzfd8 Qz10b4 Qz10a4 Qz19b Qzfdf Qz2c8.
Theorem witness_decode_destination {F}(start en caller:state 64 F)low:
code start=guest_table ->reached Qz1d.entry_call start witness_optional en ->
pointer_property(above_floor low)en ->reached witness_optional en decode_call caller ->
exists dst,has_word caller(strlit "a")dst /\ low<=w2n dst /\ w2n dst+56<=w2n heap_limit.
Proof.
intros C Source Floor Path;apply(source_fresh_destination witness_optional start en caller low decode_call decode_tail
(strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|assumption|reflexivity|vm_compute;discriminate].
Qed.

Import Qz1e13 Qz5f Qz97e Qz97b Qz977 Qzfd8 Qz31f Qz4b Qz6ca Qz2c8 Qz6c5.
Theorem witness_decoder_from_arenas {F}(start en:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k root_constants ->global_word start k) ->
reached Qz1d.entry_call start witness_optional en ->pointer_property(above_floor(w2n cell+8))en ->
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
End Qz1e14.

Module Qz1e15.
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
Import Qz31f Qz46a Qz99a Qz442 Qz6c0 Qzd0f Qzaea Qz9e3 Qz46 Qz4b8 Qza4 Qz39b Qz638.
Import Qzfdb Qz109e Qzfe2 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5fa Qz1a2.
Import Qz10a3 Qz1e0d Qz1e0c Qz1d92 Qze7e Qz866 Qz8c Qz65a Qzfdf Qz659 Qz45b.
Import Qz1da3 Qz1df1 Qz1e12 Qz7 Qz436 Qz435 Qz1da7 Qz1da6 Qz1c93 Qz100d Qz6c4 Qz1dac.
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Import Qzd0e Qz634 Qz5db Qz5d9 Qz5f9.
Import alignment.
Import Qz31f Qzd0f Qz6c5 Qzfd9 Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz46 Qz46a Qz39b Qz638.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8.
Import Qzc7e Qz10c0 Qz10a2 Qz10b5 Qz10a3 Qz10eb.
Import Qz1e13 Qz1da3.
Import Qz6ca.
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
End Qz1e15.

Module Qz1e16.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2b8 Qz5 Qz7e Qz19d Qz1a3 Qz31c Qz43e Qz440 Qz6da Qz4ac Qz2f6 Qz38f Qz2f4 Qz43b Qz441 Qz31f Qz444.
Import Qz6db Qz9b7 Qz6d1 Qz6d8 Qz9e0 Qz51.
Import Qz1da2 Qz18e6.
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
code start=guest_table ->reached Qz1d.entry_call start depth_prepare depth ->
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
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Import Qzd0e Qz634 Qz5db Qz5d9 Qz5f9.
Import alignment.
Import extra.
Import Qz31f Qzd0f Qz6c5 Qzfd9 Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz46 Qz46a Qz39b Qz638.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8.
Import Qzc7e Qz10c0 Qz10a2 Qz10b5 Qz10a3 Qz10eb.
Import Qz1da3 Qz6ca.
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

Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Import Qzd0e Qz9b7 Qz634 Qz4ce Qz5db Qz5d9 Qz5f9.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz8c Qz249.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz431 Qz434 Qz432 Qz1d Qz22 Qz437.

Import Qz43b.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import Qz2f5 Qz319.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import Qz5e2 Qz6c5 Qz46a.
Import Qz6ca Qz6a3 Qz6a2 Qz3fa Qz3fc Qz39b Qz7 Qz484 Qz481 Qz482 Qz45b.
Import list.
Import Qz6cb Qzd0e Qz1a2 Qzdb.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz1d Qz1a3 Qz17 Qz4b8 Qz3a5 Qz1 Qza4 Qz39b Qz638.
Import Qz4b Qzd10 Qz2f0 Qz975 Qz60f Qz5f2 Qz977 Qz97e Qz63b Qz6c5.
Import Qz6de Qzd13 Qz5e9 Qz461 Qz6cc Qz4d6 Qz2a3 Qz22 Qzd14 Qz4c6 Qz5f Qz46 Qz162 Qz437.
Import SourceSemantics.
Import Qz6ba Qz322 Qz5f Qz45b Qz1a3 Qz4c9 Qz6cf Qz484.

Import Qz634 Qz5f9 Qz62f Qz63b.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz46.
Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz186 Qz562.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz974.
Import Qz4d2 Qz4be Qz9b6 Qz889.
Import Qz4b3 Qz52 Qz464 Qz6cc Qz2b7 Qz466 Qz461 Qz31f Qz19d Qz51 Qz2b8 Qz4c1.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b6.
Import Qz6bf Qz4c8.
Import Qz1a2 Qzdb Qz5da Qz6b7 Qz2a3 Qzd0c Qzafd Qz9e2 Qz99a Qz9e3 Qzaea Qz6c0 Qz2ff Qz5e9 Qz6b8 Qz4d1.
Import Qz60f.
Import Qz9b7 Qz9c3 Qz9b8 Qz2f5.
Import Base.
Import Qzea5 Qz12ff Qz12f9 Qzc31 Qz9ae Qz9e3 Qz9b7 Qzc77 Qz31c Qz60f Qz40a Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz436 Qz891 Qzc61 Qzea7.
Import Qz6ca.
Import ffi.
Import Qz2c2 Qz2bf Qz2bb.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50.
Import Qz2f1 Qz2f3.
Import Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import Qz4c6 Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc.
Import Qz6cd Qz973 Qz972 Qz974 Qz97f Qz19b Qz1c8 Qz97b Qz97e Qz983 Qz6de Qz97c.
Import Qz9e3 Qzd19 Qzd0d Qz9b7 Qz6cb Qz39b.
Import Qz5f2 Qzb19 Qz191 Qz975 Qzd15 Qz2f4.
Import words alignment.
Import Qz5 Qz4b Qz63 Qz17 Qz7e Qz1d Qz1a3 Qz46b Qz5e2 Qz6c5 Qz46a Qz2f4 Qz31e Qz5e3 Qz31f Qz316 Qz43d Qz162 Qz19d Qz2b7 Qz31a.
Import Qz3 Qz46c Qz1 Qz43b Qz43c.
Import Qz18d0 Qz13b9 Qz975.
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

Import Qz1d92 Qz10b5 Qzd13 Qzd10 Qz2f0 Qz65a Qz10b4 Qz10a4 Qz19b Qzfdf.
Import Qz1e13 Qz977 Qzfd8 Qz6ca Qz2c8.
Import Qz975 Qz9b7 Qz2f5 Qz97b Qz6c5 Qz437 Qz22 Qz39b Qz17 Qz6cc Qz9e3 Qz60f Qz13b9 Qz19d Qz63b Qz31f Qz7e Qz1a3 Qz5 Qz162 Qz45b Qz1d Qz1a2 Qzd0d Qzd17 Qz13ba Qz4b Qzd19.
Import Qz1e14 Qz13bb Qz97c Qz983 Qz97e Qz5f.

(* Decoder frame for a cell at or above the read's entry scratch pointer (no output floor needed). *)
Theorem witness_decoder_high {F}(start en:state 64 F)cell(sp:word 64):
mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k root_constants ->global_word start k) ->
reached Qz1d.entry_call start witness_optional en ->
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

Import Qz1e15.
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
End Qz1e16.

Module Qz1e17.
Import Qz2b2 Qz2c8 Qz469 Qzdb Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qzd8e Qz15ac Qz15ad Qzd8a Qz322 Qz191 Qz38f Qzd95 Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz22 Qz1 Qz162 Qz4b Qz60f Qz2f0 Qze5 Qz390 Qz2a3 Qz73e Qzdf8 Qz1c8 Qz2ff Qzec9 Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition startup_geometry {F}(en:state 64 F) child :=
active_child en child /\frame_record child /\empty_word en /\
exists rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.

Definition snapshot_cells {F}(s t:state 64 F):=globals t=globals s /\forall rec,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a.
Theorem registered_prepared_driver input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prepared s ->lower<=clock t ->active_child s child ->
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
- exact(Qzdf8.reached_byte_order _ _ _ _ Visit).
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
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call _ en(strlit "evm_empty") D RootEn ltac:(cbn;auto))as Empty.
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
End Qz1e17.

Module Qz1e18.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Open Scope N_scope.

Lemma returning_transaction_strict_clock {F}(en t:state 64 F)rv:
evaluate(tx_body,en)=(Some(panSem.Return rv),t) ->clock t<clock en.
Proof.
intros Run;change tx_body with (Seq Qz996.fresh_tx_call (transaction_after_fresh false))in Run.
destruct(returning_sequence Qz996.fresh_tx_call (transaction_after_fresh false) en t rv eq_refl Run)as(mid & Fresh & Rest).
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
End Qz1e18.

Module Qz1e19.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz19d Qz7e Qz50 Qz1a3 Qz17 Qz4b9 Qz9df Qz9e0 Qz19b Qz2a3 Qz1573 Qz18be Qz18a9 Qzf0b Qz1757 Qz1552 Qzd6b Qzd68 Qzd62 Qz1822 Qz162 Qz1793 Qz18a3 Qzdb Qz2ff Qz46 Qzde9 Qz1599 Qz4b Qz60f Qz1e18 Qz22 Qz3 Qz5 Qz1.
Import Qz6b0 Qz9fd Qzd66 Qzd6c Qzdea Qze89 Qz18a4.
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1d.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,heap_ptr_at en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,reached process_body en process_child_tail after ->table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1d.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,heap_ptr_at en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,table_heap_frame en after hp hp ->
(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1d.entry_call start process_child_tail after ->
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
End Qz1e19.

Module Qz1e1a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz7e Qz191 Qz4d0 Qz47b Qz5 Qz3 Qz38f Qz2a3 Qz17 Qz9e1 Qz9e0 Qz9df Qz51 Qz1d Qz19d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz49 Qz1a3 Qzc2c Qz1775 Qze7c.
Lemma decl_return_read_exit {F} root (start:state 64 F) key sh e q (s t:state 64 F) v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\state_frame t=state_frame u.
Proof.
intros At E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & X & B & Exit).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At E)as(y & z & Y & R & Call & _).
rewrite X in Y;injection Y as <-;rewrite B in Call;injection Call as <-.
exists x,u;split;[exact X|split;[exact R|split;[exact B|rewrite Exit;reflexivity]]].
Qed.
End Qz1e1a.

Module Qz1e1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz7e Qz191 Qz4d0 Qz47b Qz5 Qz3 Qz38f Qz2a3 Qz17 Qz9e1 Qz9e0 Qz9df Qz51 Qz1d Qz19d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz49 Qz1a3 Qzc2c Qz1775.
Import Qz1e1a Qze01 Qzf3e Qzebd Qzf3d Qze7c Qz2e4 Qz4ab Qzd89 Qz390 Qz2a5 Qz2a0 Qzf3c Qzdb Qzf3b Qzdc9 Qz9e0 Qz17 Qz2b7 Qz2ff.
Import Qz196 Qz1 Qz9f7 Qz162 Qz4b Qzd8a Qz7f Qz9fd Qz1445 Qz1453 Qz67b Qz46.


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
assert(Enter:Qz7e.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End Qz1e1b.

Module Qz1e1c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz7e Qz191 Qz4d0 Qz47b Qz5 Qz3 Qz38f Qz2a3 Qz17 Qz9e1 Qz9e0 Qz9df Qz51 Qz1d Qz19d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz49 Qz1a3 Qzc2c Qz1775.
Import Qz1e1a Qze01 Qzf3e Qzebd Qzf3d Qze7c Qz2e4 Qz4ab Qzd89 Qz390 Qz2a5 Qz2a0 Qzf3c Qzdb Qzf3b Qzdc9 Qz9e0 Qz17 Qz2b7 Qz2ff.
Import Qz196 Qz1 Qz9f7 Qz162 Qz4b Qzd8a Qz7f Qz9fd Qz1445 Qz1453 Qz67b Qz46.
Import Qz384 Qzebc Qz4b9 Qze7d Qze7a.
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
Import Qz1e1b.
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
End Qz1e1c.

Module Qz1e1d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qze5 Qz17 Qz5 Qz3 Qz1 Qzdb Qzd8c Qz46 Qz2d9 Qz2da Qz4ab Qz2b2 Qz2ed Qz162 Qz39b Qz2ff Qz1b3c Qz1ce3 Qz2a5 Qz2f5 Qz1c1 Qz2e4 Qzd8a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd8e Qz50 Qz94f Qzed0 Qz2ef Qzef9 Qz2df Qz51.
Import Qz1ce4 Qz1aea.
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
End Qz1e1d.

Module Qz1e1e.
Import Qzed0.
Import Qz1965.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a4 Qz18a9 Qzf0b Qz1e17 Qze01 Qz1e19 Qz18be Qzd6b Qzd68 Qzd62 Qz1822 Qz1599 Qz67b Qz9e0 Qz9df Qze89 Qzde9 Qz162 Qzdb Qz46 Qz4b Qze7d Qzebc Qz390 Qze7a Qze7c Qzd8e Qzd8a Qz322 Qz191 Qz38f Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz4b9 Qz1 Qz22 Qz60f Qzdf8 Qz1c8 Qz1e18 ProtectedGlobal Qz2f5 Qz2a5.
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

Import Qz1e1c.
Import Qz437 Qz1ce6 Qz1ce5 Qzef9 Qzedb Qz1911.
Import Qz1e1d Qz1aea.
Theorem registered_child_return_with_link (track:Prop)(Q:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1d.entry_call start process_child_tail after ->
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
+ exact(MoveQ after post Init Same (reached_domain _ _ _ _ At)(Qzdf8.reached_byte_order _ _ _ _ At) InitQ).
+ exact(Move after post Ma Same (reached_domain _ _ _ _ At)(Qzdf8.reached_byte_order _ _ _ _ At) Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qzdf8.reached_byte_order _ _ _ _ Depth)as Byte.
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
rewrite Bf,Byte;exact(Qzdf8.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(Move finish post (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qzdf8.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.

Theorem registered_child_return_with_reservoir input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1d.entry_call start process_child_tail after ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall after last frame msg tx log buf dir floor fence first packet stop (base:word 64->N->Prop)(watch:word 64->Prop),
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1d.entry_call start process_child_tail after ->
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
End Qz1e1e.

Module Qz1e1f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1817 Qz14e7 Qz1550 Qz14e9 Qz154e Qz14be Qzd62 Qz14f3 Qz1759 Qz14f1 Qz14d5 Qz175c Qz1a23 Qz18b3 Qz18b2 Qz174e Qz1553 Qzd6c Qzd6b Qzf0b Qz9fd Qzdea Qz1757 Qzd66 Qz162 Qz7e Qz1 Qz17 Qz2ff Qz14f2 Qzd5f Qz9f7 Qz13e7 Qz9ec Qzd6a Qz1551 Qz4b Qz67b Qzdb Qzc30 Qz14ef Qzd78 Qz1852 Qzc2d Qz843 Qz1750.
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

Import Qz1550 Qz151b Qz1552.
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

Import Qz189b Qz14f7 Qz436 Qzde9 Qz46.
Import Qz18b4.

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
End Qz1e1f.

Module Qz1e20.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzde9 Qzdb Qz46.
Open Scope N_scope.

Import Qz1852 Qzd6c Qz9fd Qz9fa Qz9f7 Qz67b Qz162 Qzd6b Qzd66 Qz6af Qz4b.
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
End Qz1e20.

Module Qz1e21.
Import Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz19d Qz7e Qz50 Qz1a3 Qz17 Qz4b9 Qz9df Qz9e0 Qz19b Qz2a3 Qz1573 Qz18be Qz18a9 Qzf0b Qz1757 Qz1552 Qzd6b Qzd68 Qzd62 Qz1822 Qz162 Qz1793 Qz18a3 Qzdb Qz2ff Qz46 Qzde9 Qz1599 Qz4b Qz60f Qz1e18 Qz22 Qz3 Qz5 Qz1.
Import Qz1e1f Qz175c Qz18b4 Qz1852 Qz1e19 Qz13e7 Qz5f Qz6b0 Qz9fd Qzd66 Qzd6c Qzdea Qze89 Qz18a4.
Import Qz18c6.
Import Qz1e20.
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
reached Qz1d.entry_call start process_child_tail after ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz1e21.

Module Qz1e22.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qz18b7 Qz175c Qz18b4 Qze01 Qzd6c Qz1757 Qz18a4 Qz18a9 Qzf0b Qz1e17 Qz1e19 Qz18be Qzd6b Qzd68 Qzd62 Qz1822 Qz1599 Qz67b Qz9e0 Qz9df Qze89 Qzde9 Qz162 Qzdb Qz46 Qz4b Qze7d Qzebc Qz390 Qze7a Qze7c Qzd8e Qzd8a Qz322 Qz191 Qz38f Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz4b9 Qz1 Qz22 Qz60f Qzdf8 Qz1c8 Qz1e18 ProtectedGlobal Qz2f5 Qz2a5.
Import Qz18c6.
Import Qz1e20.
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
reached Qz1d.entry_call start process_child_tail after ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
(f_equal fst Eq)(f_equal snd Eq)(reached_domain _ _ _ _ Depth)(Qzdf8.reached_byte_order _ _ _ _ Depth) Slab Scan)as Sd.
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
End Qz1e22.

Module Qz1e23.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.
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
End Qz1e23.

Module Qz1e24.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18b6 Qz18b5 Qzd78.
Import Qz18cc Qz1e23 Qz18ac Qzefd.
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
End Qz1e24.

Module Qz1e25.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz66d Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz18ea Qz1e24 Qz18bb Qz18be Qz1599 Qz18b4.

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
End Qz1e25.

Module Qz1e26.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz17 Qz1 Qz2ff Qz3 Qz5 Qz18be Qz18bb Qz175c Qz18b4 Qzf0b Qzd6b Qz67b Qz162 Qzd68 Qzd62 Qz46 Qzdb Qz1822 Qz945 Qz12c7 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qz973 Qz6b0 Qz9fd Qz1e25 Qz972 Qz66d Qzd64 Qz889 Qz6b5 Qz6b3 Qzd66 Qz183 Qz992 Qz7f Qz6b7 Qz2f5.
Import Qz18ec Qz1a14 Qz67e Qz18ac Qzd63 Qz1599.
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
Qz7e.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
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
Qz7e.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan M Cases (key & Named & Lo & Hi) En Eval Flow Gr.
refine(owned_dispatch_address_set x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ M Cases _ En Eval Flow Gr).
- intros b len [I|I];[left;now left|now right].
- exists key;split;[exact Named|apply(low_address_query bs key owns);try assumption].
left;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
Qed.
End Qz1e26.

Module Qz1e27.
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
Import Qz1d Qz7e Qz19d Qz17 Qz31f Qz7f Qz2ff Qz3 Qz5 Qz8c Qz944 Qz45b Qz45f Qz9b4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz972 Qz18c5 Qzcfd Qzcfe Qz993 Qz46c Qz5f2 Qz9d9 Qze6e Qz1a3 Qz1 Qz1a2 Qz2f5 ProtectedGlobal Qz2a5 Qz159.
Import Qz431 Qz34b Qz196 Qzd88 Qz3a5 Qz152 Qz18c6 Qz4c6 Qzdd4 Qzdd3 Qz9ba Qzce9 Qz4c0 Qz2f4 Qz4c5 Qz3e Qz4bf Qz46 Qz4d Qzdb Qz468 Qzdd2 Qzd8a.
Import Qz18c7 Qz18c8 Qz1e26.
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
Qz7e.entry_call u f args body ls rt ->
reached body (set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=Qz972.transaction_reads \/tab=block_reads) ->dispatch_low_address a bs.
Proof.
intros C Ev D Link Cells Visit Here Primary En It Cases.
destruct(dispatch_recipient_call_key en u ev msg bs q f args C Ev D Link Cells Visit Here Primary)as(ptr & Named & Lo & Hi).
destruct(recipient_call_shape q f args Primary Here)as(Name & ->).
pose proof(path_code _ _ C _ _ Visit)as Cu.
destruct(passed_read_key u f body ls rt ptr (strlit "recipient")Cu Named Name En)as(Check & Bind).
exists ptr;split;[|unfold sourceBase in Lo;lia].
apply(read_key_at_site body (set_locals ls(dec_clock u))ptr Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
Qed.
End Qz1e27.

Module Qz1e28.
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
Import Qz1d Qz7e Qz19d Qz17 Qz31f Qz7f Qz2ff Qz3 Qz5 Qz8c Qz944 Qz45b Qz45f Qz9b4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz972 Qz18c5 Qzcfd Qzcfe Qz993 Qz46c Qz5f2 Qz9d9 Qze6e Qz1a3 Qz1 Qz1a2 Qz2f5 ProtectedGlobal Qz2a5 Qz159.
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
code start=guest_table ->reached Qz1d.entry_call start mark s ->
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
End Qz1e28.

Module Qz1e29.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qz973 Qz6b0 Qz9fd Qz1e25 Qz1e28 Qz972 Qz18c5 Qz66d Qzd64 Qz889 Qz6b5 Qz6b3 Qzd66 Qz183 Qz992 Qz7f Qz6b7 Qz2f5.
Local Abbreviation row:=(Build_record_table 40 52 56 8).

Theorem owned_dispatch_code_set {F}(start x z:state 64 F) body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
mapped start ->reached Qz1d.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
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
mapped start ->reached Qz1d.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan.
apply(owned_dispatch_code_set start x z body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len [I|I];[left;now left|now right].
Qed.
End Qz1e29.

Module Qz1e2a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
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
Qz7e.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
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
Qz7e.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns scan.
apply(owned_storage_key_scan x z args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len [I|I];[left;now left|now right].
Qed.
End Qz1e2a.

Module Qz1e2b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz45b Qz5f Qz2ac Qz4ff Qz6cf Qz484 Qz482 Qz481 Qz63 Qz7e Qz17 Qz466 Qzf0b Qz18be Qz1599 Qz67b Qz18b7 Qz175c Qz18b4 Qz4b Qz162 Qzc2d Qzc30 Qz46 Qz1 Qz2b7 Qz2ff Qz22 Qz5 Qz3 Qz6cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma bitmap_registered_frame {F}(x z:state 64 F) args body ls rt r:
mapped x ->guest_arenas x ->Qz7e.entry_call x(strlit "compute_jumpdests")args body ls rt ->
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
mapped x ->guest_arenas x ->Qz7e.entry_call x(strlit "compute_jumpdests")args body ls rt ->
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
End Qz1e2b.

Module Qz1e2c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45b Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz31f Qz12c7 Qz352 Qz2b7 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qz18b7 Qz175c Qz18b4 Qze01 Qzd6c Qz1757 Qz18a4 Qz18a9 Qzf0b Qz1e17 Qz1e19 Qz18be Qzd6b Qzd68 Qzd62 Qz1822 Qz1599 Qz67b Qz9e0 Qz9df Qze89 Qzde9 Qz162 Qzdb Qz46 Qz4b Qze7d Qzebc Qz390 Qze7a Qze7c Qzd8e Qzd8a Qz322 Qz191 Qz38f Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz4b9 Qz1 Qz22 Qz60f Qzdf8 Qz1c8 Qz1e18 ProtectedGlobal Qz2f5 Qz2a5.
Import Qz18c6.
Import Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section RegisteredTail.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).









End RegisteredTail.
End Qz1e2c.

Module Qz1e2d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45b Qz4b5 Qz6c3 Qz31f Qz352 Qz2b7 Qz4ab Qz2e4 Qz437 Qz9e0 Qz46 Qzdb Qz38f Qz322 Qz191 Qz1a3 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz4b9 Qz1 Qz22 Qz60f Qz1c8 Qz2a5.
Import Qz51 Qz50 Qz2a3 Qz1139 Qz4ae Qz6de Qz6c9 Qz6c2 Qz6d8 Qz6d1 Qz468.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzdcc Qzeaf Qz6c1 Qz4b3 Qz464 Qz52.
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
End Qz1e2d.

Module Qz1e2e.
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
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Local Opaque guest_table guestAst evaluate.
Import Qz18ca Qz4c0 Qz2f4 Qz5e6 Qz4c6 Qz17c7 Qz45b Qz944 Qz19d Qz1a3.
Open Scope N_scope.

Import Qz3e Qz4bf Qz431.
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
inversion Step;subst;match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Check)as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ Cu Safe More);congruence.
- destruct Check as((Allowed & D) & Ok);inversion Step;subst.
+ match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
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
Qz7e.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->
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

Import Qz2ff.
Theorem copied_warm_preserves {F}(mid u y:state 64 F) q key frame p ls rt o lower
(P:state 64 F->Prop)(saved:word 64->Prop):
code mid=guest_table ->has_word mid(strlit "daddr")key ->reached dispatch_copy_rest mid q u ->copied_warm_call q=true ->
Qz7e.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->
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
End Qz1e2e.

Module Qz1e2f.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz18ca Qz1e2e Qz4c6 Qz431 Qz2f4 Qz4c0 Qz4bf Qz1a2 Qze82 Qz1a6 Qz50 Qz31f.
Import Qze83.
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
- match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & Look & _)end.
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

Import Qz1e20 Qze5 Qz46 Qzdb.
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
End Qz1e2f.

Module Qz1e30.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzde9 Qzdb Qz46.
Open Scope N_scope.

Import Qz1852 Qzd6c Qz9fd Qz9fa Qz9f7 Qz67b Qz162 Qzd6b Qzd66 Qz6af Qz4b.
Import Qzf0b Qzdea Qz1e20 Qz1e2f Qza4.
Import Qze5.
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
End Qz1e30.

Module Qz1e31.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz19d Qz3e Qz2f4 Qz431 Qz4bf.
Import Qz465 Qz461 Qzeae Qz466 Qz51 Qz31f Qz19b.
Import Qz18c4.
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
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Effect) & Rest);inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(excluded_reach mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End Qz1e31.

Module Qz1e32.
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
Import Qz1d Qz7e Qz19d Qz17 Qz31f Qz7f Qz2ff Qz3 Qz5 Qz8c Qz944 Qz45b Qz45f Qz9b4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz972 Qz18c5 Qzcfd Qzcfe Qz993 Qz46c Qz5f2 Qz9d9 Qze6e Qz1a3 Qz1 Qz1a2 Qz2f5 ProtectedGlobal Qz2a5 Qz159.
Import Qz431 Qz34b Qz196 Qzd88 Qz3a5 Qz152 Qz18c6 Qz4c6 Qzdd4 Qzdd3 Qz9ba Qzce9 Qz4c0 Qz2f4 Qz4c5 Qz3e Qz4bf Qz46 Qz4d Qzdb Qz468 Qzdd2 Qzd8a.
Import Qz18c7.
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
destruct(ProofBatch0054.Qzdd4.past_skipped_branch _ _ _ _ _ _ _ _ Zero Here Tail)as(R1 & _).
exact(excluded_reach creation_read_site dispatch_member (proj1 noncreation_read_exclusion)
noncreation_dispatch_tail s q u C (proj2 noncreation_read_exclusion) R1).
Qed.
End Qz1e32.

Module Qz1e33.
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
Import Qzeb0 Qzeb3 Qz5e6 Qz4c8 Qz4c9 Qz4c6 Qzeaf Qz31f Qz466 Qz461 Qz7e Qz19d Qz2f4 Qz6cc Qz4b3 Qz464 Qz52 Qz2b7 Qz4ab Qz2b8 Qz2f5 Qz352.
Open Scope N_scope.
Import Qz5 Qzdb Qz46 Qze5 Qz1e30 Qz1e2f Qz1e20 Qze89.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import Qz1e31 Qz18c7 Qz1e32.
Definition allocation_query_site q:=creation_read_site q ||recipient_call_mark q.
Definition allocation_prefix_call q f:=dispatch_reader f ||fee_entry f ||allocation_query_site q.
Example allocation_prefix_check:
forallb(excluded_entry dispatch_alloc_mark dispatch_member)(functions guestAst)=true /\
site_prefix_check dispatch_alloc_mark dispatch_member pure_statement allocation_prefix_call dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.




Definition warm_header_address (frame msg tab addr:word 64):=
addr=(frame+n2w 168)%w \/addr=(msg+n2w 152)%w \/addr=(tab+n2w 72)%w.
End Qz1e33.

Module Qz1e34.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c1.
Import Qz6c3 Qz1e33 Qzdd2 Qz320 Qz46b Qz6d2 Qz50.
Lemma authorization_saved_word {F}(en:state 64 F) ev msg addr:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz7e.entry_call s(strlit "set_delegation")args b ls rt ->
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
Qz7e.entry_call s(strlit "set_delegation")args b ls rt ->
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
End Qz1e34.

Module Qz1e35.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45b Qz4b5 Qz6c3 Qz31f Qz352 Qz2b7 Qz4ab Qz2e4 Qz437 Qz9e0 Qz46 Qzdb Qz38f Qz322 Qz191 Qz1a3 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz4b9 Qz1 Qz22 Qz60f Qz1c8 Qz2a5.
Import Qz51 Qz50 Qz2a3 Qz1139 Qz4ae Qz6de Qz6c9 Qz6c2 Qz6d8 Qz6d1 Qz468.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzd8a Qz4c6 Qz18c6 Qz1e34 Qz1e20 Qz1e2f Qz1e33 Qze5.
Definition authorization_header_address ev msg tab a:=
warm_header_address ev msg tab a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w.

Theorem dispatch_seed_from_delegation {F}(en call:state 64 F) ev msg bs tab:
mapped en ->active_child en ev ->handler_frame_cells ev ->frame_record ev ->
gas_cell en ev 112=Word msg ->ordinary_recipient_cells en msg bs ->
gas_cell en ev 168=Word tab ->ordinary_warm_target en msg tab ->
w2n msg+176<=w2n tab ->w2n tab+88<=scratchStart ->
(forall p s args b ls rt r t,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz7e.entry_call s(strlit "set_delegation")args b ls rt ->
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
End Qz1e35.

Module Qz1e36.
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
Import Qz1d Qz7e Qz19d Qz17 Qz31f Qz7f Qz2ff Qz3 Qz5 Qz8c Qz944 Qz45b Qz45f Qz9b4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz972 Qz18c5 Qzcfd Qzcfe Qz993 Qz46c Qz5f2 Qz9d9 Qze6e Qz1a3 Qz1 Qz1a2 Qz2f5 ProtectedGlobal Qz2a5 Qz159.
Import Qz431 Qz34b Qz196 Qzd88 Qz3a5 Qz152 Qz18c6 Qz4c6 Qzdd4 Qzdd3 Qz9ba Qzce9 Qz4c0 Qz2f4 Qz4c5 Qz3e Qz4bf Qz46 Qz4d Qzdb Qz468 Qzdd2 Qzd8a.
Import Qz18c7 Qz18c8 Qz1e26.
Import Qz18ca Qz4c8 Qz4c9.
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
End Qz1e36.

Module Qz1e37.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz461 Qz460 Qz51 Qz7e Qz19d Qz31f Qz5 Qz3.
Import Qz465 Qz387.
Import Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz797.
Import Qz1e31 Qz2f4.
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
End Qz1e37.

Module Qz1e38.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf2e Qzdf8 Qz46 Qzd8a Qz50 Qz1a3 Qz4b Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz18bf Qz18c0 Qz18b7 Qz175c Qz18b4 Qzf0b Qz18be Qz1599 Qz67b Qz4c6 Qz4c8 Qz4c9 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz1853 Qz13e7 Qz390 Qz2a5 Qz162 Qzc2d Qzc30 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Import Qz18ca Qz1e37 Qz1e31 Qz1e33 Qz18c7 Qz1e32 Qzeb3.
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
(_,_) (reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 Mx)Enter)o y Run). }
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
End Qz1e38.

Module Qz1e39.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1 Qz1a2 Qz5e6 Qz18c8 Qz7e Qz19d Qz18c5 Qz972 Qz4c0 Qz2f4 Qz5 Qz3 Qzd68 Qz67e Qzea1 Qz4c6 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz31f Qz18c7 Qz18ca Qz4c9 Qz18c9.
Definition outside_warm_set f:=dispatch_member f &&negb(bool_decide(f=strlit "warm_address")).
Example warm_set_exclusion:forallb(excluded_entry(matches_dispatch_set warm_addresses)outside_warm_set)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_warm_set_caller {F}(x a:state 64 F) f args body ls rt:
code x=guest_table ->dispatch_data_writer f=true ->Qz7e.entry_call x f args body ls rt ->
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
calls_here q f args ->Qz7e.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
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
End Qz1e39.

Module Qz1e3a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.
Import Qz1e33 Qze5 Qz4b.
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
End Qz1e3a.

Module Qz1e3b.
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
Import Qz6ba Qz2f0 Qz437 Qz65a Qza12 Qzc2c Qz2b8 Qz2ff Qz17 Qz22 Qz19d Qz7e Qz31f Qz1d Qz1a3 Qz50 Qz249 Qz5 Qz3.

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
reached Qz1d.entry_call (set_clock k initial)(function_body guestFn_acct_empty)s ->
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
assert(Entry:Qz7e.entry_call s(strlit "acct_new")operands body ls rt).
{ exists vs;split;[exact Args|split;[exact Lookup|eapply returned_bind_has_clock;exact Run]]. }
assert(Root:global_word start(strlit "empty_trie_root")).
{ change(global_word initial(strlit "empty_trie_root")).
eapply(install_word _ guestAst _ initial false);[discriminate|exact Decls|vm_compute;reflexivity]. }
pose proof(account_constructor_writes start s _ _ body ls rt a Map
(Qz437.declaration_base _ _ _ Decls)Root Visit Here Entry Above)as Writes.
pose proof(run_memory_cell body (set_locals ls(dec_clock s))a Code Writes
(body,set_locals ls(dec_clock s))(reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Code Entry)_ _ Make)as Keep.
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
reached Qz1d.entry_call start root scope ->
returning_optional_account_cell_from root scope a ->
reached root scope(function_body guestFn_get_account)s ->
scratchStart<=w2n a ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Decls start Root Optional Visit Above Run.
assert(Code:code start=guest_table).
{ change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial Decls). }
pose proof(path_code Qz1d.entry_call start Code _ _ Root)as ScopeCode.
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
End Qz1e3b.

Module Qz1e3c.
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
Import Qz975 Qz9b7 Qz2f5 Qz97b Qz6c5 Qz437 Qz22 Qz39b Qz983 Qz97e Qz17 Qz6cc Qz9e3 Qz60f Qz13b9 Qz19d Qz63b Qz31f Qz7e Qz1a3 Qz5 Qz162 Qz45b Qz97c Qz1d Qz1a2 Qzd0d Qzd17 Qz13ba Qz4b Qzd19.

Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Import Qz3 Qz1e33 Qz1e3a Qzf0b Qze5 Qz46 Qzdb Qz954 Qz1e3b Qz17e Qz13bb Qz436.

Theorem primary_witness_header input ctxt s0 k en last rv nib frame msg tab bs tx fence first owns sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->
runtime_tables_owning en bs tx msg fence first owns ->gas_cell en msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n frame+168 ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n msg ->w2n sponge_frontier<=w2n msg ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
reached Qz1d.entry_call start(function_body guestFn_acct_empty)en ->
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
End Qz1e3c.

Module Qz1e3d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.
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

Import Qze51 Qze5 Qz4b.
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
End Qz1e3d.

Module Qz1e3e.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz66d Qz1e3d Qz18ae Qz18ac Qz1e33 Qze5.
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
End Qz1e3e.

Module Qz1e3f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qz973 Qz6b0 Qz9fd Qz1e25 Qz1e28 Qz972 Qz18c5 Qz66d Qzd64 Qz889 Qz6b5 Qz6b3 Qzd66 Qz183 Qz992 Qz7f Qz6b7 Qz2f5.
Local Abbreviation row:=(Build_record_table 40 52 56 8).

Import Qz67e Qz1e26 Qz1e29 Qz1e3d Qz1e3e Qz1e33 Qze5.
Theorem code_set_headers {F}(start x z:state 64 F) body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
mapped start ->reached Qz1d.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz7e.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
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
Qz7e.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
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
End Qz1e3f.

Module Qz1e40.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45b Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz31f Qz12c7 Qz352 Qz2b7 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qz18b7 Qz175c Qz18b4 Qze01 Qzd6c Qz1757 Qz18a4 Qz18a9 Qzf0b Qz1e17 Qz1e19 Qz18be Qzd6b Qzd68 Qzd62 Qz1822 Qz1599 Qz67b Qz9e0 Qz9df Qze89 Qzde9 Qz162 Qzdb Qz46 Qz4b Qze7d Qzebc Qz390 Qze7a Qze7c Qzd8e Qzd8a Qz322 Qz191 Qz38f Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz4b9 Qz1 Qz22 Qz60f Qzdf8 Qz1c8 Qz1e18 ProtectedGlobal Qz2f5 Qz2a5.
Import Qz18c6 Qz18c7 Qz1e27 Qzdd2.
Import Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e26 Qz1e29 Qz972 Qz18c5 Qz18d3 Qz1830 Qz436 Qz1502 Qz9b7 Qz1e2a Qz9ec Qzd8a Qz1e2b Qze9f Qz1e2c Qz18ca Qz6de Qz1a2 Qz4c6 Qz4c9 Qz4c8 Qz5e7 Qz5e8.
Import Qz1e36 Qz1e38 Qz1e33 Qzeb0 Qz6cc Qz461 Qz1e30 Qz1e2f Qz1e2e Qz1e32 Qz1e39 Qz5e6 Qz18c8 Qzd68.
Import Qz945 Qzd63 Qz45f Qz9e3 Qzced Qze5 Qz1e3c Qz1e3f Qz18e5 Qz18d4 Qz18e6 Qz973 Qz974 Qz67e Qzd88.

Theorem primary_query_headers input ctxt s0 k x z lower site fn argv body ls rt r frame tab bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first key:
let start:=set_clock k s0 in let en:=set_locals ls(dec_clock x)in
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->
reached Qz1d.entry_call start body en ->mapped x ->recipient_call_mark site=true ->calls_here site fn argv ->
Qz7e.entry_call x fn argv body ls rt ->has_word en(strlit "addr")key ->sourceBase<=w2n key ->w2n key+20<=w2n bs ->
frame_record frame ->gas_cell en msg 152=Word tab ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n(block_key_address bs)+52<=w2n bo ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
- assert(Cases:field=Qz972.transaction_reads \/field=block_reads).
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
End Qz1e40.

Module Qz1e41.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45b Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz31f Qz12c7 Qz352 Qz2b7 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qz18b7 Qz175c Qz18b4 Qze01 Qzd6c Qz1757 Qz18a4 Qz18a9 Qzf0b Qz1e17 Qz1e19 Qz18be Qzd6b Qzd68 Qzd62 Qz1822 Qz1599 Qz67b Qz9e0 Qz9df Qze89 Qzde9 Qz162 Qzdb Qz46 Qz4b Qze7d Qzebc Qz390 Qze7a Qze7c Qzd8e Qzd8a Qz322 Qz191 Qz38f Qz1a3 Qz50 Qz51 Qz9ff Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz4b9 Qz1 Qz22 Qz60f Qzdf8 Qz1c8 Qz1e18 ProtectedGlobal Qz2f5 Qz2a5.
Import Qz18c6 Qz18c7 Qz1e27 Qzdd2.
Import Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e26 Qz1e29 Qz972 Qz18c5 Qz18d3 Qz1830 Qz436 Qz1502 Qz9b7 Qz1e2a Qz9ec Qz18e6 Qzd8a Qz1e2b Qze9f Qz1e2c Qz18ca Qz6de Qz1a2 Qz4c6 Qz4c9 Qz4c8 Qz5e7 Qz5e8.
Import Qz1e2d Qz1e35 Qz1e40 Qz1da2 Qz1e36 Qz1e38 Qz1e33 Qzeb0 Qz6cc Qz461 Qz1e30 Qz1e2f Qz1e2e Qz1e32 Qz1e39 Qz5e6 Qz18c8 Qzd68.
Import Qze5 Qz1dc8 Qz1d90 Qz1da9 Qz1da6 Qz6c4 Qz6af Qz1853 Qze7a Qz45f Qz152.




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
End Qz1e41.

Module Qz1e42.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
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
End Qz1e42.

Module Qz1e43.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz19b8 Qz18b4 Qz18cc.
Import Qz1e42 Qz1d91 Qz1d90 Qz1853 Qz1968 Qz9fa Qz1da9 Qz1d8f.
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
End Qz1e43.

Module Qz1e44.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz19b6 Qz19b8 Qz18b4 Qz18cc.

Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz66d Qz1a62 Qz1d Qz2f5 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161 Qz7e Qz9f7 Qz63 Qz9fd Qz1e42.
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
End Qz1e44.

Module Qz1e45.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.


Import Qz6c4 Qz1dc8.

Import SourceSemantics Parameters.
Import Qz1d91 Qz1dc9 Qz1dca Qz1dc7 Qz175c Qz18b7 Qz18b4 Qz1853 Qz1d90 Qz6af Qz46 Qz162 Qz4b Qzdf8.

Import Qz195d Qz100d Qz1e44 Qz1d8f.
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
End Qz1e45.

Module Qz1e46.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* warm_address on the message account warm row: one coherent moved row that keeps the authorization pair apart,
   stays truncatable (linked), keeps its address/width/stride, and leaves other owned memory unchanged. *)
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
End Qz1e46.

Module Qz1e47.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64.
Import Qzd67 Qzc30 Qzd6a.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Open Scope N_scope.

Lemma off_w48(m:word 64)o:w2n m+o<dimword 64 ->w2n(m+n2w o)%w=w2n m+o.
Proof. intro B;exact(frame_slot_offset m o B). Qed.
(* The two message access slots carry over when their cells are kept. *)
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

(* runtime_message_frame tolerating a change at msg+48 (the reservoir slot written by depth_prepare). *)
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

Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
(* The access-row links of the message survive a change at msg+48: each link is re-anchored on the runtime warm row,
   which lies apart from the owned message block [fence,first). *)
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

(* The invariant carried through depth_prepare for an opened child ev of message msg. *)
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
End Qz1e47.

Module Qz1e48.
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
Import Qzd6b Qzc2d Qz66d Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz46 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz9fc Qz465 Qz400 Qz183 Qz191 Qz17 Qz63 Qz1290 Qzc30 Qz5f9 Qz2ff Qz3c Qz67e Qz5d4 Qz1565 Qz1b Qz60 Qz7e Qz6af Qz67a Qz19b Qz1a3 Qz5 Qz70 Qz67d Qz634 Qz162 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9 Qz4b.
Import Qz1853 Qz189d Qze1d Qze55 Qz8c Qzd6c Qz9fd Qz50 Qz9fa Qz9f7 Qz680 Qz161 Qze15 Qz67b Qz5c4 Qzd78 Qzdea Qz143a Qz1ad2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Linked companion of table_state: the table's row (address tab, given width and lanes) is truncatable
   (reusable-ready and linked or empty) and apart from the owned prefix [lo,tab). *)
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

(* The warming loops with the linked companion carried through every insertion. *)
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
(* the counter is the only local the loop changes, and the owned segment stays as at s0 *)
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

(* Seed: a table in its empty state (root known empty) carries the linked companion. *)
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

(* The level-2 walk with the linked companion: seeded at the aa constructor (empty root), carried through the sender insert and both loops. *)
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
(* Skip *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q R eq_refl)as(x0 & E0 & R0 & Q0);apply skip_run in E0;subst x0.
(* htab_set(aa, sender, 1) *)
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
(* Skip *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2 & E2 & R2 & Q2);apply skip_run in E2;subst x2.
(* i = 0 *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3 & E3 & R3 & Q3).
destruct(assignment_state _ _ _ _ E3)as(v3 & Ev3 & ->);cbn[eval]in Ev3;injection Ev3 as <-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in *.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite set_var_key by discriminate;rewrite Loc1;exact La).
(* precompile loop *)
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
(* i = 0 *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5 & E5 & R5 & Q5).
destruct(assignment_state _ _ _ _ E5)as(v5 & Ev5 & ->);cbn[eval]in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in *.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
(* locals, segment words and domain of x5 against s1 *)
assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite set_var_key by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;
rewrite set_var_key by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,contained_word lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
(* address loop *)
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

(* Frame for the companion: heap grown, memory below the old heap pointer B kept. *)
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

(* The level-3 walk: ak table companion seeded empty and carried through the key loop; aa companion framed below the ak table. *)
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
(* i = 0 *)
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
(* key loop *)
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

(* Frame for a companion above 88: segments of the row start at or above tab, so only memory in [tab,hs) matters. *)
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

(* One htab_set on a truncatable row apart from an owned family: the row stays truncatable and apart, owned memory kept. *)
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

(* The level-4 walk with both message access rows linked at the warming site. *)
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
(* the If *)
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
(* Skip; st m+136 *)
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
(* the final insertion htab_set(aa, lds(m+32), 1) *)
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
(* Skip; st m+152 := aa; st m+160 := ak *)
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

(* Warming from a framed msg_new: the warmed message tables at the site, with both access rows linked. *)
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
End Qz1e48.

Module Qz1e49.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz1757.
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
End Qz1e49.

Module Qz1e4a.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz18ac Qz1553.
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
End Qz1e4a.

Module Qz1e4b.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz66d Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz67e Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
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
End Qz1e4b.

Module Qz1e4c.
Import list.
Import pan_commonProps.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz66d Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz67e Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qzdea Qz39b.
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
End Qz1e4c.

Module Qz1e4d.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1434 Qz9fd Qzd65 Qz67e Qz665 Qz65e Qz9f7 Qz67b Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz162 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15c1 Qz15c2 Qzd6c Qz15b9.
Import Qz15c3.
Import Qz15c4 Qz66d.
Import Qz1923 Qze1d Qz679 Qze15.

(* mixed_ordered_insertion through the linked resident insertion: truncate_row in and out, resident query instead of owned query. *)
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
End Qz1e4d.

Module Qz1e4e.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz66d Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz67e Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import words alignment.
Import Qz15be Qzd65 Qz9fd Qz9f7 Qz67b Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz162 Qz4b Qz2ff Qz1a3.
Import Qz15c0 Qz15c3 Qzd6c.
Import Qz15c1 Qz66d Qz1427.
Import Qz1921 Qz189d Qze1d.
Import Parameters.
Import Qz9fd Qzd6c Qzd78 Qz9f7 Qz14ec Qz9fc Qz1444 Qzdea Qz66d Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.
Import Qz1923 Qze1d Qz679 Qze15.

(* warm_directory_insertion through the linked resident insertion: no owned-query premise; exports read-piece frame and relocation origin. *)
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
End Qz1e4e.

Module Qz1e4f.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.

(* runtime_warm_insertion through the linked resident insertion: no owned-query premise; exports the moved target row and its origin. *)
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
End Qz1e4f.

Module Qz1e50.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qzd6b Qzc2d Qz66d Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz46 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz9fc Qz465 Qz400 Qz183 Qz191 Qz17 Qz63 Qz1290 Qzc30 Qz5f9 Qz2ff Qz3c Qz67e Qz5d4 Qz1565 Qz1b Qz60 Qz7e Qz6af Qz67a Qz19b Qz1a3 Qz5 Qz70 Qz67d Qz634 Qz162 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9 Qz4b.
Import Qz1853 Qz189d Qze1d Qz8c Qzd6c Qz9fd Qz50 Qz9fa Qz9f7 Qz680 Qz161 Qze15 Qz67b Qz5c4 Qzd78 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55 Qzdea.

Import Qz17c7 Qze51 Qz18ac Qz13e7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The warm_address run keeps every high cell (>= heap_limit) and the bs/ts/builder index globals. *)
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

(* warm_address in the authorization loop keeps prep_links: the message warm row is replaced by the moved row in the runtime tables,
   +152 re-anchors on the moved row, +160 keeps its untouched peer row; the moved-row facts are exported. *)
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
End Qz1e50.

Module Qz1e51.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz154e.
Import Qz15ce Qz18ac.
Import Qz66d Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz67e Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import words alignment.
Import Qz15be Qzd65 Qz9fd Qz9f7 Qz67b Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz162 Qz4b Qz2ff Qz1a3.
Import Qz15c0 Qz15c3 Qzd6c.
Import Qz15c1 Qz66d Qz1427.
Import Qz1921 Qz189d Qze1d.
Import Parameters.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).

(* registered_warm_insertion_linked threading the directory read cover X. *)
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
End Qz1e51.

Module Qz1e52.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Theorem initialized_registered_prior_account input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz1e52.

Module Qz1e53.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18b5 Qzd78.
Import Qz1a05 Qz18b6 Qz14a4.
Theorem account_allocation_separation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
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
End Qz1e53.

Module Qz1e54.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Import Qz18b4 Qz19b5 Qz1a15 Qz1a12 Qz18cf Qz18aa Qzcfa.
Theorem initialized_prior_account_separation input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz1e54.

Module Qz1e55.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Import Qz18b4 Qz19b5 Qz1a15 Qz1a12 Qz18cf Qz18aa Qzcfa.
Import Qz1a16 Qz1a17 Qz1753.
Theorem initialized_prior_account_fields input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz1e55.

Module Qz1e56.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz175e Qz6b0 Qz889.
Import Qzefa Qz1444.
Theorem account_allocation_keeps_block_index {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:

mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial(index_record_alloc false)s ->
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
End Qz1e56.

Module Qz1e57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.
Import Qzefd Qzd78 Qz657 Qz67d Qz13de Qz1513.
Import SourceSemantics Parameters.
Import Qz183 Qz4b Qz17c Qz2f5 Qz1427.
Import Qz19f6 Qz19f7 Qz19f9 Qz19f8 Qz164f Qz164e Qz164a Qz14f3.

Import Qz19fe Qz151a Qz1a06 Qz1a07 Qz13e6 Qz18b4 Qzd5f Qz14a4 Qz39b Qz1a08 Qz1428 Qzd62 Qz46 Qz1444 Qz14be Qz19fa Qz19d1 Qz13e7 Qz19fb Qz19b6 Qz19e2.
Local Abbreviation allocation:=(index_record_alloc false).
Theorem account_index_allocation_storage {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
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
End Qz1e57.

Module Qz1e58.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qz2f5.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qz2f5.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz1a04.
Import Qz1967 Qz1968.
Theorem account_allocation_lookup_coverage {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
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
End Qz1e58.

Module Qz1e59.
Import Qz1a29.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.
Import Qzefd Qzd78 Qz657 Qz67d Qz13de Qz1513.
Import SourceSemantics Parameters.
Import Qz183 Qz4b Qz17c Qz2f5 Qz1427.
Import Qz19f6 Qz19f7 Qz19f9 Qz19f8 Qz164f Qz164e Qz164a Qz14f3.

Import Qz19fe Qz151a Qz1a06 Qz1a07 Qz13e6 Qz18b4 Qzd5f Qz14a4 Qz39b Qz1a08 Qz1428 Qzd62 Qz46 Qz1444 Qz14be Qz19fa Qz19d1 Qz13e7 Qz19fb Qz19b6 Qz19e2.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1e57 Qz1a22 Qz1a27 Qz1a2b Qz1a2c Qz843 Qz1655 Qz14e8.
Import Qz1a33.
Theorem account_allocation_indexed_scan {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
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
End Qz1e59.

Module Qz1e5a.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Import Qz1e52 Qz1458 Qz13e6.
Import alignment.
Import Qz1a06 Qz1e53 Qz437.
Import Qz19bb Qz1a07 Qz1e55.
Import Qz1a0b Qz1e56 Qz1444 Qzefa Qz1a20 Qz1e57 Qz19b6 Qz19e2 Qz19fe Qz1e54 Qz18b4 Qz19b5.
Import Qz1a0f Qz1e58 Qz1967.
Import Qz1a35 Qz1a22 Qz1a27 Qz1a28 Qz1a2e Qz1a34 Qz1a29 Qz843 Qz1e59.
Theorem initialized_account_miss_indexed_scan input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->storage_index_origin s t /\named_storage_index_span t dir buf /\scan_index_separation t bs /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\account_index_tables_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(initialized_prior_account_indexed_scan input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (named_storage_span_frame s g dir buf En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).
assert(IndexA:forall h r,heap_ptr_at a h ->FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address r)) ->instance_ready a h r ->forall b len,instance_segments r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(builder_index_origin_trans s g a (builder_index_origin_frame s g En)(builder_index_origin_trans g m a Origin(builder_index_origin_frame m a After)) h r P0 R0 N0)as(h0 & H0 & Ready0 & Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P (registered_scan_with_tables g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(indexed_storage_ownership_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(scan_index_separation_frame m a bs After SepM)as SepA.
destruct(account_allocation_indexed_scan start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA RegA (index_separation_same_frame m a msg After Sep)(named_storage_span_frame m a dir buf After SpanM)(proj1 SepA) Alloc)as(DoneI & OriginS & SpanZ & PairZ & WZ).
destruct(account_index_allocation_storage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA (forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (index_separation_same_frame m a msg After Sep) Alloc)as(Done & top & ix & Ptr & IxR & NewCover & IxName).
assert(SepZ:scan_index_separation z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(block_pointer_from_runtime z bs tx msg fence first owns (proj1 DoneI))as(tab & Cell).
change(table_address r=theWord(gas_cell z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0 & H0 & Ready0 & B0).
destruct(OriginS h st P0 N0 Rs)as(h1 & H1 & St & SR).
unfold heap_ptr_at in H0,H1;rewrite H0 in H1;injection H1 as <-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(table_address r=theWord(gas_cell a bs 72));now rewrite B0. }
split;[exact(storage_index_origin_trans s g _ (storage_index_origin_frame s g En) (storage_index_origin_trans g m _ OriginM (storage_index_origin_trans m a _ (storage_index_origin_frame m a After) (storage_index_origin_trans a z _ OriginS (storage_index_origin_frame z t Exit)))))|].
split;[exact(named_storage_span_frame z t dir buf Exit SpanZ)|split;[exact(scan_index_separation_frame z t bs Exit SepZ)|split]].
{ change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-En;change(load_table(memory z)tx 40=load_table(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40) After). }
exists(read_mark_regions a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(lookup_coverage_same_frame m a bs tx msg owns Y After (Track(lookup_coverage_same_frame s g bs tx msg owns X En Cs)))as Ca.
pose proof(account_allocation_lookup_coverage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (index_separation_same_frame m a msg After Sep) Alloc Y Ca)as Cz.
apply(lookup_coverage_same_frame z t bs tx msg owns _ Exit).
exact(lookup_coverage_ext z bs tx msg owns Y(read_mark_regions a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(indexed_storage_ownership_frame z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(account_index_covered_frame z t bs _ Exit);intros hp r H R [Field|Name] b0 len Piece.
- destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) Alloc hp r H R Field)as(h0 & P0 & R0 & Field0).
left;exact(block_index_covered_frame m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(reusable_address_unique z hp top r ix(fresh_instance_is_reusable z hp r R)(fresh_instance_is_reusable z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
End Qz1e5a.

Module Qz1e5b.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Import Qz1e52 Qz1458 Qz13e6.
Import alignment.
Import Qz1a06 Qz1e53 Qz437.
Import Qz19bb Qz1a07 Qz1e55.
Import Qz1a0b Qz1e56 Qz1444 Qzefa Qz1a20 Qz1e57 Qz19b6 Qz19e2 Qz19fe Qz1e54 Qz18b4 Qz19b5.
Import Qz1a0f Qz1e58 Qz1967.
Import Qz1a35 Qz1a22 Qz1a27 Qz1a28 Qz1a2e Qz1a34 Qz1a29 Qz843 Qz1e59.
Import Qzd78 Qz1e5a Qz1654 Qzc77 Qz316 Qz31a Qz2f4 Qz5dd Qz78e Qzcfa Qzefd Qzd0d Qzd19 Qz151a Qzd5f.

(* Memory kept by the account-index miss path (getter, row72 mark, witness, account allocation) on
   any region set K that is apart from the key buffer, the bs+72 row and the account index. *)
Lemma reusable_ready_frame {F}(s t:state 64 F)hp r:state_frame t=state_frame s ->reusable_instance_ready s hp r ->reusable_instance_ready t hp r.
Proof.
intros E(L & W & Wide & Content).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs(state_frame s));now rewrite E).
assert(Be:be t=be s)by(change(be(state_frame t)=be(state_frame s));now rewrite E).
assert(Mem:memory t=memory s)by(change(memory(state_frame t)=memory(state_frame s));now rewrite E).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.

Theorem account_miss_keeps input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix (K:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->(forall h b len,heap_ptr_at s h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->segment_apart b len buf 64) ->
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->apart_from K r) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r) ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->owns_kept K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(initialized_prior_account_indexed_scan input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (named_storage_span_frame s g dir buf En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

pose proof(proj1 Init)as(hs & os & fs & ws & Hs & Als & Ms & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & Wl & Gr & ND & OB).
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:gas_cell s bs 72=Word(table_address q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:heap_ptr_at g hs)by(change(heap_ptr_at(state_frame g)hs);rewrite En;exact Hs).
assert(Cg:code g=guest_table)by(change(code(state_frame g)=guest_table);rewrite En;exact C).
destruct(returning_marked_heap_floor(builder_read_body false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm & Hm & HmB).
assert(KeepM:owns_kept K s m).
{ destruct(block_lookup_frame_reached_read block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2 & fin2 & before & last2 & rv2 & Mk & Entry2 & In2 & Exec2 & Next2 & _ & Visit2 & RunW & Exit2)].
- intros b len c Kb Cc;change(memory(state_frame m)c=memory s c);rewrite Fm;change(memory(state_frame g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=guest_table)by(change(code(state_frame en2)=guest_table);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(state_frame g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:leaf_table_slot en2 bs 72(table_address q))by(change(leaf_table_slot(state_frame en2)bs 72(table_address q));rewrite Entry2;change(leaf_table_slot(state_frame g)bs 72(table_address q));rewrite En;exact Slot72).
destruct(returning_block_mark en2 fin2 bs(table_address q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3 & fin3 & v3 & key3 & Entry3 & Exit3 & _ & T3 & K3 & V3 & Body3).
assert(R3:reusable_instance_ready en3 hs q)by(exact(reusable_ready_frame en2 en3 hs q Entry3(reusable_ready_frame g en2 hs q Entry2(reusable_ready_frame s g hs q En Rq)))).
assert(H3:heap_ptr_at en3 hs)by(change(heap_ptr_at(state_frame en3)hs);rewrite Entry3;change(heap_ptr_at(state_frame en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(state_frame en3));rewrite Entry3;change(mapped(state_frame en2));rewrite Entry2;change(mapped(state_frame g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->contained_word b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _).
exact(reusable_set_segment en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(apart_as_segments K q)Kq b len Kb)Cc). }
assert(He2:heap_ptr_at en2 hs)by(change(heap_ptr_at(state_frame en2)hs);rewrite Entry2;exact Hg).
destruct(returning_marked_heap_floor(function_body guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb & Hf2 & HbB).
assert(Hb:heap_ptr_at before hb)by(change(heap_ptr_at(state_frame before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=guest_table)by(exact(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached Qz1d.entry_call start after_block_read before)by(exact(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ G Visit2))),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit2)as TimeW;change(evaluate(builder_read_body false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->contained_word b len c ->memory last2 c=memory before c).
{ intros b len c Kb (C1 & C2);destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & B4).
assert(Lo1:w2n nib+64<=w2n c /\w2n sponge_frontier<=w2n c)by(unfold lo in B4;lia).
apply(witness_word_kept before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(state_frame m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(state_frame before)c=memory s c);rewrite Next2;change(memory(state_frame fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(state_frame en3)c=memory s c);rewrite Entry3;change(memory(state_frame en2)c=memory s c);rewrite Entry2;change(memory(state_frame g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM & hp2 & parts & records & zones & old & fresh & ai & Ptr & Dir & B & T & G2 & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & _).
assert(hp2=hm)by(unfold heap_ptr_at in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' & _ & _ & _ & Hm' & AlM & _).
assert(hm'=hm)by(unfold heap_ptr_at in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:builder_index_origin s m)by(exact(builder_index_origin_trans s g m(builder_index_origin_frame s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0 & H0 & R0 & N0).
assert(h0=hs)by(unfold heap_ptr_at in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:heap_ptr_at a hm)by(change(heap_ptr_at(state_frame a)hm);rewrite After;exact Hm).
assert(RA:instance_ready a hm ai)by(change(instance_ready(state_frame a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address ai)))by(change(FLOOKUP(globals(state_frame a))(builder_index_name false)=Some(ValWord(table_address ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,with_builder_buffer K buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hm).
{ intros b len [Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _);lia|unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia]. }
destruct(index_allocation_updates_row_origin start a z hm ai buf ret K M(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top & arrays & _ & _ & _ & _ & _ & _ & KeepZ).
intros b len c Kb Cc.
change(memory(state_frame t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold segment_apart in Sa;lia].
change(memory(state_frame a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
End Qz1e5b.

Module Qz1e5c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qz14f4 Qz1443 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz1a3 Qz19d Qz183 Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qz14be Qz1550 Qz14e9.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.
Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.

Import Qz19b8 Qz19b6.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).

(* The registered scan across a warm_address call, stated at the inner setter exit z (memory/globals of z = of t). *)



(* Same across warm_address with the directory read cover X: kept into the callee by registered_scan_keeps_read_cover (no writes yet), then across the setter. *)
Theorem warm_address_scan_cover {F}(s t:state 64 F)(X:word 64->N->Prop) child r hp a ret bs pl rows n bo arr tx log buf cell dir floor packet(endp:word 64)msg fence first owns:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 168=Word(table_address r) ->
has_word s(strlit "addr")a ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X ->index_message_separation s msg ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b n0,instance_segments ix b n0 ->X b n0) ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
exists z:state 64 F,mapped z /\memory_globals t=memory_globals z /\memaddrs t=memaddrs z /\be t=be z /\
(read_covered_scan z bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X /\index_message_separation z msg) /\
(forall b len a0,owns b len ->contained_word b len a0 ->memory z a0=memory s a0) /\
(exists h0 top target arrays,heap_ptr_at s h0 /\reusable_instance_ready s h0 target /\heap_ptr_at z top /\table_address target=table_address r /\
truncate_row z top(replace_arrays target arrays) /\(replace_arrays target arrays=target \/w2n h0<=w2n(array_keys arrays))).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 Scan Ix Cov IxCov Bo To Fo.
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
assert(Strong:forall h target,heap_ptr_at e2 h ->reusable_instance_ready e2 h target ->table_address target=table_address r ->
truncate_row e2 h target /\resident_table_query(table_address target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))
(array_order(table_arrays_at target))(array_capacity(table_arrays_at target))(table_stride target)a(table_bytes target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold heap_ptr_at in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(reusable_address_unique e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(allocated_region_supplies_resident_query hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
destruct(registered_scan_same_data s e2 bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns M eq_refl eq_refl eq_refl eq_refl Fo
(conj(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns _ Scan)Ix))as(_ & Ix2).
pose proof(registered_scan_keeps_read_cover s e2 bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first hp hp owns X M Scan H H2 Al(conj(N.le_refl _)Lim)Cov IxCov
(fun k _=>eq_refl)eq_refl eq_refl(fun b0 n0 a0 _ _=>eq_refl))as Scan2.
destruct(registered_warm_insertion_cover e2 z X bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first(table_address r)a vw v owns
Scan2 Ix2 Bo To Fo S152 Strong Me2 Ht Hk Hv Body)as(ScIx & Frame & Moved).
exists z;split;[exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M))(eq_trans Dz(proj2 M)))|].
split;[unfold memory_globals;rewrite Mt,Gt;reflexivity|split;[exact(eq_trans Dmt(eq_sym Dz))|split;[exact(eq_trans Bmt(eq_sym Bz))|]]].
split;[exact ScIx|split;[exact Frame|]].
destruct Moved as(h0 & top & target & arrays & Hh0 & Rd0 & Ht0 & At0 & Tt0 & Or0).
exists h0,top,target,arrays;split;[exact Hh0|split;[exact(reusable_ready_frame e2 s h0 target eq_refl Rd0)|split;[exact Ht0|split;[exact At0|split;[exact Tt0|exact Or0]]]]].
Qed.
End Qz1e5c.

Module Qz1e5d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz1a3 Qz19d.
Import Qz13e7 Qz14e8 Qz14e7 Qz1550 Qz14e9.
Import Qzd6b Qz3 Qzd5c Qzd57 Qzdd9 Qz17 Qz2ff Qzf17 Qz50 Qzddf Qz5.

Import Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz14be Qzd6c Qzdea Qz6b0 Qzf0b Qz6af Qz889 Qzc30 Qzd66 Qzefa Qz162 Qz39b Qz67b Qz9fa Qz183 Qz15c Qzdb Qz1 Qz4b Qz1428 Qz1430 Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qz1444 Qzd63 Qz1967 Qz11fa.
Import Qz1758 Qzd60 Qz6b3 Qz6b5 Qz6b1.
Import Qz7f Qz1a0c Qz46 Qzc2d.
Import Qz19b6 Qz18b4 Qz18cc.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz66d Qz1a62 Qz1d Qz2f5 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161 Qz7e Qz9f7 Qz63 Qz9fd Qz1e42.
Import Qz1e5c Qz1a0e Qz19b8.
Open Scope N_scope.

(* The read cover is monotone in the covering region. *)
Lemma read_covered_scan_mono {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.

Import Qz6b3 Qz6b5 Qzefa Qzdea Qz1a0c.
(* Lookup coverage after the warm insert: covered by X plus the moved row's segments. *)
Lemma lookup_cover_after_warm {F}(s z:state 64 F)(bs tx msg fence first:word 64)(owns X:word 64->N->Prop)(hp:word 64)old fresh warm target moved(top:word 64):
heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->covers_runtime_lookup s bs tx msg owns X ->
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first<=w2n hp ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len a,owns b len ->contained_word b len a ->memory z a=memory s a) ->
List.In target((old++fresh)++warm) ->heap_ptr_at z top ->reusable_instance_ready z top moved ->table_address moved=table_address target ->
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)target ->
contained_word base bytes cell ->memory z cell=memory s cell) ->
covers_runtime_lookup z bs tx msg owns(fun b len=>X b len \/instance_segments moved b len).
Proof.
intros Hp B T W G Cover Bsh Txh FM MF Fh Ob Ot Of Frame It Ht Rm Am Keep.
pose proof(w2n_lt hp)as HL.
apply(lookup_coverage_row_changes s z bs tx msg owns hp old fresh warm X _ Hp B T W G Cover(fun b len P=>or_introl P)).
- intros spec I.
assert(Off:record_offset spec+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]).
unfold gas_cell;apply(Frame bs 80 _ Ob);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- intros spec I.
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity ||(vm_compute;discriminate)).
unfold gas_cell;apply(Frame tx 72 _ Ot);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- intros spec[<-|[<-|[]]];unfold gas_cell;apply(Frame fence(w2n first-w2n fence)_ Of);unfold contained_word;
change(record_offset _)with 152 || change(record_offset _)with 160;rewrite frame_slot_offset by lia;lia.
- intros r q top' Ir Ht' Rq Aq.
destruct(classic(table_address r=table_address target))as[E|NE].
+ right;assert(Eq:q=moved).
{ unfold heap_ptr_at in Ht,Ht';rewrite Ht in Ht';injection Ht' as <-.
exact(reusable_address_unique z top top q moved Rq Rm(eq_trans Aq(eq_trans E(eq_sym Am)))). }
subst q;intros b len S;right;exact S.
+ left;destruct(proj1 G r Ir)as((Base & Wd & Wide & Rep) & _).
apply(unchanged_row_header_identity s z hp top' r q(conj Base(conj Wd(conj Wide Rep)))Rq Aq).
intros a C;destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide(table_address r)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
apply(Keep(table_address r)88 a H88 ltac:(lia)Hh);[|exact C].
intros b' n' c k(-> & ->)Sg.
exact(proj2 G target r It Ir(fun E=>NE(eq_sym E))(table_address r)88 c k(or_introl(conj eq_refl eq_refl))Sg).
Qed.

Import Qz1444.
(* Builder index cover after the warm insert: the builder global and the index header are unchanged, so the index row is the pre-call one. *)
Lemma builder_cover_after_warm {F}(s z:state 64 F)(hp top:word 64)ix0 moved(X:word 64->N->Prop):
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix0)) ->instance_ready s hp ix0 ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
FLOOKUP(globals z)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
unchanged_index_header s z(table_address ix0) ->heap_ptr_at z top ->
forall ix,FLOOKUP(globals z)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready z top ix ->
forall b n,instance_segments ix b n ->X b n \/instance_segments moved b n.
Proof.
intros H G0 R0 IxCov Gz Hd Ht ix Gix Rix b n Sg.
rewrite Gz,G0 in Gix;injection Gix as Ea.
assert(E:ix=ix0)by exact(unchanged_row_header_identity s z hp top ix0 ix(fresh_instance_is_reusable s hp ix0 R0)(fresh_instance_is_reusable z top ix Rix)(eq_sym Ea)Hd).
subst ix;left;exact(IxCov ix0 G0 R0 b n Sg).
Qed.

Import Qzd60 Qz9fd.
(* The authorization pair group at z relative to X plus the moved row: readiness from the post-call group, apartness from the pre-call group and the moved row. *)
End Qz1e5d.

Module Qz1e5e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qzfb8 Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefd Qz657 Qzd6c Qz17c2 Qz51 Qz50 Qz1250 Qz5 Qz7e Qzd78 Qz9fa Qz19d.
Import Qz974 Qz1c7b Qz1dcb.
Import alist.
Definition query_setter_layout {F}(en:state 64 F) written second:=
forall hp a b,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)
[auth_row written a;auth_row second b] ->
exists dest,has_word en(strlit "t")(table_address dest) /\ reusable_instance_ready en hp dest /\
forall row,List.In row [auth_row written a;auth_row second b] ->apart_from(instance_segments row)dest.

Theorem setter_fixed_peers {F}(s t:state 64 F) xs body ls rt out written second hp a b:
mapped s ->w2n written<=w2n second ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second b] ->
Qz7e.entry_call s(strlit "htab_set")xs body ls rt ->
query_setter_layout(set_locals ls(dec_clock s))written second ->
evaluate(body,set_locals ls(dec_clock s))=(out,t) ->finish_or_error out ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
instance_group t top (below_owns prefix_base written)[auth_row written a;auth_row second b].
Proof.
intros M Order H A Cap Group Enter Layout Run Good.
pose proof Enter as(vs & Av & _).
destruct warm_address_facts as(_ & Fn).
destruct(Qz1c7b.entry3 s _ _ _ _ _ _ vs body ls rt(proj1 M) Fn Av Enter)as(tab & key & val & -> & -> & Loc).
set(e:=set_locals ls(dec_clock s))in *.
destruct(setter_completed_return e t out(proj1 M)Run Good)as(rv & ->).
assert(Gr:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second b]).
{ apply(group_data_frame s e hp hp _ _ Group ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(Layout hp a b H Gr)as(dest & T & Ready & Peers).
assert(K:has_word e(strlit "key")key)by(unfold e,has_word;rewrite Loc;reflexivity).
assert(V:has_word e(strlit "value")val)by(unfold e,has_word;rewrite Loc;reflexivity).
destruct(setter_keeps_frontier (w2n hp)e t _ M (ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top & Pt & Size).
destruct(setter_keeps_heap_alignment e t _ M (ex_intro _ hp(conj H A))Run Logic.I)as(h & P & Al);rewrite Pt in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Size)|]]].
apply(group_data_frame e t hp top _ _ Gr (proj1 Size) D B).
intros row base n cell I Seg Inside;destruct(proj1(proj1 Gr row I))as(Base & Width & Wide & Contents).
destruct(table_contents_segments e hp _ _ _ _ Contents Base Wide base n Seg)as(L & Len & Hi).
assert(Apart:apart_from(fun c k=>c=base /\k=n)dest)by(intros c k x m (-> & ->) Part;exact(Peers row I _ _ _ _ Seg Part)).
exact(reusable_set_segment e t hp dest key val rv Ready H Cap M T K V Run base n cell L Len Hi
(proj1(apart_as_segments _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.

Theorem query_setter_pair {F}(s t:state 64 F) xs body ls rt out written second:
mapped s ->w2n written<=w2n second ->authorization_tables s written second ->
Qz7e.entry_call s(strlit "htab_set")xs body ls rt ->
query_setter_layout(set_locals ls(dec_clock s))written second ->
evaluate(body,set_locals ls(dec_clock s))=(out,t) ->finish_or_error out ->authorization_tables t written second.
Proof.
intros M Order(hp & a & b & H & A & Cap & Gr) Ent Layout E Good.
destruct(setter_fixed_peers s t xs body ls rt out written second hp a b M Order H A Cap Gr Ent Layout E Good)
as(top & Pt & Al & Size & Rows);exists top,a,b;auto.
Qed.
End Qz1e5e.

Module Qz1e5f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qz866 Qzee6 Qz31a Qz40a.
Definition account_query f:=existsb(fun k=>bool_decide(f=strlit k))["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition query_boundary f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "get_code") ||
bool_decide(f=strlit "ws_get_account_optional").
Definition terminal_query f:=arithmetic_reader 8 f ||bool_decide(f=strlit "acct_empty")||query_boundary f.
Fixpoint query_check (depth:nat) f:bool:=match depth with
|O=>terminal_query f
|S d=>terminal_query f ||invariant_check pure_statement(query_check d)(bodyof f)
end.
Example query_checks:forallb(query_check 5)(map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"])=true.
Proof. vm_compute;reflexivity. Qed.

Definition query_layouts {F} root(en:state 64 F) written second:=
(forall u,reached root en(function_body guestFn_htab_set)u ->query_setter_layout u written second) /\
(forall u hp a b,reached root en(function_body guestFn_get_code)u ->heap_ptr_at u hp ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second b] ->
code_peer_catalog u written second a b) /\
(forall u t hp cell out,reached root en witness_optional u ->authorization_tables u written second ->heap_ptr_at u hp ->
w2n written<=w2n cell ->w2n cell+8<=w2n hp ->evaluate(witness_optional,u)=(out,t) ->finish_or_error out ->memory t cell=memory u cell).

Lemma acct_empty_query_body:bodyof(strlit "acct_empty")=function_body guestFn_acct_empty.
Proof. vm_compute;reflexivity. Qed.
Lemma htab_set_query_body:bodyof(strlit "htab_set")=function_body guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Lemma get_code_query_body:bodyof(strlit "get_code")=function_body guestFn_get_code.
Proof. vm_compute;reflexivity. Qed.
Lemma ws_get_account_optional_query_body:bodyof(strlit "ws_get_account_optional")=function_body guestFn_ws_get_account_optional.
Proof. vm_compute;reflexivity. Qed.
Lemma query_empty_pair {F}(e t:state 64 F)written second r:
mapped e ->w2n written<=w2n second ->authorization_tables e written second ->
evaluate(function_body guestFn_acct_empty,e)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros Me Order Pe Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pe as(hp & a & d & H & A & Cap & _);
destruct(empty_account_floor (w2n hp)e t _ Me (ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top & Pt & Size);
destruct(empty_account_alignment e t _ Me(ex_intro _ hp(conj H A))Run Logic.I)as(h & Ph & Al);rewrite Pt in Ph;injection Ph as <-;
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(authorization_tables_frame e t written second hp top Pe H Pt Al Size Dom Bt
(fun a _ Hi=>empty_account_preserves_older e t hp rv Me H Cap Run a ltac:(lia))Order).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (function_body guestFn_acct_empty,e)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_acct_empty) e (Raise(strlit "EvmErr")ex)v (proj1 Me) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
Qed.
Lemma query_get_code_pair {F}(e t:state 64 F)written second r:
mapped e ->w2n written<=w2n second ->authorization_tables e written second ->
(forall hp a d,heap_ptr_at e hp ->instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
code_peer_catalog e written second a d) ->
evaluate(function_body guestFn_get_code,e)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros Me Order Pe Codes Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pe as(hp & a & d & H & A & Cap & Gr).
exact(code_peer_frame e t hp written second a d rv Me Order H A Cap Gr (Codes hp a d H Gr)Run).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (function_body guestFn_get_code,e)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_get_code) e (Raise(strlit "EvmErr")ex)v (proj1 Me) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
Qed.
End Qz1e5f.

Module Qz1e60.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qzfb8 Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefd Qz657 Qzd6c Qz17c2 Qz51 Qz50 Qz1250 Qz5 Qz7e Qzd78 Qz9fa Qz19d.
Import Qz974 Qz1c7b Qz1dcb.
Import alist.

Import Qz1e5e Qz1e5f Qz654 Qz320 Qz4c1 Qz972 Qz973 Qz1dc2 Qz1dbd Qzf0b Qz889 Qzc30 Qz6b5 Qz183 Qzd6b Qz1627 Qz6b0 Qz1 Qz1247 Qz31f.
Definition query_fields:=[block_reads;Qz972.transaction_reads;transaction_code].
Definition foreign_query_set(p:prog 64):=match p with
|Call _ f args |DecCall _ _ f args _=>named_setter f &&negb(existsb(fun k=>matches_table k args)query_fields)
|_=>false end.
Definition query_names:=map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition query_family:=Eval vm_compute in grow_preparation 14 query_names.
Definition query_member f:=existsb(fun k=>bool_decide(f=k))query_family.
Definition query_origin_checks f:=
excludes_site foreign_query_set query_member(bodyof f) &&
excludes_site(disallowed_parent setter_header(fun _=>false))(fun _=>true)(bodyof f) &&
negb(setter_header(bodyof f)).
Example query_origin_quote:
forallb(excluded_entry foreign_query_set query_member)(functions guestAst)=true /\ forallb query_origin_checks query_names=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem query_set_field {F} f(en v:state 64 F):
account_query f=true ->code en=guest_table ->reached(bodyof f)en(function_body guestFn_htab_set)v ->
exists field holder tab key,List.In field query_fields /\field_table_entry v field holder tab key.
Proof.
intros Q C At;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
assert(In:List.In(strlit k)query_names)by(now apply in_map).
pose proof(proj1(forallb_forall _ _)(proj2 query_origin_quote)_ In)as Checks.
unfold query_origin_checks in Checks;repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as((Exclude & NoParents) & Off).
apply Bool.negb_true_iff in Off.
destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header(fun _=>false)named_setter Decl Parents (bodyof(strlit k)) en v (function_body guestFn_htab_set)
C NoParents Off At eq_refl)as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 query_origin_quote) _ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>matches_table d args)query_fields=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>matches_table d args)query_fields)=false)in Good;now apply Bool.negb_false_iff in Good. }
apply existsb_exists in M as(field & I & Arg);rewrite(matched_arguments _ _ Arg)in Enter.
destruct(account_setter_entry x field _ ls rt(path_code _ _ C _ _ V) Enter)as(_ & h & tab & key & Fields & _).
exists field,h,tab,key;auto.
Qed.

Definition query_setter_registration {F}(en:state 64 F) written second:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs tx msg fence first owns,runtime_tables_owning en bs tx msg fence first owns /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.
Theorem registered_query_setter {F} f(en v:state 64 F)written second:
account_query f=true ->code en=guest_table ->reached(bodyof f)en(function_body guestFn_htab_set)v ->
query_setter_registration v written second ->query_setter_layout v written second.
Proof.
intros Q C At Reg hp a d Heap Group.
destruct(Reg hp a d Heap Group)as(bs & tx & msg & fence & first & owns & Tables & Cover).
destruct(query_set_field f en v Q C At)as(field & holder & tab & key & Member & Fields).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Slot:runtime_catalog_slot v bs tx msg tab /\has_word v(strlit "t")tab).
{ destruct Member as[<-|[<-|[<-|[]]]];destruct Fields as(G & Dom & Slot & T & _);split;try exact T.
- rewrite Bs in G;injection G as <-;exists bs,(block_rows++[account_index_table]),account_index_table;
split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as <-;exists tx,tx_rows,(Build_record_table 8 20 24 32);
split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as <-;exists tx,tx_rows,(Build_record_table 40 52 56 8);
split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]]. }
destruct Slot as(Slot & T).
destruct(catalog_slot_row v bs tx msg fence first owns tab Tables Slot)as(h0 & dest & H & _ & Addr & Ready & Away).
unfold heap_ptr_at in H,Heap;rewrite Heap in H;injection H as <-.
exists dest;split;[now rewrite Addr|split;[exact Ready|]].
intros row I c k x len Seg Part;destruct(Cover row I c k Seg)as(b & n & O & Low & High).
destruct(Away b n x len O Part);[left|right];lia.
Qed.
End Qz1e60.

Module Qz1e61.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import Qz1 Qz2ff Qz1a3 Qz19d Qz5.
Import finite_map.
Import Qzd6c Qzdea Qz50 Qz67b Qz11fa Qz1967 Qzf0b Qz1654 Qz9fd Qzd66 Qz1444 Qzefa Qzd63 Qz6b0 Qz6b5 Qz162 Qzdb Qz183 Qz13e7 Qz19bc Qz7e Qz17 Qz1d Qz13e6 Qz4b Qz9f7 Qz39b.
Open Scope N_scope.

Import Qz1a39 Qz1e44 Qz1e60 Qz1d91 Qz1dac Qz1d90 Qz1853 Qz9f7 Qz11fa Qzc30 Qz19b8 Qz19b6 Qz1de8.

(* A runtime table may grow above the two local headers.  The read cover
   separates its current segments, including relocated arrays, from the pair. *)
Lemma runtime_owns_covered_peers {F}(s:state 64 F) hp bs tx msg fence first region X peers:
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
heap_ptr_at s hp ->(forall peer,List.In peer peers ->instance_ready s hp peer /\apart_from X peer) ->
runtime_tables_owning s bs tx msg fence first(other_segments region peers).
Proof.
intros(h & os & fs & ws & Ptr & A & Cap & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Fresh & Warm & Gr & ND & Bounds)
Cover H Peers.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;pose proof(proj1 Gr row I)as(R & Old).
split;[exact R|];intros c k b n [O|(peer & J & Seg)] Part;[exact(Old c k b n O Part)|].
destruct(Peers peer J)as((Low & _ & Wide & Live) & Away).
destruct R as(L & _ & Stride & Values).
destruct(reusable_table_contents_segments s hp _ _ _ _ Values L Stride b n Part)as(_ & Mn & Fit).
destruct(table_contents_segments s hp _ _ _ _ Live Low Wide c k Seg)as(_ & Mk & _).
assert(Sep:segment_apart b n c k).
{ apply(segment_apart_from_word_cover b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Away p len c k O Seg)].
intros a Cell;eapply(Cover hp os fs ws H Block Fresh Warm Gr);right;right;right;exists row,b,n;auto. }
destruct Sep;unfold segment_apart;auto.
- intros b n [O|(peer & J & Seg)];[exact(Bounds b n O)|].
destruct(proj1(Peers peer J))as(L & _ & W & Contents).
exact(table_contents_segments s hp _ _ _ _ Contents L W b n Seg).
Qed.

Theorem layout_owns_authorization_pair {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->
forall hp a d,heap_ptr_at s hp ->instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
runtime_tables_owning s bs tx msg fence first(other_segments owns [auth_row written a;auth_row second d]).
Proof.
intros(h & a0 & d0 & X & H & A & Cap & Group & Bounds & Below & Cover & Scan & _) hp a d Ptr Pair.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Same:forall p q,instance_ready s hp p ->instance_ready s hp q ->table_address p=table_address q ->p=q).
{ intros p q P Q;exact(reusable_address_unique s hp hp p q(fresh_instance_is_reusable _ _ _ P)(fresh_instance_is_reusable _ _ _ Q)). }
pose proof(Same _ _ (proj1(proj1 Group _ (or_introl eq_refl))) (proj1(proj1 Pair _ (or_introl eq_refl)))eq_refl)as E.
pose proof(Same _ _ (proj1(proj1 Group _ (or_intror(or_introl eq_refl)))) (proj1(proj1 Pair _ (or_intror(or_introl eq_refl))))eq_refl)as D.
rewrite E,D in Group.
apply(runtime_owns_covered_peers s hp bs tx msg fence first owns X _ (proj1 Scan)Cover Ptr).
intros peer I;destruct(proj1 Group peer I)as(R & Apart);split;[exact R|].
intros c k b len O Seg;exact(Apart c k b len(or_introl O)Seg).
Qed.

Lemma layout_query_registration {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->
query_setter_registration s written second.
Proof.
intros Layout hp a d Ptr Pair;exists bs,tx,msg,fence,first,(other_segments owns [auth_row written a;auth_row second d]);split.
- exact(layout_owns_authorization_pair s written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- intros peer I c k Seg;exists c,k;split;[right;exists peer;auto|lia].
Qed.

Lemma runtime_owns_prefix {F}(s:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) buf size len:
runtime_tables_owning s bs tx msg fence first owns ->owns buf size ->24<=len<=size ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/(b=buf /\n=len)).
Proof.
intros(h & os & fs & ws & Ptr & A & Cap & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Fresh & Warm & Gr & ND & Bounds) Own Fit.
exists h,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;destruct(proj1 Gr row I)as(R & Away);split;[exact R|].
intros b n c k [O|(-> & ->)] Seg;[exact(Away b n c k O Seg)|].
specialize(Away buf size c k Own Seg);unfold segment_apart in *;lia.
- intros b n [O|(-> & ->)];[exact(Bounds b n O)|specialize(Bounds buf size Own);lia].
Qed.
End Qz1e61.

Module Qz1e62.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dbd Qz1dbc Qz1db2 Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz12c7 Qzfcc SiteEm Qz100d Qz1247 Qz7e Qz31f Qz19d Qz1d Qz17 Qz3 Qz5 Qz2ff Qz16e9 Qz101c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dbe Qz1dc1 Qz1628 Qz1629 Qz320 Qz2f4 Qz1a2 Qz109f Qz1a3.

Import Qz7f.
Import Qz100e Qz1dc6 Qz1dc0 Qz1793 Qzf0b Qz1dc3 Qz1250 Qz2ff Qz162.
Definition account_mark(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&((bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))||
(bool_decide(g=strlit "ts")&&bool_decide(off=n2w 8)))
|_=>false end.
Definition account_mark_names:=map strlit["record_pre_state_read";"get_account_optional";"get_pre_state_account_optional"].
Definition leading_account_mark(p:prog 64):=match p with
|Seq(Call(Some(_,None)) _ _) tail=>forallb(fun x=>negb(account_mark x))(subs tail)
|_=>false end.
Example account_mark_owners:
forallb(fun p=>negb(account_mark p))(subs deleg_body)=true /\
forallb(fun g=>existsb(fun k=>bool_decide(g=k))account_mark_names ||
forallb(fun p=>negb(account_mark p))(subs(bodyof g)))sender_callees=true /\
forallb(fun g=>leading_account_mark(bodyof g))account_mark_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem leading_mark_at_entry {F} p(e u:state 64 F)site:
leading_account_mark p=true ->lreach p e site u ->account_mark site=true ->u=e.
Proof.
destruct p;try discriminate;destruct p1;try discriminate.
lazymatch goal with o:option _ |- _=>destruct o as[[dst catch]|];try discriminate;destruct catch;try discriminate end.
intros Check Path Hit;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & ->)|[First|(v & Run & Tail)]];[discriminate| |].
- exact(proj2(lreach_plain2 _ _ _ _ _ _ First)).
- pose proof(proj1(forallb_forall _ _)Check _ (lreach_sub _ _ _ _ Tail))as Bad.
change(negb(account_mark site)=true)in Bad;rewrite Hit in Bad;discriminate.
Qed.

Theorem account_mark_entry {F}(en s:state 64 F)site:
code en=guest_table ->reached deleg_body en site s ->account_mark site=true ->
exists g,In g account_mark_names /\reached deleg_body en(bodyof g)s.
Proof.
intros C Visit Mark;destruct account_mark_owners as(No & Class & Heads);destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply existsb_exists in K as(g' & Ig' & Eq);apply bool_decide_spec in Eq;subst g'.
pose proof(proj1(forallb_forall _ _)Heads g Ig')as Head;subst b.
pose proof(leading_mark_at_entry _ _ _ _ Head L Mark)as ->;exists g;auto.
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qz1e62.

Module Qz1e63.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz99b Qz1da8 Qz1dac Qz1e62 Qz1e5f Qz6c4 Qz17f5 Qz46b Qz2f4 Qz19d Qz7e Qz5 Qz3 Qz1247 Qz100d.

Definition authorization_gate (p:prog 64):=match p with
|Dec a _ _ (Dec n _ _ (Dec i _ _ _))=>bool_decide(a=strlit "auths") && bool_decide(n=strlit "n") && bool_decide(i=strlit "i")
|_=>false end.
Definition reader_entry (p:prog 64):=match p with
|Seq a _=>account_mark a
|DecCall x _ f [Var Local k;Var Global empty;Const _] _=>
bool_decide(x=strlit "eq") && bool_decide(f=strlit "memeq") && bool_decide(k=strlit "code_hash") && bool_decide(empty=strlit "empty_code_hash")
|_=>false end.
Definition prefix_names:=Eval vm_compute in fwd_iter 24 (map strlit ["htab_new";"htab_set";"u256_is_zero"]).
Definition prefix_name f:=existsb(fun k=>bool_decide(f=k))prefix_names.
Example reader_gate_checks:
forallb(cut_entry authorization_gate reader_entry prefix_name)(functions guestAst)=true /\
before_cut authorization_gate reader_entry prefix_name deleg_body=true /\
forallb(fun g=>negb(before_cut authorization_gate reader_entry prefix_name(bodyof g)))account_mark_names=true /\
before_cut authorization_gate reader_entry prefix_name(function_body guestFn_get_code)=false /\
forallb(excluded_entry authorization_gate sender_member)(functions guestAst)=true /\
filter authorization_gate (subs deleg_body)=[after_set_for].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem delegation_reader_after_gate {F}(en s:state 64 F) body:
code en=guest_table ->reached deleg_body en body s ->
((exists g,In g account_mark_names /\body=bodyof g) \/ body=function_body guestFn_get_code) ->
exists gate,lreach deleg_body en after_set_for gate /\reached after_set_for gate body s.
Proof.
intros C Visit Reader;destruct reader_gate_checks as(Closed & Init & Acct & Get & Lex & Unique).
assert(Bad:before_cut authorization_gate reader_entry prefix_name body=false).
{ destruct Reader as[(g & I & ->)| ->];[|exact Get].
apply negb_true_iff;exact(proj1(forallb_forall _ _)Acct g I). }
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & gate & On & Pre & Post).
pose proof(marked_delegation_lexical authorization_gate en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter authorization_gate (subs deleg_body))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]. }
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End Qz1e63.

Module Qz1e64.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz10c6 Qze6e Qz31f Qz1 Qz101c Qz100e Qz159 Qz2ff Qzcfd Qz51 Qz464 Qz7e Qz19d Qz5 Qz3 Qz100d Qz1247 Qz1017 Qzcfe Qz17e Qz1a2 Qz993 Qz1425 Qz1a3 Qz17 Qza4 Qz162 Qz3c Qz63 Qz6af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Lemma read_caller_path {F} mark allow target (u:state 64 F) p s:
@read_env F allow ->caller_path mark target u p s ->find_read_prefix allow mark p=Some target ->
code s=guest_table ->memory_globals u=memory_globals s.
Proof.
intros Readers Path;induction Path;intros Found C;[reflexivity| | |];
cbn[find_read_prefix]in Found;rewrite H in Found;try discriminate Found.
- destruct(arithmetic_read_only allow a)eqn:Read in Found;[|discriminate Found].
rewrite(IHPath Found(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
exact(arithmetic_read_only_sound _ Readers a Read _ _ _ C H0).
- destruct(allow f)eqn:Read in Found;[|discriminate Found].
assert(Cmid:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Found Cmid);destruct H0 as(vs & Args & Lookup & Tick);rewrite C in Lookup.
exact(Readers f Read _ _ _ _ Lookup (set_locals ls(dec_clock s)) _ _ C H1).
Qed.

Local Abbreviation getcode:=(function_body guestFn_get_code).
Example code_mark_scope:
first_mark_before_call code_key_binding(strlit "htab_set")getcode=Some code_key_prefix /\
allcalls(strlit "htab_set")after_code_insert=[].
Proof. vm_compute;split;reflexivity. Qed.

Theorem code_mark_prefix {F}(s u:state 64 F) q args buf:
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
lreach getcode s q u ->calls_here q(strlit "htab_set")args ->
q=mark_read_call 40 "k" /\has_word u(strlit "k")buf /\globals u=globals s /\
memaddrs u=memaddrs s /\be u=be s /\unchanged_around_bytes s u(w2n buf)52.
Proof.
intros M Buf Fit At Here.
destruct(first_mark_run _ _ _ _ _ _ _ _ (proj1 code_mark_scope) At Here)as(en & Path & Tail).
pose proof(read_caller_path _ _ _ _ _ _ (arithmetic_reader_sound 8)Path(proj1 get_code_read_prefix)(proj1 M))as Data.
pose proof(lreach_code _ _ _ _ (proj1 M)(caller_path_lexical _ _ _ _ _ Path))as C.
rewrite(proj1 code_insert_suffix)in Tail.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Tail)as[(-> & _)|(b & ls & rt & val & z & En & E & Sh & Rest)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Hit|(mid & _ & Wrong)]];[contradiction| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Wrong Here)as Bad;rewrite(proj2 code_mark_scope)in Bad;contradiction. }
apply lreach_plain2 in Hit as(-> & ->).
destruct En as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->.
set(mk:=set_locals ls(dec_clock en))in *.
assert(Sk:FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite(f_equal snd Data:globals en=globals s);exact Buf).
pose proof(storage_key_result mk z buf val C Sk Fit E)as ->.
destruct(storage_key_range mk z buf _ C Sk Fit E)as(G & W).
split;[reflexivity|split;[apply bind_same|split]].
- change(globals z=globals s);rewrite G;exact(f_equal snd Data).
- split;[exact(eq_trans(proj2(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))(eq_sym(proj2 M)))|split].
+ exact(Qz1425.reached_byte_order _ _ _ _ (lreach_reached _ _ _ _ At)).
+ intros a Away;change(memory z a=memory s a);rewrite(W a Away);change(memory en a=memory s a);now rewrite(f_equal fst Data:memory en=memory s).
Qed.
End Qz1e64.

Module Qz1e65.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1db0 Qzced Qz99a Qz99b Qz9e2 Qz46b Qz9e5 Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz31f Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque evaluate.

Example destroy_requires_initialization:
before_cut tail_marker ProofBatch0086.Qz1db0.journal_entry_mark
ProofBatch0086.Qz1db0.before_journal_name (function_body guestFn_destroy_storage)=false.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_destroy_key input ctxt s0 k en bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_destroy_storage)en ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
forall p u,reached(function_body guestFn_destroy_storage)en p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)).
Proof.
intros D start Root G p u Within.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)
as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in G;injection G as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ Path Within)));exact Key.
Qed.
End Qz1e65.

Module Qz1e66.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e65 Qz1db0 Qzced Qz99a Qz99b Qz9e2 Qz46b Qz9e5 Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz31f Qz9ec Qz6b7 Qz5db Qz5d9 Qz1ba7 Qz1ba8 Qzd57 Qzd59 Qz437 Qz22 Qzd6c Qz4b.
Open Scope N_scope.
Local Opaque evaluate.

Theorem tail_transaction_floor input ctxt s0 k st p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->exists log,w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals st)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Init At B T Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) At)),BG in B;injection B as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st)by(exists stop;exact(conj Pt Size)).
destruct(tx_floor_in_attempt st _ C Floor(initialized_attempt_tx_zero input ctxt s0 k st D Init)_ _ At)as(w & W & Bound).
rewrite T in W;injection W as <-;exists log;split;[exact Pre|split;[|exact J]].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Positive;lia|exact Ok].
Qed.
End Qz1e66.

Module Qz1e67.
Import Base.
Import Ast.
Import Qz1e0c Qz99b Qz1db0.
Example written_after_initialization:
before_cut tail_marker ProofBatch0086.Qz1db0.journal_entry_mark ProofBatch0086.Qz1db0.before_journal_name written_binding=false.
Proof. vm_compute;reflexivity. Qed.
End Qz1e67.

Module Qz1e68.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz29d Qz2f5 Qz2f4 Qz46b Qz5da Qz99a Qz99b Qz17 Qz19d Qz7e Qz1a3 Qz1d Qz6b7 Qz634 Qz9e2 Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Import Qz1e0c Qz1da5 Qz1da6 Qz1e44 Qz1e61 Qz1e60 Qz1d91 Qz1d90 Qz1dac Qz1853 Qz1de8 Qz6c4 Qz1e66 Qzdf9 Qzf0b Qzd57 Qzd59 Qz5db Qz5d9 Qz437 Qz22 Qz9ec Qz320 Qzced Qz9e5 Qz1db0 Qz100d Qz5da Qz17 Qzdfe Qzd6b Qz67b Qz9fd Qzd62.
Import Qz1e67 Qz1 Qz101c Qz4b Qz31f.
Local Opaque evaluate guest_table guestAst before_cut constructor_binding.
Theorem written_storage_key {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists st key log,reached Qz1d.entry_call start initialized_attempt_tail st /\
reached initialized_attempt_tail st after_set_for gate /\ FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)(strlit "journal")=Some(ValWord log) /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n written.
Proof.
intros M Base Root Prefix W;destruct(written_allocation_origin start en gate written M Base Root Prefix W)as(pre & At & H & Rest).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M)Good written_after_initialization At)as(q & st & Q & Visit & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_tail_journal start st M Base Visit)as(key & log & stop & (Buf & J & Cap & Top) & Gap & Size).
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st)by(exists stop;auto).
destruct constructor_heap_checks as(Writers & _).
destruct(observed_output_floor constructor_binding initialized_attempt_tail st pre written_binding (w2n log+journal_bytes)
Writers (path_code _ _ (proj1 M) _ _ Visit)(proj1(proj2 initialized_tail_checked))Floor Path ltac:(vm_compute;reflexivity))as(hp & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists st,key,log;exact(conj Visit(conj(reached_trans _ _ _ _ _ _ Path Rest)(conj Buf(conj J(conj Gap Bound))))).
Qed.

Theorem authorization_key_at_lookup input ctxt s0 k en gate written p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n written /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Prefix W Here Bs Ts Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
destruct(written_storage_key start en gate written M (Qz437.declaration_base _ _ _ D) Root Prefix W)as(st & key & log & Visit & Path & Buf & J & Gap & Fit).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D Visit Full Bs Ts Positive)as(j & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base & BG & Key).
rewrite Key in Buf;injection Buf as <-.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Full));split;[exact Key|lia].
Qed.




Definition registered_code_rows {F}(s:state 64 F) written second a d:=
exists bs tx msg fence first owns,runtime_tables_owning s bs tx msg fence first owns /\
(exists bytes,52<=bytes /\owns(block_key_address bs)bytes) /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.

Theorem initialized_code_rows input ctxt s0 k en gate written second p u a d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->registered_code_rows u written second a d ->code_peer_catalog u written second a d.
Proof.
intros D start Root Prefix W Here (bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(authorization_key_at_lookup input ctxt s0 k en gate written p u bs tx D Root Prefix W Here B T Pos)as(Sk & Old & Before).
set(addr:=block_key_address bs).
exists bs,tx,msg,fence,first,(fun b n=>owns b n \/(b=addr /\n=52)),addr.
split;[exact(runtime_owns_prefix u bs tx msg fence first owns addr bytes 52 Tables Buf ltac:(lia))|].
split;[exact Sk|split;[unfold addr;lia|split;[unfold addr;lia|split;[right;auto|]]]].
intros peer I c width Seg;destruct(Cover peer I c width Seg)as(b & n & O & Lo & Hi);exists b,n;auto.
Qed.
End Qz1e68.

Module Qz1e69.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz10c6 Qz101c Qz100e Qz159 Qz2ff Qzcfd Qz51 Qz464 Qz7e Qz19d Qz5 Qz3 Qz100d Qz1247 Qz1017 Qzcfe Qz17e Qz1a2 Qz993 Qz1425 Qz1a3 Qz17 Qza4 Qz162 Qz3c Qz63 Qz6af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1250 Qz1e64 Qz9fd Qz992 Qz1da4 Qz31f Qze6e Qzf0b Qzd78 Qz162 Qz16e9 Qzd6c Qz889 Qzd66 Qz9b8 Qz29d Qzefd Qz46 Qz67b Qz7f Qzdb Qz183 Qz2ff Qz6b0 Qz1 Qz4b Qzd6a Qzde9 Qzc30 Qz18ea Qzd62 Qzd68.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz1502 Qz1758 Qz11fa Qz9ec Qz1853 Qz1d90 Qzc2d Qzd60 Qz1d91 Qz17c7 Qz1e42 Qz1e68 Qz1e60 Qz1de8.

Lemma lookup_key_group_frame {F}(s t:state 64 F)bs tx msg fence first owns bytes:
runtime_tables_owning s bs tx msg fence first owns ->owns(block_key_address bs)bytes ->52<=bytes ->
w2n(block_key_address bs)+52<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t(w2n(block_key_address bs))52 ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Tabs O Len Gap G D B W;pose proof Tabs as(hp & os & fs & ws & H & A & Cap & Bs & Tx & Fence & Msg & Bound & _).
pose proof(block_key_above_record bs ltac:(lia))as KLow.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tabs H)as(old & fresh & warm & _ & _ & _ & Group & Frame).
apply(Frame t hp);try solve[unfold heap_ptr_at;now rewrite G|exact A|lia|now rewrite G|exact D|exact B].
intros a Cell;apply W;destruct Cell as[Old|[New|[Mslot|(r & b & n & I & Seg & Word)]]].
- left;unfold contained_word in Old;lia.
- right;unfold contained_word in New;lia.
- right;unfold contained_word in Mslot;lia.
- pose proof(proj2(proj1 Group r I) _ _ _ _ O Seg)as Apart.
unfold contained_word in Word;unfold segment_apart in Apart;lia.
Qed.

Lemma code_mark_pair_before {F}(s u:state 64 F) ls q xs hp written second a d buf:
mapped s ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n written ->lreach getcode s q u ->calls_here q(strlit "htab_set")xs ->
let e:=set_locals ls(dec_clock u) in heap_ptr_at e hp ->
instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
heap_ptr_at s hp /\instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d].
Proof.
intros M Order Sk End Lex Call e H Group.
destruct(code_mark_prefix s u q xs buf M Sk ltac:(pose proof(w2n_lt written);lia) Lex Call)as(_ & _ & G & D & B & W).
split;[unfold heap_ptr_at in *;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;now rewrite G in H|].
apply(group_data_frame e s hp hp _ _ Group (N.le_refl _) (eq_sym D)(eq_sym B)).
intros row c n cell I Seg Inside;pose proof(proj1(instance_span e hp row c n (proj1(proj1 Group row I)) Seg))as Low.
symmetry;apply W;right;unfold contained_word in Inside;destruct I as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia.
Qed.
End Qz1e69.

Module Qz1e6a.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dbd Qz1dbc Qz1db2 Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz12c7 Qzfcc SiteEm Qz100d Qz1247 Qz7e Qz31f Qz19d Qz1d Qz17 Qz3 Qz5 Qz2ff Qz16e9 Qz101c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dbe Qz1dc1 Qz1628 Qz1629 Qz320 Qz2f4 Qz1a2 Qz109f Qz1a3.

Import Qz7f.
Definition code_operand(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ts")&&bool_decide(off=n2w 40)
|_=>false end.
Example delegated_code_check:
forallb(fun p=>negb(code_operand p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "get_code") ||
forallb(fun p=>negb(code_operand p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_code_site {F} mark(en s:state 64 F) site:
forallb(fun p=>negb(mark p))(subs deleg_body)=true ->
forallb(fun g=>bool_decide(g=strlit "get_code") || forallb(fun p=>negb(mark p))(subs(bodyof g)))sender_callees=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->
exists u,reached deleg_body en (function_body guestFn_get_code)u /\ lreach(function_body guestFn_get_code)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qz1e6a.

Module Qz1e6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.


Import Qz6c4 Qz1dc8 Qz1 Qzdb.
Import Qz195d Qz100d.
Import Qz1c93 Qz1247.
Import Qz1de6 Qz1de5 Qz1d91 Qz1dd1 Qz162 Qz4b Qz9fd Qz31f.
Definition selector_writer(f:funname):=existsb(fun g=>bool_decide(f=g))(map strlit["recover_authority";"warm_address";"validate_authorization_checks"]).
Example selector_end_quote:
invariant_check pure_statement selector_writer selection_test=true.
Proof. vm_compute;reflexivity. Qed.




Theorem selected_key_above_arrays {F}(s chosen:state 64 F) written second tab key:
mapped s ->authorization_tables s written second ->(tab=written \/tab=second) ->
has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
authorization_array_end chosen tab=authorization_array_end s tab ->
authorization_array_end chosen tab<=w2n key.
Proof.
intros M(hp & a & b & Ptr & A & Cap & Pair) Table Zero Run K NZ Frame.
destruct(selection_recovers_key s chosen key M Zero Run K NZ)as(ls & z & _ & _ & Recover & _).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(successful_authority_at_entry_heap (set_locals ls(dec_clock s)) z hp _ M Ptr A Cap Recover Nonzero)as(Eq & _);injection Eq as Eq;subst key.
rewrite Frame;destruct Table as[->| ->].
- exact(authorization_array_end_bounded s hp (auth_row written a)(proj1(proj1 Pair _ (or_introl eq_refl)))).
- exact(authorization_array_end_bounded s hp (auth_row second b)(proj1(proj1 Pair _ (or_intror(or_introl eq_refl))))).
Qed.
End Qz1e6b.

Module Qz1e6c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz466 Qz461 Qz51 Qz195d Qz31f Qz1247 Qz100e Qz100d Qz5 Qz7e Qz19d Qz45f Qz45b Qz1233 Qz1dd0 Qz1de5 Qz4b3.

Section Prefix.
Variables (mark leaf:prog 64->bool)(callee:funname->bool).
Definition contains_mark(p:prog 64):=existsb mark(subs p).
Fixpoint before_setter(p:prog 64):bool:=
if contains_mark p then match p with
| Dec _ _ _ a=>before_setter a
| DecCall _ _ f _ a=>negb(mark p) &&callee f &&before_setter a
| Seq a b=>before_setter a &&before_setter b &&(negb(contains_mark b)||(negb(contains_mark a) &&invariant_check leaf callee a))
| If _ a b=>before_setter a &&before_setter b
| Call (Some(_,None)) _ _=>true
| _=>false end else true.

Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f xs,mark p=false ->callee f=true ->calls_here p f xs ->preserves_lexical_invocation root start P p f xs.

Lemma marked_in p s q (u:state 64 F):lreach p s q u ->mark q=true ->contains_mark p=true.
Proof. intros R Hit;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ R)|exact Hit]. Qed.

Theorem before_setter_sound p:before_setter p=true ->forall s q u,lreach root start p s ->P s ->
lreach p s q u ->mark q=true ->P u.
Proof.
induction p;intros Check st q u At Live Path Hit;pose proof(marked_in _ _ _ _ Path Hit)as Seen;
cbn[before_setter]in Check;rewrite Seen in Check;try discriminate Check;
destruct(lreach_first _ _ _ _ Path)as[(_ & ->)|(v & z & Step & Rest)];try exact Live;
pose proof(lrs _ _ _ _ _ _ At Step)as Next.
- inversion Step;subst;eapply IHp;[exact Check|exact Next|exact(same st (set_var m val st) eq_refl Live)|exact Rest|exact Hit].
- repeat rewrite andb_true_iff in Check;destruct Check as((L & R) & Pre);inversion Step;subst.
+ eapply IHp1;eassumption.
+ pose proof(marked_in _ _ _ _ Rest Hit)as InR;rewrite InR in Pre;cbn in Pre.
eapply IHp2;[exact R|exact Next| |exact Rest|exact Hit].
apply andb_true_iff in Pre as(Absent & Full);apply negb_true_iff in Absent.
assert(Left:lreach root start p1 st)by(eapply lrs;[exact At|apply l_seql]).
refine(lexical_phrase_check p1 st P same leaf callee _ _ p1 Full st None _ (lr0 _ _) Live _ Logic.I);[| |assumption].
* intros node Ok x o endp Local;exact(leaves node Ok x o endp(join_lexical_paths _ _ _ _ _ _ Left Local)).
* intros node f xs Ok Here x body ls rt o endp Local.
assert(Off:mark node=false)by(destruct(mark node)eqn:Test;[pose proof(marked_in _ _ _ _ Local Test);congruence|reflexivity]).
exact(calls node f xs Off Ok Here x body ls rt o endp(join_lexical_paths _ _ _ _ _ _ Left Local)).
- apply andb_true_iff in Check as(L & R);inversion Step;subst;
match type of Rest with lreach(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[h|]]|];try discriminate;inversion Step.
- repeat rewrite andb_true_iff in Check;destruct Check as((Off & C) & B);apply negb_true_iff in Off;inversion Step;subst.
eapply IHp;[exact B|exact Next| |exact Rest|exact Hit].
lazymatch type of At with lreach _ _ ?site _ =>
lazymatch goal with E:Qz7e.entry_call st ?f ?xs ?body ?ls ?rt,
Bdy:evaluate(_,_)=(Some(panSem.Return ?rv),?fin) |- P ?dst =>
exact(same fin dst eq_refl (calls site f xs Off C (conj eq_refl eq_refl) st body ls rt _ fin At Live E Bdy Logic.I)) end end.
Qed.
End Prefix.

Definition inserts_into (name:mlstring)(p:prog 64):=match p with
| Call _ f (Var Local k::_)|DecCall _ _ f (Var Local k::_) _=>bool_decide(f=strlit "htab_set") &&bool_decide(k=name)
| _=>false end.
Definition before_written_writer(f:funname):=existsb(fun n=>bool_decide(f=n))
(map strlit["account_exists";"charge_state_gas";"charge_gas";"htab_has"]).
Definition before_second_writer(f:funname):=before_written_writer f ||existsb(fun n=>bool_decide(f=n))
(map strlit["htab_set";"get_pre_state_account";"get_code";"is_valid_delegation";"memeq"]).
Example authority_setter_prefixes:
before_setter(inserts_into(strlit "written"))pure_statement before_written_writer valid_authority_body=true /\
before_setter(inserts_into(strlit "set_for"))pure_statement before_second_writer valid_authority_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1e6b Qz1dd1 Qz1d91 Qzdb Qz464 Qz17 Qz2ff Qz1a3 Qz31f Qz52 Qz1 Qz1dc8 Qz101c.
Open Scope N_scope.
End Qz1e6c.

Module Qz1e6d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dbd Qz1dbc Qz1db2 Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz12c7 Qzfcc SiteEm Qz100d Qz1247 Qz7e Qz31f Qz19d Qz1d Qz17 Qz3 Qz5 Qz2ff Qz16e9 Qz101c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dbe Qz1dc1 Qz1628 Qz1629 Qz320 Qz2f4 Qz1a2 Qz109f Qz1a3.

Import Qz7f.
Import Qz100e Qz1dc6 Qz1dc0 Qz1793 Qzf0b Qz1dc3 Qz1250 Qz2ff Qz162.
Import Qz1e62 Qz1e6a Qz1e60 Qz1e5f Qz972 Qz654 Qz320 Qz1e6c.
Definition read_mark(p:prog 64):=account_mark p ||code_operand p.
Definition reader_name g:=existsb(fun k=>bool_decide(g=k))account_mark_names ||bool_decide(g=strlit "get_code").
Example query_mark_declarations:
forallb(declaration_origin (contains_mark read_mark) reader_name)(functions guestAst)=true /\
forallb(fun g=>negb(contains_mark read_mark(bodyof g)))query_names=true /\
forallb(fun g=>forallb(fun p=>negb(code_operand p))(subs(bodyof g)))account_mark_names=true /\
forallb(fun p=>negb(account_mark p))(subs(function_body guestFn_get_code))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem query_mark_owner {F} root(e s:state 64 F)q:
contains_mark read_mark root=false ->code e=guest_table ->reached root e q s ->read_mark q=true ->
(exists g,In g account_mark_names /\reached root e(bodyof g)s) \/
exists getter,reached root e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q s.
Proof.
intros Off C At Mark;destruct query_mark_declarations as(Decl & _ & Readers & Code).
assert(Has:forall p z,lreach p z q s ->contains_mark read_mark p=true).
{ intros p z Path;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]. }
destruct(activation_split _ _ _ _ At)as[L|(node & u & g & xs & b & ls & rt & Prior & Here & Enter & L)].
{ pose proof(Has _ _ L)as On;rewrite Off in On;discriminate On. }
pose proof(path_code _ _ C _ _ Prior)as Cu.
pose proof(marked_call_origin (contains_mark read_mark) reader_name Decl _ _ _ _ _ _ Cu Enter(Has _ _ L))as Name.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Body.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Visit;subst b.
unfold reader_name in Name;apply orb_true_iff in Name as[Acct|Lookup].
- apply existsb_exists in Acct as(k & I & Eq);apply bool_decide_spec in Eq;subst k.
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Readers _ I)_ (lreach_sub _ _ _ _ L))as No.
assert(M:account_mark q=true)by(unfold read_mark in Mark;change(negb(code_operand q)=true)in No;apply negb_true_iff in No;rewrite No,orb_false_r in Mark;exact Mark).
pose proof(proj1(forallb_forall _ _)(proj2(proj2 account_mark_owners)) _ I)as Head.
pose proof(leading_mark_at_entry _ _ _ _ Head L M)as ->;left;exists g;auto.
- apply bool_decide_spec in Lookup;subst g;right;exists(set_locals ls(dec_clock u));auto.
Qed.

Lemma field_read_mark site args: calls_here site(strlit "htab_set")args ->
existsb(fun d=>matches_table d args)query_fields=true ->read_mark site=true.
Proof.
intros Here Fields;apply existsb_exists in Fields as(field & Fld & Match).
rewrite(matched_arguments _ _ Match)in Here;destruct Fld as[<-|[<-|[<-|[]]]];
destruct site;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.

Lemma allowed_set_fields site args: calls_here site(strlit "htab_set")args ->foreign_query_set site=false ->
existsb(fun d=>matches_table d args)query_fields=true.
Proof.
intros Here Good;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>matches_table d args)query_fields)=false)in Good;now apply Bool.negb_false_iff in Good.
Qed.

Lemma checked_query_setter_reader {F} (root:prog 64)(e v:state 64 F):
excludes_site foreign_query_set query_member root=true ->
excludes_site(disallowed_parent setter_header(fun _=>false))(fun _=>true)root=true ->
setter_header root=false ->contains_mark read_mark root=false ->code e=guest_table ->reached root e(function_body guestFn_htab_set)v ->
exists q u args ls,(reached root e q u /\calls_here q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g account_mark_names /\reached root e(bodyof g)u) \/
exists getter,reached root e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q u).
Proof.
intros Exclude NoParents Off No C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header(fun _=>false)named_setter Decl Parents root e v (function_body guestFn_htab_set) C NoParents Off At eq_refl)
as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 query_origin_quote) _ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>matches_table d args)query_fields=true).
{ exact(allowed_set_fields site args Here Good). }
exists site,x,args,ls;split;[auto|].
exact(query_mark_owner root e x site No C V(field_read_mark site args Here M)).
Qed.


Lemma query_name_member f:account_query f=true ->List.In f query_names.
Proof.
unfold account_query;intros Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f;now apply in_map.
Qed.
Definition reader_checks f:=query_origin_checks f && negb(contains_mark read_mark(bodyof f)).
Example quoted_reader_checks:forallb reader_checks query_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma split_four a b c d:(a && b && negb c && negb d)%bool=true ->
a=true /\b=true /\c=false /\d=false.
Proof. destruct a,b,c,d;simpl;intuition discriminate. Qed.

Local Opaque bodyof excludes_site contains_mark setter_header query_member.
Theorem query_setter_reader {F} f(e v:state 64 F):
account_query f=true ->code e=guest_table ->reached(bodyof f)e(function_body guestFn_htab_set)v ->
exists q u args ls,(reached(bodyof f)e q u /\calls_here q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g account_mark_names /\reached(bodyof f)e(bodyof g)u) \/
exists getter,reached(bodyof f)e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q u).
Proof.
intros Q C At.
pose proof(proj1(forallb_forall _ _)quoted_reader_checks f(query_name_member f Q))as Check.
unfold reader_checks,query_origin_checks in Check.
destruct(split_four _ _ _ _ Check)as(A & B & Off & No).
exact(checked_query_setter_reader (bodyof f) e v A B Off No C At).
Qed.
End Qz1e6d.

Module Qz1e6e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz10c6 Qz101c Qz100e Qz159 Qz2ff Qzcfd Qz51 Qz464 Qz7e Qz19d Qz5 Qz3 Qz100d Qz1247 Qz1017 Qzcfe Qz17e Qz1a2 Qz993 Qz1425 Qz1a3 Qz17 Qza4 Qz162 Qz3c Qz63 Qz6af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1250 Qz1e64 Qz9fd Qz992 Qz1da4 Qz31f Qze6e Qzf0b Qzd78 Qz162 Qz16e9 Qzd6c Qz889 Qzd66 Qz9b8 Qz29d Qzefd Qz46 Qz67b Qz7f Qzdb Qz183 Qz2ff Qz6b0 Qz1 Qz4b Qzd6a Qzde9 Qzc30 Qz18ea Qzd62 Qzd68.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz1502 Qz1758 Qz11fa Qz9ec Qz1853 Qz1d90 Qzc2d Qzd60 Qz1d91 Qz17c7 Qz1e42 Qz1e68 Qz1e60 Qz1de8.

Import SourceSemantics Parameters.
Import Qz1e69 Qz99a Qz99b Qz2f5 Qz1d Qz1dac Qz437 Qz22 Qz6c4 Qz1dae Qz9ec Qz6b7.

Theorem code_query_registration input ctxt s0 k en gate written second s q u xs ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
w2n written<=w2n second ->reached after_set_for gate getcode s ->lreach getcode s q u ->calls_here q(strlit "htab_set")xs ->
(forall hp a d,heap_ptr_at s hp ->instance_group s hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->registered_code_rows s written second a d) ->
query_setter_registration(set_locals ls(dec_clock u))written second.
Proof.
intros D start Root Pre W Order Getter Path Here Rows hp a d Ptr Pair.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root)(lreach_reached _ _ _ _ Pre)) Getter)as Mg.
destruct(written_storage_key start en gate written M (Qz437.declaration_base _ _ _ D)Root Pre W)
as(st & key & log & At & Tail & Sk & J & Old & Top).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
assert(Key:FLOOKUP(globals s)sk_key=Some(ValWord key)).
{ rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ Tail Getter)));exact Sk. }
destruct(code_mark_pair_before s u ls q xs hp written second a d key Mg Order Key ltac:(lia) Path Here Ptr Pair)as(H & Before).
destruct(Rows hp a d H Before)as(bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h0 & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(authorization_key_at_lookup input ctxt s0 k en gate written _ s bs tx D Root Pre W Getter B T Pos)as(Sk0 & _ & End).
rewrite Key in Sk0;injection Sk0 as ->.
destruct(code_mark_prefix s u q xs (block_key_address bs) Mg Key ltac:(pose proof(w2n_lt tx);lia) Path Here)as(_ & _ & G & Dom & Byte & Words).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
apply(lookup_key_group_frame s (set_locals ls(dec_clock u)) bs tx msg fence first owns bytes Tables Buf Len ltac:(lia) G Dom Byte Words).
Qed.
End Qz1e6e.

Module Qz1e6f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qzee6 Qz31a Qz40a.
Import Qz1e5f.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Lemma query_leaf_pair {F}(s t:state 64 F) f args body ls rt r written second:
mapped s ->base_addr s=n2w sourceBase ->w2n written<=w2n second ->
terminal_query f=true ->
Qz7e.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->
authorization_tables s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
authorization_tables t written second.
Proof.
intros Ms Base Order Leaf Enter (Setters & Codes & Witness) Pair Run Good.
pose proof(entry_body _ _ _ _ _ _ (proj1 Ms)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(pair_same_data s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
unfold terminal_query in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data e t written second Order(arithmetic_reader_sound 8 f Reader _ _ _ _ Look e t r (proj1 Me) Run)D B Pe).
- apply bool_decide_spec in Empty;subst f;rewrite acct_empty_query_body in Id;subst body.
exact(query_empty_pair e t written second r Me Order Pe Run Good).
- unfold query_boundary in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite htab_set_query_body in Id;subst body.
exact(query_setter_pair s t args _ ls rt r written second Ms Order Pair Enter (Setters e (reached_root _ _)) Run Good).
+ apply bool_decide_spec in Code;subst f;rewrite get_code_query_body in Id;subst body.
exact(query_get_code_pair e t written second r Me Order Pe(fun hp a d=>Codes e hp a d(reached_root _ _))Run Good).
+ apply bool_decide_spec in Ws;subst f;rewrite ws_get_account_optional_query_body in Id;subst body.
pose proof Pe as(hp & a & d & H & A & Cap & Gr);
pose proof(proj1(proj1(proj1 Gr _ (or_introl eq_refl))))as BaseW;change(sourceBase<=w2n written)in BaseW;
pose proof(authorization_tables_floor e written second hp Pe H)as Floor;
assert(Res:heap_resumes r)by(clear -Good;destruct r as[[| | | |v|tag err|event]|];cbn in *;tauto);
destruct(witness_heap_frontier e t hp r(proj1 Me)Base H ltac:(lia) A Cap Run Res)as(top & Pt & Al & Size);
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(authorization_tables_frame e t written second hp top Pe H Pt Al Size Dom Bt
(fun cell Low High=>Witness e t hp cell r (reached_root _ _) Pe H Low High Run Good)Order).
Qed.
Definition query_sound {F} root(en:state 64 F)written second(allow:funname->bool):=
forall f site args s body ls rt r t,allow f=true ->reached root en site s ->calls_here site f args ->
Qz7e.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->authorization_tables s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->authorization_tables t written second.

Lemma query_control {F} root(en:state 64 F)written second (allow:funname->bool):
mapped en ->w2n written<=w2n second ->query_sound root en written second allow ->
forall f site args s body ls rt r t,invariant_check pure_statement allow body=true ->
reached root en site s ->calls_here site f args ->Qz7e.entry_call s f args body ls rt ->
query_layouts body(set_locals ls(dec_clock s))written second ->authorization_tables s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Enter _ _ (reached_root _ _))as Full.
pose proof(pair_same_data s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
destruct Layout as(Setters & Codes & Witness).
refine(mapped_lexical_check _ e (fun x=>authorization_tables x written second) pure_statement allow Me
(fun x y _=>pair_same_data x y written second Order) _ _ Desc r t Pe Run _).
+ intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(pair_same_data x z written second Order (arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 Me) Lex) Ev) D B Live).
+ intros q g xs Allow Call x b loc sh o z Lex Live Ent Ev Flow.
refine(IH g q xs x b loc sh o z Allow(reached_trans _ _ _ _ _ _ Full(lreach_reached _ _ _ _ Lex))Call Ent _ Live Ev Flow).
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Call Ent _ _ (reached_root _ _)) as Child.
split;[intros v V;exact(Setters _ (reached_trans _ _ _ _ _ _ Child V))|split].
* intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Child V)).
* intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Child V)).
+ destruct r;[exact Good|contradiction].
Qed.

Lemma next_query d f:query_check(S d)f=true ->terminal_query f=true \/invariant_check pure_statement(query_check d)(bodyof f)=true.
Proof. exact(proj1(Bool.orb_true_iff _ _)). Qed.
Theorem checked_query_pair {F} root(en:state 64 F)written second depth:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
query_sound root en written second (query_check depth).
Proof.
intros M Base Order.
assert(Leaves:query_sound root en written second terminal_query).
{ intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
exact(query_leaf_pair s t f args body ls rt r written second (path_mapped _ _ _ _ M At)
(eq_trans(path_base_address _ _ _ _ At)Base) Order Ch Enter Layout Pair Run Good). }
induction depth as[|depth IH];intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
- exact(Leaves _ _ _ _ _ _ _ _ _ Ch At Here Enter Layout Pair Run Good).
- destruct(next_query depth f Ch)as[Leaf|Desc].
+ exact(Leaves _ _ _ _ _ _ _ _ _ Leaf At Here Enter Layout Pair Run Good).
+ pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At)Enter)as Id.
rewrite <-Id in Desc;exact(query_control root en written second (query_check depth) M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good).
Qed.
End Qz1e6f.

Module Qz1e70.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1e12 Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e60 Qz1e5f Qz1e6f Qz1e14 Qz1e13 Qz1d92 Qzee6 Qz2f0 Qz97e Qz975 Qz5f Qz5db Qz5d9 Qz1e5e.
Definition registered_query_body {F} b(e:state 64 F)written second:=
(forall v,reached b e(function_body guestFn_htab_set)v ->query_setter_registration v written second) /\
(forall v hp a d,reached b e(function_body guestFn_get_code)v ->heap_ptr_at v hp ->
instance_group v hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->code_peer_catalog v written second a d).

Theorem query_gate_layout {F}(start parent gate e:state 64 F)written second f b:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body parent ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate b e ->account_query f=true ->b=bodyof f ->
registered_query_body b e written second ->query_layouts b e written second.
Proof.
intros M Base Root Constants Arena Prefix W Path Q Id (Sets & Codes).
pose proof(lreach_reached _ _ _ _ Prefix)as Begin.
pose proof(reached_trans _ _ _ _ _ _ Begin Path)as Child.
pose proof(reached_trans _ _ _ _ _ _ Root Child)as Source.
split;[|split;[exact Codes|]].
- intros v Visit;apply(registered_query_setter f e v written second Q (path_code _ _ (proj1 M) _ _ Source));
[rewrite <-Id;exact Visit|exact(Sets _ Visit)].
- intros v z hp cell out Visit Pv H Low High E Flow.
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as ToV.
assert(Floor:pointer_property(above_floor(w2n cell+8))v).
{ destruct Pv as(h & a & d & P & _ & Cap & _);unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exists hp;auto. }
refine(initialized_witness_word start parent gate v z written cell out M Base Root Prefix W ToV Low Floor _ E Flow).
exact(witness_decoder_from_arenas start v cell M Base Constants (reached_trans _ _ _ _ _ _ Source Visit) Floor
(fun x V=>Arena _ (reached_trans _ _ _ _ _ _ Child (reached_trans _ _ _ _ _ _ Visit V)))).
Qed.
End Qz1e70.

Module Qz1e71.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzdb Qz3 Qz18f1 Qz1 Qzd57 Qz17 Qzc30 Qz2ff Qz50 Qz7e Qze51 Qz16f0 Qzd6c Qz1172 Qz5 Qz9fd Qz6b0 Qz162 Qz889 Qz4b.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Definition committed_account_row:=Build_record_table 16 20 24 32.

Theorem commit_jset_reaches_account_setter {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->
exists inside last v hp row key value,
reached commit en table_set inside /\evaluate(table_set,inside)=(Some(panSem.Return v),last) /\
state_frame t=state_frame last /\R inside /\reusable_instance_ready inside hp row /\
heap_ptr_at inside hp /\w2n hp<=w2n heap_limit /\
gas_cell inside tx 16=Word(table_address row) /\
has_word inside(strlit "t")(table_address row) /\has_word inside(strlit "key")key /\
has_word inside(strlit "value")value /\
(forall a,w2n heap_limit<=w2n a ->memory inside a=memory s a).
Proof.
intros R Map Layout Before After Log Cap Visit Run.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(runtime_jset_prepares_table_store commit en s t bs pl rows n bo arr tx log builder msg fence first
tab key value ret Map Layout Before After Log Cap T K V Visit Run)
as(inside & last & v & Seen & Eval & End & Live & Table & Key & Value & Old & High).
pose proof(eq_trans(Old 16 ltac:(lia))Field)as Fld.
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
committed_account_row tab Live ltac:(unfold committed_account_row;cbn[tx_rows List.In];tauto)Fld)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exists inside,last,v,hp,row,key,value;repeat first[assumption|split].
Qed.

Theorem returning_commit_jset_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->
memory t a=memory s a.
Proof.
intros Map Layout Before After Log Cap Visit Run High.
destruct(commit_jset_reaches_account_setter en s t bs pl rows n bo arr tx log builder msg fence first
ret Map Layout Before After Log Cap Visit Run)
as(inside & last & v & hp & row & key & value & Seen & Eval & End & _ & Ready & Heap & Fit & _
& Table & Key & Value & Older).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(reusable_set_high inside last hp row key value v Ready Heap Fit
(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
End Qz1e71.

Module Qz1e72.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP guest_table f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem observed_commit_return {F}(en t:state 64 F)(P:state 64 F->Prop) ret:
mapped en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
(forall s z,state_frame z=state_frame s ->P s ->P z) ->
(forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros Map Run Lift Same Step Start;pose proof(proj1 Map)as Code.
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
apply(Lift v (state_frame v)eq_refl).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step jset u v value(or_introl eq_refl) Visit Eval(Lift (state_frame u)u eq_refl Inv)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step clear_storage u v value(or_intror eq_refl) Visit Eval(Lift (state_frame u)u eq_refl Inv)). }
assert(Callees:forall fuel,returning_frame_calls commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(path_code _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
apply(Lift v (state_frame v)eq_refl);exact(Same u v (path_mapped _ _ _ _ Map Visit)
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B (Lift (state_frame u)u eq_refl Inv))].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl Start)).
Qed.

Import Qz1e71 Qz18bb.
Theorem registered_regular_commit_cells {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away Before After IxLo FloorLo J Cap Init Rows Run.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence /\reg s /\forall a,watch a ->memory s a=memory en a).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((S & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- intros a Wa;rewrite Mem;exact(W a Wa). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|intros a Wa]];transitivity(memory u a);[|exact(W a Wa)].
destruct(Cover a Wa)as[High|(b & len & O & Fit)];[|exact(Kept b len a O Fit (Away a Wa))].
refine(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value a
Map _ Before After _ _ Visit Eval High).
+ exact(runtime_table_restriction u bs tx msg fence first owns _ (fun b len B=>Base b len(or_introl B))(proj1 R)).
+ rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto].
+ rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init(fun _ _=>eq_refl)))).
Qed.

Theorem registered_regular_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg M Key Query Included Room Cover.
exact(registered_regular_commit_cells en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Key Query Included Room (fun a W=>or_intror(Cover a W))).
Qed.
End Qz1e72.

Module Qz1e73.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qzfb8 Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefd Qz657 Qzd6c Qz17c2 Qz51 Qz50 Qz1250 Qz5 Qz7e Qzd78 Qz9fa Qz19d.
Import lemmas.
Import Qz19f7 Qzf0b Qzd66 Qzc30 Qz183 Qz6b0 Qz889 Qzd6b Qz1627 Qze7e Qz481 Qz482 Qz1247.

Import Qz1c93 Qz316 Qz319 Qz43b Qz31c Qz31a Qz31f Qz1840 Qz5dd Qz78e Qz40a Qz1ad Qz2f4 Qz431 Qz43c Qz1233 Qz100d Qz2ff Qz1a3 Qz7e.

Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Example commit_frontier_checks:check_marks [] commit_body=true /\writes_other_heap commit_body=true /\
excludes_site mem_init_mark after_memory_init commit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1e72 Qz18a4 Qz973 Qzdd9 Qzd57 Qz18ea Qzd62 Qz46 Qz18f8 Qz18f3 Qzd6b Qzdb Qz464 Qzd68 Qz67e Qzf0b.
Definition commit_registration {F}(en:state 64 F)written second:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Qz18f3.commit_rows en tx fence /\has_word en(strlit "addr")key /\owned_query 20 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
w2n msg+176<=w2n packet /\creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\
w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.

Theorem commit_preserves_pair {F}(en t:state 64 F)written second rv:
mapped en ->w2n written<=w2n second ->
authorization_tables en written second ->commit_registration en written second ->
evaluate(commit_body,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Order Pair Reg Run;destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Reg hp a d H Group)as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first
& packet & stop & owns & key & R & Rows & Key & Owned & Included & Room & (J & JC) & Bounds & Before & Cover).
destruct Bounds as(BL & LB & BA & AT & AF).
set(watch:=fun cell=>exists row c k,List.In row [auth_row written a;auth_row second d] /\
instance_segments row c k /\contained_word c k cell).
assert(Protected:forall cell,watch cell ->exists b len,owns b len /\contained_word b len cell).
{ intros cell(row & c & k & I & Seg & (Lo & Hi));destruct(Cover row I c k Seg)as(b & len & O & L & U).
exists b,len;split;[exact O|unfold contained_word;lia]. }
assert(Away:forall cell,watch cell ->~(w2n log<=w2n cell<w2n log+journal_bytes)).
{ intros cell(row & c & k & I & Seg & (Lo & Hi)).
pose proof(proj1(instance_span en hp row c k (proj1(proj1 Group row I)) Seg))as Low.
destruct I as[<-|[<-|[]]];cbn [auth_row table_address]in Low;lia. }
destruct(registered_regular_commit en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key rv
M Key Owned Included Room Protected Away BL ltac:(lia) ltac:(lia) ltac:(lia) J JC R Rows Run)as(_ & (Final & _) & Keep).
destruct commit_frontier_checks as(Mark & Pure & No).
destruct Final as(top & os & fs & ws0 & Ptr & Al & Max & _).
assert(Init:allocated_through(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(resuming_marked_heap_floor _ _ _ _ _ (proj1 M) Mark Pure No Init Run Logic.I)as(h & P & Size).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);apply(group_data_frame en t hp top _ _ Group(proj1 Size) D B).
intros row c k cell I Seg In;apply Keep;exists row,c,k;auto.
Qed.
End Qz1e73.

Module Qz1e74.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qzee6 Qz31a Qz40a.
Import Qz1e5f.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Import Qz1c87 Qzde9 Qz1e6f Qz1e73 Qz4c1 Qz866.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Example authorization_getter_check:invariant_check pure_statement(query_check 5)getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_getter_pair {F}(en t:state 64 F)written second rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->authorization_tables en written second ->
query_layouts getter en written second ->evaluate(getter,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Base Order Pair (Sets & Codes & Witness) Run.
refine(mapped_lexical_check getter en (fun v=>authorization_tables v written second) pure_statement(query_check 5) M
(fun x y _=>pair_same_data x y written second Order) _ _ authorization_getter_check _ t Pair Run Logic.I).
- intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(pair_same_data x z written second Order(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 M)Lex)Ev) D B Live).
- intros q f xs Ch Here x b ls rt o z Path Live Ent E Flow;pose proof(lreach_reached _ _ _ _ Path)as Visit.
refine(checked_query_pair getter en written second 5 M Base Order f q xs x b ls rt o z Ch Visit Here Ent _ Live E Flow).
pose proof(call_lift _ _ _ _ _ _ _ _ _ Visit Here Ent _ _ (reached_root _ _))as Enter.
split;[intros v V;exact(Sets _ (reached_trans _ _ _ _ _ _ Enter V))|split].
+ intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Enter V)).
+ intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Enter V)).
Qed.

Definition nonce_family:=Eval vm_compute in grow_preparation 14 [strlit "increment_nonce"].
Definition nonce_member f:=existsb(fun k=>bool_decide(f=k))nonce_family.
Example nonce_avoids_evm:forallb(excluded_entry raises_evm nonce_member)(functions guestAst)=true /\excludes_site raises_evm nonce_member nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem nonce_preserves_pair {F}(en t:state 64 F)written second r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->authorization_tables en written second ->
(forall x,reached nonce en getter x ->query_layouts getter x written second) ->
(forall x,reached nonce en commit x ->commit_registration x written second) ->
evaluate(nonce,en)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Base Order Pair Get Commit Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(returning_increment_nonce_frame en t rv (fun v=>authorization_tables v written second) M Pair _ _ _ _ _ Run).
+ intros x z E;change(authorization_tables (state_frame x) written second ->authorization_tables (state_frame z) written second);now rewrite E.
+ intros x z v At Live E;exact(returned_getter_pair x z written second v (path_mapped _ _ _ _ M At)
(eq_trans(path_base_address _ _ _ _ At)Base) Order Live (Get x At) E).
+ intros x At(h & a & d & H & A & Cap & _);eauto.
+ intros x z h top At Live Fr.
refine(authorization_tables_frame x z written second h top Live (table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi) Order).
+ intros x z v At Live E;exact(commit_preserves_pair x z written second v (path_mapped _ _ _ _ M At)Order Live (Commit x At)E).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (nonce,en)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach _ _ (proj1 nonce_avoids_evm) nonce en _ _ (proj1 M)(proj2 nonce_avoids_evm) At)as Bad;discriminate Bad.
Qed.
End Qz1e74.

Module Qz1e75.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz18f8 Qz18bb.
End Qz1e75.

Module Qz1e76.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz18f8 Qz18bb.
Import Qz1a64 Qze55 Qze1d Qz15ee.
Lemma linked_journal_target {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s h ->heap_ptr_at t top ->
w2n h<=w2n top ->owns log journal_bytes ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->linked_transaction_target s dst ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t h log ->
linked_transaction_target t dst.
Proof.
intros(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) H T Span Own Member Field Strong Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as <-.
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Addr:table_address q=dst)by(congruence).
pose proof(Strong hp q Hp Addr Rq)as Ready.
assert(After:truncate_row t top q).
{ eapply raise_row_bound;[|exact Span].
apply(truncate_row_segments s t hp q (conj Rq Ready) Dom Byte).
intros b len a Seg [Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold segment_apart in Far;lia. }
intros p row Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as <-.
assert(row=q)by(apply(reusable_address_unique t top top row q Item (proj1 After));congruence).
subst row;exact(proj2 After).
Qed.
End Qz1e76.

Module Qz1e77.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz1e75 Qz18f8.
Import Qz1e76 Qz1a64 Qz1a65.
Theorem registered_mutable_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->linked_transaction_target s dst ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg Ms Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Member Off Slot Mut Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(returning_jset_writer jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value (reached_root _ _) Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Jown Nm Dom Byte Write)as Ren.
assert(Strong:linked_transaction_target en dst).
{ exact(linked_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) Ptr Top (proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(registered_transaction_linked_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base (path_mapped _ _ _ _ Ms Visit) Ren Member Mut Strong Field (proj1 Query)(proj2 Query) T K V Exec)as(_ & RF & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Qz1e77.

Module Qz1e78.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59.
Import Qz1615 Qz17e Qz170f.
Import Qz17ab Qz17a8 Qz17ad Qz1619 Qz464 Qz65a Qz51 Qzf0b Qz99a Qz6b7 Qz2f5.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
Import Qz1633 Qz1626 Qz17af Qz17aa Qz17a7 Qz1638 Qz17a9 Qz1622 Qz163b Qz15f1 Qz1618 Qz1639 Qz1640.
End Qz1e78.

Module Qz1e79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz162 Qz4b Qz843 Qze5 Qz46 Qzefc Qz17e Qza4 Qz9fd Qz67b Qze1d Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_key_child_rows {F}(s t:state 64 F) floor child a b buf ret :
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=scratchStart ->
(forall r, r=a \/ r=b ->forall base len,instance_segments r base len ->segment_apart buf 64 base len) ->
frame_record child ->child_access_rows s floor child a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->child_access_rows t floor child a b.
Proof.
intros C Buf High ApartBuf (Low & End & _) (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
destruct(storage_key_range s t buf ret C Buf ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia) Run)as(_ & W).
assert(P:forall r,(r=a \/ r=b) ->truncate_row s floor r ->truncate_row t floor r).
{ intros r Bound R;apply(truncate_row_segments s t floor r R D Bt).
intros base len addr Seg (Lo & Hi);specialize(ApartBuf r Bound base len Seg);unfold segment_apart in ApartBuf;apply W;lia. }
assert(H:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply W;right;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_access_rows;rewrite !H by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a (or_introl eq_refl) Ra)(conj(P b (or_intror eq_refl) Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qz1e79.

Module Qz1e7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz162 Qz4b Qz843 Qze5 Qz46 Qzefc Qz17e Qza4 Qz9fd Qz67b Qze1d Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz6b0 Qzefa Qzdb Qzf0b Qzeff Qz6af Qz183 Qzc30 Qz19d.
Lemma owned_segments_apart_child_rows {F}(s:state 64 F)bs tx msg fence first owns child floor a b:
runtime_tables_owning s bs tx msg fence first owns ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
forall r, r=a \/ r=b ->forall buf count base len, owns buf count ->instance_segments r base len ->segment_apart buf count base len.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.

inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(reusable_address_unique s floor h a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor h b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

intros r [->| ->] buf n base len Own Seg.
- rewrite Aeq in Seg;exact(proj2(proj1 Group account Ia) buf n base len Own Seg).
- rewrite Beq in Seg;exact(proj2(proj1 Group storage Ib) buf n base len Own Seg).
Qed.
Import Qz1e79.
Theorem owned_storage_key_child_rows {F}(s t:state 64 F) bs tx msg fence first owns child floor a b buf ret :
runtime_tables_owning s bs tx msg fence first owns ->owns buf 64 ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
frame_record child ->child_access_rows s floor child a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->child_access_rows t floor child a b.
Proof.
intros Group Own Ac St C B Fr Rows Run.
pose proof Group as(h & os & fs & ws & Hp & Al & Limit & Bs & Tx & Fence & Top & First & Gb & Gt & Or & Tr & Wr & Gr & Unique & Bounds).
pose proof(Bounds buf 64 Own)as(_ & _ & End).
apply(storage_key_child_rows s t floor child a b buf ret C B);[change(w2n heap_limit)with scratchStart in Limit;lia| |exact Fr|exact Rows|exact Run].
intros r One base len Seg;exact(owned_segments_apart_child_rows s bs tx msg fence first owns child floor a b Group Rows Ac St r One buf 64 base len Own Seg).
Qed.
End Qz1e7a.

Module Qz1e7b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz162 Qz4b Qz843 Qze5 Qz46 Qzefc Qz17e Qza4 Qz9fd Qz67b Qze1d Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzdea Qzf0b Qz1e7a Qz1a70 Qzdd9 Qzd57 Qz9f7 Qzf4e.
Theorem journal_prefix_child_rows {F}(s t:state 64 F)bs tx msg fence first owns child floor a b hp top log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->owns log journal_bytes ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
frame_record child ->child_access_rows s floor child a b ->w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->child_access_rows t hp child a b.
Proof.
intros Group Ptr Own Ac St (Low & End & Al) Rows Limit Dom Byte Frame.
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
pose proof Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds log journal_bytes Own)as(_ & _ & LogEnd).
destruct At as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(P:forall r,(r=a \/ r=b) ->truncate_row s hp r ->truncate_row t hp r).
{ intros r One R;apply(truncate_row_segments s t hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros base len addr Seg (Lo & EndWord).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
pose proof(owned_segments_apart_child_rows s bs tx msg fence first owns child floor a b Group Rows Ac St r One log journal_bytes base len Own Seg)as Sep.
unfold segment_apart in Sep;apply Frame;[left;lia|lia]. }
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Frame;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Hi,Limit;[right;lia|lia]. }
unfold child_access_rows;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a (or_introl eq_refl) Ra)(conj(P b (or_intror eq_refl) Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qz1e7b.

Module Qz1e7c.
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
Import Qz17 Qz7f Qz183 Qz161 Qz68b Qz19d Qz49 Qz63 Qz46 Qz51 Qz464 Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4b Qz4d.
Import Qz45 Qzdd6.
Import Qzdd7 Qz3c.
Import Qzc2c Qz15f Qz14f Qzddc Qz162 Qz93 Qz17e Qza4 Qzdd8.

Import Qzdd9 Qzddd Qz196.
Import Qzdde Qz9b4.
Import alignment.
Import Qzddf Qz162d Qz1418.
Definition journal_delete_call:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Theorem returning_jdel_writer_frame {F} root(start s t:state 64 F)hp log tab key n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
reached root start (function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en fin rv next,reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros M H Fit Bound J Cap T K N At Run.
destruct(jdel_publication_layout root start s t hp log ret M H Fit Bound J Cap At Run)
as[Same|(z & last & next & Site & Pub & Frame & Al & Size & G & D & B & Mem & L)];[left;exact Same|right].
destruct(returning_sequence journal_increment (Seq journal_delete_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_delete_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_delete_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),T,K in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(function_body guestFn_htab_del)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next;refine(conj SiteEn(conj Ev(conj Frame(conj eq_refl(conj eq_refl(conj Al(conj Size(conj _(conj D(conj B Mem)))))))))).
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End Qz1e7c.

Module Qz1e7d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz162 Qz4b Qz843 Qze5 Qz46 Qzefc Qz17e Qza4 Qz9fd Qz67b Qze1d Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzdea Qzf0b Qz1e7a Qz1a70 Qzdd9 Qzd57 Qz9f7 Qzf4e.
Import Qz1e7b Qz17 Qz7e Qz19d Qz2ff Qz1a3 Qz50 Qzf4b Qzddf Qz1e7c Qz1644 Qz1646 Qz1639 Qz1614.
Import Qzd6c Qz17b3 Qz9fa.
Section Journal.
Context {F}(s t:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(child tab hp log:word 64)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:frame_record child.
Hypothesis Group:runtime_tables_owning s bs tx msg fence first owns.
Hypothesis Ptr:heap_ptr_at s hp.
Hypothesis Own:owns log journal_bytes.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Hypothesis T:has_word s(strlit "t")tab.
Context (floor:word 64)(a b row:table_instance).
Hypothesis Seed:child_access_rows s floor child a b.
Hypothesis Target:table_address row=tab.
Hypothesis Ready:reusable_instance_ready s hp row.
Hypothesis ApartA:apart_from(instance_segments a)row.
Hypothesis ApartB:apart_from(instance_segments b)row.
Hypothesis ApartLog:apart_from(fun p size=>p=log /\size=journal_bytes)row.
Local Lemma journal_live_limits:w2n hp<=w2n heap_limit /\w2n log+journal_bytes<=dimword 64.
Proof.
destruct Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Bounds log journal_bytes Own)as(_ & _ & Bound);pose proof(w2n_lt hp);lia.
Qed.
Local Lemma write_prepared_rows en last rv top count:
mapped en ->has_word en(strlit "t")tab ->w2n hp<=w2n top<=w2n heap_limit ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord count) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
((exists k v,has_word en(strlit "key")k /\has_word en(strlit "value")v /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),last)) \/
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),last)) ->child_access_rows last hp child a b.
Proof.
intros Mapped Tab (Grow & Hi) G D B W E.
pose proof(journal_prefix_child_rows s en bs tx msg fence first owns child floor a b hp top log Group Ptr Own Ac St Fr Seed Hi D B W)as R.
pose proof(journal_prefix_reusable_row s en hp top log row Ready ApartLog Grow D B W)as Live.
assert(H:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
rewrite <-Target in Tab;exact(rollback_table_child_rows en last hp top child a b row rv R Fr Grow Live ApartA ApartB H Hi Mapped Tab E).
Qed.
Theorem prepared_jset_child_rows key value:has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->child_access_rows t hp child a b.
Proof.
intros Key Value Run;destruct journal_live_limits as(Fit & Bound).
destruct(returning_jset_writer_frame _ s s t hp log tab key value ret M Ptr Fit Bound J Cap T Key Value(reached_root _ _)Run)as(en & last & rv & top & n & At & E & Frame & _ & Tab & K & V & _ & Size & _ & G & D & B & W).
apply(rollback_rows_same_heap last t hp child a b(f_equal (@memory _ _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)).
apply(write_prepared_rows en last rv top _ (path_mapped _ _ _ _ M At)Tab Size G D B W);left;exists key,value;auto.
Qed.


End Journal.
End Qz1e7d.

Module Qz1e7e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz162 Qz4b Qz843 Qze5 Qz46 Qzefc Qz17e Qza4 Qz9fd Qz67b Qze1d Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzdea Qzf0b Qz1e7a Qz1a70 Qzdd9 Qzd57 Qz9f7 Qzf4e.
Import Qz1e7b Qz17 Qz7e Qz19d Qz2ff Qz1a3 Qz50 Qzf4b Qzddf Qz1e7c Qz1644 Qz1646 Qz1639 Qz1614.
Import Qzd6c Qz17b3 Qz9fa.
Import Qz1e7d Qz1643 Qz161f Qz15e6 Qzefa Qz1612.


Section JournalEntry.
Context {F}(s t:state 64 F)(bs tx hp log buf msg fence first child tab kind:word 64)(outer:table_instance)(rows:list table_instance)(owns:word 64->N->Prop)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:frame_record child.
Hypothesis Group:runtime_tables_owning s bs tx msg fence first owns.
Hypothesis Tx:owns tx 72.
Hypothesis Log:owns log journal_bytes.
Hypothesis Reg:forall r,List.In r rows ->forall b n,instance_segments r b n ->owns b n.
Hypothesis Dir:transaction_storage_directory s tx hp log buf outer rows.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis Known:known_journal_table s tx(table_address outer)rows tab kind.
Hypothesis T:has_word s(strlit "t")tab.


End JournalEntry.
End Qz1e7e.

Module Qz1e7f.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qzd6b Qzd68.
Import Qzd77.
Import Qz154 Qzd78 Qzdec Qzdeb Qzd6c Qzdea Qz9fa Qz2bf Qzded Qz5d3 ProtectedGlobal Qz2f5.
Import Qze49 Qze1e Qze48 Qz161 Qze15 Qze1d.
Import Qze5 Qzefa Qzefc Qzefe Qz843.
Import Qzf0b Qz1a70 Qz17ad Qz2ff Qzf4e.
Import Qzf0c.
Theorem destroy_mark_child_rows {F}(start s t:state 64 F)bs tx msg fence first owns child ret:
mapped start ->reached(function_body guestFn_destroy_storage) start(function_body guestFn_htab_set)s ->
runtime_tables_owning s bs tx msg fence first owns ->frame_record child ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
nested_child_rows s child -> evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->nested_child_rows t child.
Proof.
intros M Visit Group Fr Ac St (floor & a & b & Bound & Rows) Run.
pose proof Group as(hp & os & fs & ws & Ptr & Al & Lim & Bs & Tx & Fence & Top & First & Gb & Ts & O & T & W & Gr & Unique & Bounds).
destruct(clear_storage_set_operands start s tx(proj1 M)Visit Ts)as(tab & addr & _ & Field & Tab & Key & Val).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
exists hp,a,b;split;[exact Bound|].
apply(owned_nonwarm_set_child_rows s t bs tx msg fence first owns child hp a b transaction_fields (Build_record_table 24 52 56 32) tab addr (n2w 1) ret Group Ptr At Fr Ac St);[discriminate|unfold owner_rows,tx_rows;cbn;tauto|exact Field|exact(path_mapped _ _ _ _ M Visit)|exact Tab|exact Key|exact Val|exact Run].
Qed.
End Qz1e7f.
