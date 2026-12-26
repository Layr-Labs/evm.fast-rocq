From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0021 ProofBatch0005 ProofBatch0029 ProofBatch0047 ProofBatch0002 ProofBatch0012 ProofBatch0031 ProofBatch0038 ProofBatch0011 ProofBatch0004 ProofBatch0020 ProofBatch0010 ProofBatch0030 ProofBatch0059 ProofBatch0040 ProofBatch0001 ProofBatch0035 ProofBatch0042 ProofBatch0049 ProofBatch0032 ProofBatch0028 ProofBatch0044 ProofBatch0037 ProofBatch0023 ProofBatch0033 ProofBatch0036 ProofBatch0026 ProofBatch0008 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0007 ProofBatch0027 ProofBatch0009 ProofBatch0025 ProofBatch0041 ProofBatch0046 ProofBatch0051 ProofBatch0052 ProofBatch0050 ProofBatch0043 ProofBatch0022 ProofBatch0039 ProofBatch0045 ProofBatch0053 ProofBatch0058 ProofBatch0034 ProofBatch0054 ProofBatch0048 ProofBatch0055 ProofBatch0056 ProofBatch0017.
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
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1080.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.
Import Qz107f Qz5fd.
Lemma receipt_data_call {F} (s u:state 64 F) dest src size p:
mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->
exists bytes,has_word u(strlit "w")(n2w bytes) /\1<=bytes /\w2n p+bytes<=string_frontier p /\
globals u=globals s /\older_words s u (w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end;cbn in *;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")n)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(completed_bytes_output entry z p n val M Base Nn Fit Run)as(k & Lo & Bound & -> & G & Mem).
exists k;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Lo|split;[exact Bound|split;[exact G|split;[intros a Low;apply Mem;left;exact Low|]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz1080.

Module Qz1081.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.
Import Qz5fd.
Lemma receipt_fixed_call {F} (s u:state 64 F) dest src width p:
mapped s ->eval s dest=Some(ValWord p) ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[dest;src;Const(n2w width)],s)=(None,u) ->
has_word u(strlit "w")(n2w(1+width)) /\w2n p+(1+width)<=heapEnd+31 /\
globals u=globals s /\unchanged_around_bytes s u (w2n p)(1+width) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Width Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;lia).
destruct(access_string_output entry z p _ val M Base Nn ltac:(rewrite Id;exact Width) Fit Run)as(R & Bound & G & Mem).
rewrite Id in R,Bound,Mem;subst val;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Bound|split;[exact G|split;[exact Mem|]]];intros k K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) ;congruence.
Qed.
End Qz1081.

Module Qz1082.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.
Import Qz5fd.
Import Qz1b Qz1081 Qz18 Qz6aa.
Definition log_entry_body:=match first_loop(function_body guestFn_encode_logs)with Some(_,p)=>p|None=>Skip end.
Definition topic_source:exp 64:=Op asm.Add[panLang.Load One(Op asm.Add[loc "log";Const(n2w 8)]);Panop Mul[loc "j";Const(n2w 32)]].
Definition topic_write:=width_call(strlit "rlp_encode_bytes")[loc "t";topic_source;Const(n2w 32)].
Definition topic_step:=Seq topic_write(Seq(Assign Local(strlit "t")(Op asm.Add[loc "t";loc "w"]))(Assign Local(strlit "j")(increment(strlit "j")(n2w 1)))).
Definition topic_guard:=Cmp asm.Less(loc "j")(loc "nt").


Definition topic_cursor {F}(start s:state 64 F) base limit:=
mapped s /\ exists ptr,has_word s(strlit "t")ptr /\ base<=w2n ptr<=limit /\
globals s=globals start /\(forall a,w2n a+8<=base ->memory s a=memory start a) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma written_topic_cursor {F}(start s u:state 64 F) base limit:
heapEnd+31<=limit ->limit+128<dimword 64 ->topic_cursor start s base limit ->
evaluate(topic_step,s)=(None,u) ->topic_cursor start u base limit.
Proof.
intros Max Fit (M & p & P & Bound & G & Mem & Local) Run.
destruct(seq_done _ _ _ _ Run)as(x & Call & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Advance & Inc).
destruct(receipt_fixed_call s x (loc "t") topic_source 32 p M P ltac:(lia) ltac:(lia) Call)as(W & End & Gx & Writes & Kept).
assert(Px:has_word x(strlit "t")p)by(unfold has_word;rewrite Kept by discriminate;exact P).
destruct(assignment_state _ _ _ _ Advance)as(v & Read & ->);cbn [eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
destruct(assignment_state _ _ _ _ Inc)as(z & _ & ->).
split;[exact(mapped_preserved _ _ _ _ Run M)|exists(p+n2w 33)%w].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite frame_slot_offset by lia;lia|split;[exact(eq_trans Gx G)|split]].
- intros a A;change(memory x a=memory start a);rewrite Writes by(left;lia);apply Mem,A.
- intros k Kt Kj Kw;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem completed_log_topics {F}(s t:state 64 F) p limit:
mapped s ->has_word s(strlit "t")p ->w2n p<=limit ->heapEnd+31<=limit ->limit+128<dimword 64 ->
evaluate(While topic_guard topic_step,s)=(None,t) ->topic_cursor s t (w2n p) limit.
Proof.
intros M P Bound Max Fit;apply(normal_while_invariant(fun u=>topic_cursor s u (w2n p) limit) topic_guard topic_step).
- reflexivity.
- intros;assumption.
- intros; eapply written_topic_cursor;eassumption.
- split;[exact M|exists p;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
End Qz1082.

Module Qz1083.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.
Import Qz5fd.
Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18 Qz1082.
Definition copy_width k src:prog 64:=Assign Local(strlit k)(Op asm.Add[loc src;loc "w"]).
Lemma copy_width_effect {F} k src(s t:state 64 F) p n:has_word s(strlit src)p ->
has_word s(strlit "w")(n2w n) ->evaluate(copy_width k src,s)=(None,t) ->
t=set_var(strlit k)(ValWord(p+n2w n)%w)s.
Proof.
intros P W E;destruct(assignment_state _ _ _ _ E)as(v & Read & ->);cbn [eval OPT_MMAP loc]in Read;rewrite P,W in Read.
change(Some(ValWord(p+(n2w n+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-;reflexivity.
Qed.
Definition log_field n:=panLang.Load One(Op asm.Add[loc "log";Const(n2w n)]).
Definition finish_at a b:=width_call(strlit "rlp_finish_list")[loc a;loc b].
Definition log_data:=width_call(strlit "rlp_encode_bytes")[loc "r";log_field 24;log_field 32].
Definition finish_log_row:=Seq(finish_at "tstart" "t")(Seq(copy_width "r" "tstart")
(Seq log_data(Seq(copy_width "r" "r")(Seq(finish_at "q" "r")(Seq(copy_width "q" "q")
(Assign Local(strlit "i")(increment(strlit "i")(n2w 1)))))))).
Fixpoint after_loop(p:prog 64):option(prog 64):=match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>after_loop q
|Seq(While _ _) q=>Some q
|Seq _ q=>after_loop q|_=>None end.


Theorem finished_log_row {F}(s t:state 64 F) row topics endp:
mapped s ->has_word s(strlit "q")row ->has_word s(strlit "tstart")topics ->has_word s(strlit "t")endp ->
w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp<=heapEnd+40 ->
evaluate(finish_log_row,s)=(None,t) ->
exists q,has_word t(strlit "q")q /\w2n row<=w2n q<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n row).
Proof.
intros M Q T E R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(seq_done _ _ _ _ Run)as(a & Finish & Tail);destruct(seq_done _ _ _ _ Tail)as(b & Inc & Tail2).
destruct(receipt_finish_call s a (loc "tstart")(loc "t") topics endp M T E R1 ltac:(lia) Finish)as(n & Wa & N & End & Ga & A & La).
assert(Ta:has_word a(strlit "tstart")topics)by(unfold has_word;rewrite La by discriminate;exact T).
pose proof(copy_width_effect "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in *.
assert(B:has_word b(strlit "r")pa)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply frame_slot_offset;lia).
assert(Qb:has_word b(strlit "q")row)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(seq_done _ _ _ _ Tail2)as(c & Data & Tail3);destruct(seq_done _ _ _ _ Tail3)as(d & Inc2 & Tail4).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Finish M).
destruct(receipt_data_call b c (loc "r")(log_field 24)(log_field 32) pa Ma B ltac:(lia) Data)as(k & Wc & K & Bound & Gc & C & Lc).
unfold string_frontier in Bound.
assert(Rc:has_word c(strlit "r")pa)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in *.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply frame_slot_offset;lia).
assert(Rd:has_word d(strlit "r")pc)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:has_word d(strlit "q")row)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(seq_done _ _ _ _ Tail4)as(e & Compact & Tail5);destruct(seq_done _ _ _ _ Tail5)as(f & Inc3 & Inc4).
destruct(receipt_finish_call d e (loc "q")(loc "r") row pc (mapped_preserved _ _ _ _ Data Ma) Qd Rd ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Qe:has_word e(strlit "q")row)by(unfold has_word;rewrite Le by discriminate;exact Qd).
pose proof(copy_width_effect "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(assignment_state _ _ _ _ Inc4)as(z & _ & ->).
exists(row+n2w h)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite frame_slot_offset by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
intros addr Low;change(memory e addr=memory s addr);rewrite Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia.
Qed.
End Qz1083.

Module Qz1084.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Theorem completed_log_row {F}(s t:state 64 F) q:
mapped s ->has_word s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(log_entry_body,s)=(None,t) ->
exists next,has_word t(strlit "q")next /\w2n q<=w2n next<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n q).
Proof.
intros M Q Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(normal_decl _ _ _ _ _ _ Run)as(logval & z & _ & Run1 & ->).
destruct(normal_decl _ _ _ _ _ _ Run1)as(r & z1 & Read & Run2 & ->).
set(u:=set_var(strlit "log")logval s)in *.
assert(Qu:has_word u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(increment_eval _ _ _ _ Qu)in Read;injection Read as <-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in *.
assert(R:w2n r=w2n q+9)by(unfold r;apply frame_slot_offset;lia).
destruct(normal_bind _ _ _ _ _ _ _ Run2)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & Tail & ->).
change(OPT_MMAP(eval b)[loc "r";log_field 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:has_word b(strlit "r")r)by(unfold b;at_words).
cbn [OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(log_field 0))as[src|]in Args;[|discriminate Args];injection Args as <-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with (code b) in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")r)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(access_string_output entry mid r (n2w 20) val M D Nn ltac:(change(9<=20<=55);lia) ltac:(lia) Call)as(Val & Fit & G & W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in *.
destruct(seq_done _ _ _ _ Tail)as(d & Advance & Decl).
assert(Rc:has_word c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:has_word c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(copy_width_effect "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in *.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply frame_slot_offset;lia).
destruct(normal_decl _ _ _ _ _ _ Decl)as(v & z2 & V & Decl2 & ->);assert(Vr:has_word d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as <-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in *.
destruct(normal_decl _ _ _ _ _ _ Decl2)as(v & z3 & V & Decl3 & ->).
assert(Re:has_word e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(increment_eval _ _ _ _ Re)in V;injection V as <-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in *.
destruct(normal_decl _ _ _ _ _ _ Decl3)as(nt & z4 & _ & Decl4 & ->).
destruct(normal_decl _ _ _ _ _ _ Decl4)as(j & z5 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq(While topic_guard topic_step)finish_log_row,head)=(None,z5))in Both.
destruct(seq_done _ _ _ _ Both)as(v & Loop & Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply frame_slot_offset;lia).
assert(Hp:has_word head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:has_word head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:has_word head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(mapped_preserved _ _ _ _ Call M).
destruct(completed_log_topics head v ptr (heapEnd+40) Mh Hp ltac:(lia) ltac:(lia) ltac:(lia) Loop)
as(Mv & endp & End & Interval & Gv & Mem & Local).
assert(Qv:has_word v(strlit "q")q)by(unfold has_word;rewrite Local by discriminate;exact Hq).
assert(Tv:has_word v(strlit "tstart")ts)by(unfold has_word;rewrite Local by discriminate;exact Ht).
destruct(finished_log_row v z5 q ts endp Mv Qv Tv End ltac:(lia) ltac:(lia) ltac:(lia) Finish)as(next & Result & Bound & Gz & Old).
exists next;split;[repeat (apply leave_word;[discriminate|]);exact Result|split;[exact Bound|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by lia;change(memory mid a=memory s a);apply W;left;lia.
Qed.
End Qz1084.

Module Qz1085.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import ast.
Definition bloom_bits:=match first_loop(function_body guestFn_add_to_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_guard:=Cmp asm.Less(loc "idx")(Const(n2w 6)).


Lemma bloom_bit_frame {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(bloom_bits,s)=(None,t) ->has_word t(strlit "bloom")bloom /\older_words s t (w2n bloom).
Proof.
intros B Fit Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(bit & z & _ & Run1 & ->).
destruct(normal_decl _ _ _ _ _ _ Run1)as(index & z1 & _ & Run2 & ->).
destruct(normal_decl _ _ _ _ _ _ Run2)as(byte & z2 & Shift & Run3 & ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in * end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn [eval loc]in Shift;unfold u in Shift;cbn [set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct index as[[w]| |];try discriminate Shift;injection Shift as <-.
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=2305843009213693951)by(unfold offset;rewrite w2n_lsr;change(w2n w/8<=2305843009213693951);pose proof(w2n_lt w)as Bound;change(w2n w<18446744073709551616)in Bound;lia).
destruct(normal_decl _ _ _ _ _ _ Run3)as(bv & z3 & _ & Stage & ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_done _ _ _ _ Stage)as(a & Store & Advance);destruct(assignment_state _ _ _ _ Advance)as(v & _ & ->).
assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:has_word head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn [eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite <-(n2w_w2n offset)at 1;apply frame_slot_offset;lia).
destruct(byte_write_range _ _ _ _ _ (w2n bloom+w2n offset) 1 Addr ltac:(lia) Store)as(L & _ & W).
split;[repeat (apply leave_word;[discriminate|]);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;left;lia.
Qed.
Theorem bloom_loop_frame {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(While bloom_guard bloom_bits,s)=(None,t) ->older_words s t (w2n bloom).
Proof.
intros B Fit Run;assert(Inv:has_word t(strlit "bloom")bloom /\older_words s t (w2n bloom)).
{ refine(normal_while_invariant(fun u=>has_word u(strlit "bloom")bloom /\older_words s u (w2n bloom)) bloom_guard bloom_bits eq_refl (fun _ H=>H) _ s t _ Run).
- intros u v(U & Old) E;destruct(bloom_bit_frame u v bloom U Fit E)as(V & W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End Qz1085.

Module Qz1086.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import ast.
Import Qz162 Qz1085 Qz7ce Qzb24 Qz4b Qz7cc Qz6a2 Qz3fc Qz400 Qz39b Qz7 Qz51 Qz885.
Definition bloom_digest_call := discard "keccak256"[loc "entry";loc "n";loc "h"].
Lemma bloom_digest_frame {F}(s t:state 64 F) st pad front dst n:
mapped s ->keccak_scratch_layout s st pad front ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(bloom_digest_call,s)=(None,t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M (St & Pad & Al & Ap & Sp & Pf) Nn Out Fit Room Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry z st pad dst n val (proj1 M) St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia) ltac:(pose proof(w2n_lt front);lia) Room Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem add_to_bloom_frame {F}(s t:state 64 F) hp bloom st pad front n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "n")(n2w n) ->n<dimword 64 ->has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bloom ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(hash_mark_binding _ _ _ hp ret M Heap Run)as(b & fin & Mb & Lb & Data & Alloc & End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Gb;exact Heap).
destruct(exact_allocate_binding b fin (strlit "h")(Const(n2w 32)) _ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl Alloc)as(c & last & Mc & Lc & Mem & Hc & Room & Top & Body & Last & _ & Gc).
destruct(returning_sequence bloom_digest_call _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Nc:has_word c(strlit "n")(n2w n))by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:has_word c(strlit "bloom")bloom)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:has_word c(strlit "h")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(bloom_digest_frame c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in *;pose proof(w2n_lt heap_limit);lia) Hash)as W.
assert(Bu:has_word u(strlit "bloom")bloom)by(unfold has_word;rewrite(framed_sound(strlit "bloom")bloom_digest_call eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->).
set(head:=set_var(strlit "idx")idx u)in *;assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(seq_return_after (While bloom_guard bloom_bits) _ head z ret (fun a b w E=>byte_flow_sound (While bloom_guard bloom_bits) eq_refl a b _ E) Both)as(v & Loop & Tail2).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail2)as(e & Release & R).
pose proof(mapped_preserved _ _ _ _ Hash Mc)as Mu;pose proof(mapped_preserved _ head _ _ Loop Mu)as Mv.
pose proof(release_mark_memory v e (proj1 Mv) Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(bloom_loop_frame head v bloom Bh Cap Loop a Older);change(memory u a=memory s a);rewrite W,Mem by assumption;exact(f_equal(fun x=>fst x a)Data).
Qed.
End Qz1086.

Module Qz1087.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import ast.
Import Qz162 Qz1085 Qz7ce Qzb24 Qz4b Qz7cc Qz6a2 Qz3fc Qz400 Qz39b Qz7 Qz51 Qz885.
Import Qz1086 Qz50e Qz2f5 Qz435.
Lemma stored_bloom_mark {F}(s t:state 64 F) hp:has_word s(strlit "mark")hp ->
evaluate(While bloom_guard bloom_bits,s)=(None,t) ->has_word t(strlit "mark")hp.
Proof.
intros H;apply(normal_while_invariant(fun u=>has_word u(strlit "mark")hp) bloom_guard bloom_bits eq_refl (fun _ I=>I));[|exact H].
intros u v U E;pose proof(counter_effect_sound(strlit "mark")bloom_bits 0 eq_refl u hp U)as Keep;rewrite E in Keep;cbn [effect_post]in Keep;rewrite(proj1 WORD_ADD_0)in Keep;exact Keep.
Qed.
Theorem add_to_bloom_restores_heap {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t hp.
Proof.
intros M H Fit Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & Args & Look & Mark & Alloc & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Mark with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),en)=(Some(panSem.Return val),mid))in Mark end.
rewrite evaluate_eqn in Mark;cbn [evaluate_body eval set_locals dec_clock set_clock globals]in Mark;unfold heap_ptr_at in H;rewrite H in Mark;destruct(_<=?_)in Mark;[injection Mark as <- <-|discriminate Mark].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mk:has_word b(strlit "mark")hp)by(unfold b;at_words).
destruct(exact_allocate_binding b last (strlit "h")(Const(n2w 32)) _ 32 hp ret M H Fit ltac:(vm_compute;reflexivity) eq_refl Alloc)as(c & fin & Mc & Lc & _ & _ & _ & _ & Body & _ & G & _).
assert(Kc:has_word c(strlit "mark")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;exact Mk).
destruct(returning_sequence bloom_digest_call _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Ku:has_word u(strlit "mark")hp)by(unfold has_word;rewrite(framed_sound(strlit "mark")bloom_digest_call eq_refl _ _ _ Hash Logic.I);exact Kc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->);set(head:=set_var(strlit "idx")idx u)in *.
assert(Kh:has_word head(strlit "mark")hp)by(unfold head;at_words).
destruct(seq_return_after (While bloom_guard bloom_bits) _ head z ret (fun a b w E=>byte_flow_sound (While bloom_guard bloom_bits) eq_refl a b _ E) Both)as(v & Loop & Tail2).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail2)as(e & Rel & R).
pose proof(mapped_preserved _ _ _ _ Hash Mc)as Mu;pose proof(mapped_preserved _ head _ _ Loop Mu)as Mv.
destruct(release_mark_effect v e hp (proj1 Mv)(stored_bloom_mark head v hp Kh Loop) Rel)as(_ & _ & Store).
pose proof(return_state _ _ _ _ R)as ->;unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;change(FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp));rewrite Store,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma returned_bloom_sponge {F}(s t:state 64 F) st pad front ret:code s=guest_table ->
keccak_scratch_layout s st pad front ->evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
keccak_scratch_layout t st pad front.
Proof.
intros C (St & Pad & Bounds) Run;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(A & B).
pose proof(run_keeps_key _ _ A (function_body guestFn_add_to_bloom,s) C eq_refl _ _ Run)as S.
pose proof(run_keeps_key _ _ B (function_body guestFn_add_to_bloom,s) C eq_refl _ _ Run)as P.
unfold keccak_scratch_layout;rewrite S,P;auto.
Qed.
End Qz1087.

Module Qz1088.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import ast.
Import Qz162 Qz1085 Qz7ce Qzb24 Qz4b Qz7cc Qz6a2 Qz3fc Qz400 Qz39b Qz7 Qz51 Qz885.
Import Qz1086 Qz50e Qz2f5 Qz435.
Import Qz1087 Qz4d4.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n heap_limit.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n addr+8<=w2n hp.
Hypothesis Olow:w2n addr+8<=w2n out.
Definition bloom_inv (s:state 64 F):=mapped s /\has_word s(strlit "out")out /\heap_ptr_at s hp /\
keccak_scratch_layout s st pad front /\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(leave_local s t k).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[apply leave_word;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & _ & Tail & ->);apply bloom_leave;[exact K|apply(Step _ _ (bloom_set _ _ _ K Inv) Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(seq_done _ _ _ _ Run)as(u & A & B);exact(Q _ _ (P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(normal_while_invariant bloom_inv g p Safe (fun _ H=>H) Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(assignment_state _ _ _ _ Run)as(v & _ & ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t (M & O & H & S & W) Call;pose proof(mapped_preserved _ _ _ _ Call M)as Mt.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(function_body guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(B:has_word entry(strlit "bloom")out)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(add_to_bloom_restores_heap entry z hp val M H Hi Run)|split;[exact(returned_bloom_sponge entry z st pad front val (proj1 M) S Run)|]]]].
exact(eq_trans(add_to_bloom_frame entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(function_body guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn [first_loop function_body guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem logs_bloom_frame {F}(s t:state 64 F) hp out st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "out")out ->w2n out<=heapEnd ->
evaluate(function_body guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->w2n addr+8<=w2n out ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(returning_sequence(dynamic_clear(loc "out")(Const(n2w 256))) _ _ _ _ eq_refl Run)as(u & Clear & Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i & z2 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_return_after bloom_rows _ head z2 ret (fun a b w E=>byte_flow_sound bloom_rows eq_refl a b _ E) Both)as(v & Loop & Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Bh:has_word head(strlit "out")out)by(unfold head,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:heap_ptr_at head hp)by(change(heap_ptr_at u hp);unfold heap_ptr_at;rewrite G;exact H).
assert(Sh:keccak_scratch_layout head st pad front)by(change(keccak_scratch_layout u st pad front);unfold keccak_scratch_layout;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;left;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End Qz1088.

Module Qz1089.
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
Import Qz78e Qz43b.
Import Qz39b Qz8c Qz9b4 Qz195 Qz7.
Definition bloom_call_site(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "logs_bloom")|_=>false end.
Lemma bloom_excluded:forallb(excluded_entry bloom_call_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_bloom {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site bloom_call_site early_calls a=true ->bloom_call_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ bloom_excluded _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem reached_bloom_layout {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
bloom_call_site p=true ->reached Qz1d.entry_call s p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_bloom first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_bloom sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_bloom sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End Qz1089.

Module Qz108a.
Import extra.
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
Import Qz78e Qz43b.
Import Qz1088 Qz39b Qz8c Qz9b4 Qz195 Qz7.
Import Qz1089 Qz2ff.
Import Qz107c.
Theorem execution_bloom_frame {F}(start s t:state 64 F) expr out hp frame:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(discard "logs_bloom"[expr;loc "bloom"])s ->
has_word s(strlit "bloom")out ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n out<=heapEnd ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp /\w2n a+8<=w2n out) ->
holds frame(memory s) ->evaluate(discard "logs_bloom"[expr;loc "bloom"],s)=(None,t) ->
holds frame(memory t).
Proof.
intros M Base At Out Hp Cap Fit Cells Held Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reached_bloom_layout start s (discard "logs_bloom"[expr;loc "bloom"]) M Base eq_refl At)as Scratch.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & body & ls & rt & val & z & A & Look & Body & _ & ->).
change(OPT_MMAP(eval s)[expr;loc "bloom"]=Some vs)in A.
cbn[OPT_MMAP eval loc]in A;rewrite Out in A;destruct(eval s expr)as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:has_word entry(strlit "out")out)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame (memory s)(memory z));[|exact Held];intros a Own.
destruct(Cells a Own)as(High & Low & Before);exact(logs_bloom_frame entry z hp out _ _ _ val Ms Hp Cap Scratch O Fit Body a High Low Before).
Qed.
End Qz108a.

Module Qz108b.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc7e Qzcdb Qz1c7 Qz194 Qz1072 Qz31f Qz100e Qz195 Qz7 Qz7f Qz5 Qz100d Qz7e Qz1 Qz103e.
Open Scope N_scope.
Import extra.
Import Qz1073 Qz4b Qz19d Qz3 Qz63 Qz101c.
Local Definition wroot_body:=match withdrawal_root_allocation with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition wroot_tail:=match wroot_body with Seq _ q=>q|_=>Skip end.
Local Definition wroot_args:=List.nth 2 execute_builder_args [].
Local Example actual_withdrawal_output:
withdrawal_root_allocation=allocated_call "wroot" 32 (Seq(build_indexed wroot_args) wroot_tail) /\
allcalls(strlit "build_mpt_indexed")wroot_tail=[].
Proof. split;reflexivity. Qed.

Theorem execution_last_output_memory {F}(s caller:state 64 F)site args:
code s=guest_table ->lreach withdrawal_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
memory caller=memory s.
Proof.
intros C Path Here;rewrite(proj1 actual_withdrawal_output)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(entry_locals s _ _ _ _ _ _ _ _ _ C alloc_lookup_fields Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val C eq_refl Run)as(ptr & _ & _ & _ & -> & Mem & _)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(u & _ & Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(p & st & Edge & _)];[exact Mem|inversion Edge].
- pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;rewrite(proj2 actual_withdrawal_output)in Bad;contradiction.
Qed.
End Qz108b.

Module Qz108c.
Import Qz1a3.
Import Base Classical.
Import words.

Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz108a Qz1073 Qz108b Qz7 Qz195 Qz39b Qz162 Qz19d Qz5 Qz3 Qz7e Qz100d Qz31f Qz4b Qz17 Qz1d Qz436 Qz22 Qz1 Qz2ff Qz101c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem bloom_allocation_to_withdrawal_builder {F}(start s caller:state 64 F)site args hp frame:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start bloom_allocation s ->
lreach bloom_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros M Base At Path Here Hp Bound Cells Held.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct final_execution_builder_shapes as(_ & _ & Shape).
rewrite Shape in Path,At.
destruct(execution_output_binding s caller "bloom" 256 _ site args hp C Hp Bound Path Here)
as(u & Step & Rest & Out & Mem & H & Room & Limit).
set(expr:=panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]):exp 64).
set(call:=discard "logs_bloom"[expr;loc "bloom"]).
change(lreach(Seq call withdrawal_root_allocation)u site caller)in Rest.
destruct(final_call_before_withdrawals u caller call withdrawal_root_allocation site args
ltac:(change(~In args []);auto) Rest Here)as(z & Bloom & Next & To).
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Step))as A.
assert(B:reached Qz1d.entry_call start call u)by(eapply reached_child;[exact A|apply seq_left_run]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
assert(Phys:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
assert(HeldZ:holds frame(memory z)).
{ apply(execution_bloom_frame start u z expr hp (heap_next hp(n2w 256)) frame M Base B Out H Limit ltac:(lia));try assumption.
intros a Cell;destruct(Cells a Cell)as(Front & Old);repeat split;try assumption;lia. }
rewrite(execution_last_output_memory z caller site args (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ A) Next) To Here);exact HeldZ.
Qed.
End Qz108c.

Module Qz108d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qzc9d Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Import Qz65a Qz659 Qz19d Qz50 Qz45 Qzc9e.
Import Qzc9f.
Import Qzca0 Qzc98.
Import ProtectedGlobal Qz2a5.
Import Qz1a3 Qzca1 Qzca6 Qzca5.
(* The header-count layout with the payload pointer and the frontier made explicit, so that
   facts about the actual payload address survive from the block-hash allocation to the
   header validator. *)
Definition counted_layout {F}(s:state 64 F) si pl frontier:=exists hp fp sp st pad,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\keccak_scratch_layout s st pad frontier /\
w2n frontier<=w2n si /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n frontier<=w2n(pl+n2w 40)%w /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.
Lemma counted_pre_hash {F}(s:state 64 F) si pl fr:counted_layout s si pl fr ->pre_hash_count s si.
Proof. intros(hp & fp & sp & st & pad & H);exists hp,fp,sp,pl,st,pad,fr;exact H. Qed.
Lemma counted_same {F}(s t:state 64 F) si pl fr:memory_globals t=memory_globals s ->counted_layout s si pl fr ->counted_layout t si pl fr.
Proof.
intros Same (hp & fp & sp & st & pad & H).
pose proof(f_equal fst Same) as Mem;pose proof(f_equal snd Same) as Gr;change(memory t=memory s) in Mem;change(globals t=globals s) in Gr.
exists hp,fp,sp,st,pad;unfold arena_pointers,keccak_scratch_layout,payload_count_at in *;rewrite Gr,Mem;exact H.
Qed.
Section Explicit.
Variable Q:word 64->word 64->Prop.
Definition counted_at {F}(s:state 64 F) si:=exists pl fr,counted_layout s si pl fr /\Q si pl.


Theorem versioned_counted_layout {F}(s t:state 64 F) si pl fr ret:mapped s ->counted_layout s si pl fr ->
evaluate(function_body guestFn_is_valid_versioned_hashes,s)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M (hp & fp & sp & st & pad & P & O & Sc & Lo & Sr & Obj & PlLo & Pr & k & Bound & Count) Run.
assert(Init:prior_heap s s hp fp sp) by(split;[exact M|exists hp;split;[exact P|split;[exact O|split;[reflexivity|intros;reflexivity]]]]).
destruct(versioned_prefix s s t hp fp sp _ Init Run Logic.I) as(_ & fin & Pf & Ofn & G & Cells).
assert(Keys:forall key,List.In key [strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)
by(intros key K;exact(full_globals_sound key _ (@Qz2a5.preserves_key_sound F key 14) _ (versioned_keccak_slots key K) s t _ (proj1 M) Run)).
exists fin,fp,sp,st,pad;split;[exact Pf|split;[exact Ofn|split;[unfold keccak_scratch_layout;rewrite !Keys by(simpl;auto);exact Sc|]]].
split;[exact Lo|split;[lia|split;[rewrite Cells by exact Sr;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Bound|rewrite Cells by exact Pr;exact Count]]]]]].
Qed.


End Explicit.
End Qz108d.

Module Qz108e.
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
Import Qz9ed Qz9e4 Qz46b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76.
Import Qzd2f Qzd3f Qzd2e.
Import Qzd40 Qzc2f Qz9ec.
Import Qz996 Qz9e3 Qz3e Qz52 Qz99f Qz50 Qz317 Qz31 Qzc6a Qz30c Qz29f Qzc69 Qzbf3 Qzc6b Qz891 Qzd31.
Import Qzc99 Qz99b Qzc6c Qzd32 Qzc98 Qzc77 Qzd33 Qz108d.
Example allocation_after_state_init:
forallb(cut_entry tail_marker header_buffer_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker header_buffer_mark safe_before_init Qz1d.entry_call=true /\
before_cut tail_marker header_buffer_mark safe_before_init block_hash_allocation=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example allocation_excluded:forallb(excluded_entry header_buffer_mark outside_system)(functions guestAst)=true /\
excludes_site header_buffer_mark outside_system payload_header_body=true /\header_buffer_mark block_hash_allocation=true /\
header_buffer_mark constructor_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition below_attempt f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt"]).
Definition allocation_continuation:=match block_hash_allocation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example allocation_once:forallb(excluded_entry header_buffer_mark below_attempt)(functions guestAst)=true /\
excludes_site header_buffer_mark below_attempt allocation_continuation=true /\below_attempt(strlit "alloc")=true /\
block_hash_allocation=DecCall(strlit "bh")One(strlit "alloc")[panLang.Const(n2w 32)]allocation_continuation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma allocation_marked:header_buffer_mark block_hash_allocation=true.
Proof. exact(proj1(proj2(proj2 allocation_excluded))). Qed.
(* The block-hash allocation is not reached again from inside itself. *)
Lemma allocation_reached_once {F}(s u:state 64 F):code s=guest_table ->reached block_hash_allocation s block_hash_allocation u ->u=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & ->)|(a & t & Edge & Rest)];[reflexivity|exfalso].
destruct allocation_once as(Table & Cont & Alloc & Shape).
pose proof allocation_marked as Mk;revert Edge;rewrite Shape;intro Edge;rewrite Shape in Mk.
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Table _ _ _ _ _ _ C E Alloc)as No end.
pose proof(excluded_reach _ _ Table _ _ _ _ (child_code _ _ _ _ C Edge) No Rest)as Off;rewrite Shape in Off;congruence.
- pose proof(excluded_reach _ _ Table _ _ _ _ (child_code _ _ _ _ C Edge) Cont Rest)as Off;rewrite Shape in Off;congruence.
Qed.
Lemma allocation_scan_sequence {F} p q (s u:state 64 F):
header_buffer_mark(Seq p q)=false ->excludes_site header_buffer_mark(fun _=>false)p=true ->
code s=guest_table ->reached(Seq p q)s block_hash_allocation u ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t block_hash_allocation u.
Proof.
intros Off Ex C Visit;destruct(reach_first _ _ _ _ Visit)as[(Eq & _)|(r & st & Edge & Sub)].
{ pose proof allocation_marked as Bad;rewrite <-Eq in Bad;congruence. }
inversion Edge;subst;[pose proof(excluded_reach header_buffer_mark(fun _=>false) ltac:(vm_compute;reflexivity) _ _ _ _ C Ex Sub) as No;pose proof allocation_marked;congruence|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma allocation_scan_binding {F} k e p (s u:state 64 F):
header_buffer_mark(Dec k One e p)=false ->reached(Dec k One e p)s block_hash_allocation u ->
exists v,eval s e=Some v /\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)block_hash_allocation u.
Proof.
intros Off Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(r & st & Edge & Sub)].
{ pose proof allocation_marked as Bad;rewrite <-Eq in Bad;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem allocation_scan_layout {F}(s sys:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached initialized_attempt_tail s block_hash_allocation sys ->
exists h,reached initialized_attempt_tail s header_binding h /\reached header_binding h block_hash_allocation sys /\positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl C Path)as(s1 & Skip & R1 & P1)end;rewrite evaluate_eqn in Skip;injection Skip as <-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P1)as(v & Read & R2 & P2)end.
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P2)as(v & ReadN & R3 & P3)end.
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P3)as(v & [= <-] & R4 & P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in * end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl C P4)as(mid & Scan & R5 & Suffix)end.
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) Suffix)as(h & Final & R6 & End)end;rewrite evaluate_eqn in Final;injection Final as <-.
exists mid;split;[rewrite checked_header_scan_shape;unfold checked_header_scan;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem allocation_header_inputs input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start block_hash_allocation sys ->
exists h hdr si pl key bs arr n,digit_workspace_before start si /\reached Qz1d.entry_call start header_binding h /\
reached header_binding h block_hash_allocation sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_withdrawal_slice(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct allocation_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold has_word in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(allocation_scan_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold heap_ptr_at in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
(* At every reached block-hash allocation the payload slot, its count word and the arenas
   have the explicit layout consumed by CountedHeaderLayout. *)
Theorem allocation_count_layout input ctxt s0 k s si lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start block_hash_allocation s ->has_word s(strlit "si")si ->
lower<=clock s ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists pl (hdr:word 64),counted_layout s si pl sponge_frontier /\digit_workspace_before start si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr.
Proof.
intros D start At SiS Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(allocation_header_inputs input ctxt s0 k s D At)
as(h & hdr & si0 & pl & key & bs & arr & n & Digit & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
pose proof allocation_marked as Mk.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h block_hash_allocation s)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)].
{ exfalso;pose proof(f_equal header_buffer_mark Bad)as E;rewrite Mk in E;vm_compute in E;discriminate E. }
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 allocation_excluded) payload_header_body (set_locals ls(dec_clock h)) block_hash_allocation s (proj1 Mh) (proj1(proj2 allocation_excluded)) Tail)as No;congruence.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run end.
assert(AtE:reached Qz1d.entry_call start payload_header_body entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:has_word entry(strlit "si")si0)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail) as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(clock s<=clock fin)in Cl.
assert(Keep:forall a,w2n si0<=w2n a ->w2n a+16<=w2n hdr ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:descriptor_order start hdr a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as <-;lia).
exact(proj1(returning_header_pair input ctxt s0 k entry fin hdr si0 pl arr n ret lower a first second D AtE H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V ltac:(split;[exact A|exact B]) ltac:(lia) Top OrdA Prior Saved Run ltac:(lia))). }
(* the allocation is the state just after the payload header binding *)
change(reached(Seq panLang.Skip block_hash_allocation)out block_hash_allocation s)in Tail.
destruct(allocation_scan_sequence panLang.Skip block_hash_allocation out s eq_refl eq_refl (proj1(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Site Edge))) Tail)as(t & Skip & _ & Self).
rewrite evaluate_eqn in Skip;injection Skip as <-.
pose proof(allocation_reached_once out s (proj1(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Site Edge))) Self)as ->.
assert(SiEq:si=si0)by(unfold has_word in SiS;unfold out in SiS;cbn[set_var set_locals locals]in SiS;rewrite FLOOKUP_UPDATE in SiS;destruct(decide _)as[Eq|_];[discriminate Eq|];unfold has_word in Si;rewrite Si in SiS;injection SiS as <-;reflexivity).
subst si.
destruct(header_buffer_arenas start out lower M (declaration_base _ _ _ D) Prior Saved At Cut)as(hp & fp & sp & P & O).
assert(Floor:allocated_through(w2n hdr)(globals out))by(exact(returning_payload_header_floor entry fin (w2n hdr) ret (proj1 Mh) ltac:(exists hdr;split;[exact H|lia]) Run)).
assert(HpHi:w2n hdr<=w2n hp)by(destruct Floor as(z & Z & Lo & _);pose proof(proj1 P)as Hp0;change(FLOOKUP(globals out)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Hp0 in Z;injection Z as <-;lia).
assert(Pl40:w2n(pl+n2w 40)%w=w2n pl+40)by(rewrite frame_slot_offset;[reflexivity|pose proof(w2n_lt hdr);lia]).
exists pl,hdr;split;[|split;[exact Digit|split;[exact Gap|lia]]].
exists hp,fp,sp,sponge_state_address,sponge_pad_address;split;[exact P|split;[exact O|split;[exact(header_buffer_scratch_layout start out M (declaration_base _ _ _ D) At)|]]].
split;[lia|split;[lia|split;[change(memory fin si0=Word pl);rewrite Keep by lia;exact Obj|split;[lia|split;[lia|]]]]].
exists n;split;[exact Bound|change(memory fin(pl+n2w 40)%w=Word(n2w n));rewrite Keep by lia;exact Count].
Qed.
End Qz108e.

Module Qz108f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qzc9d Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Import Qz65a Qz659 Qz19d Qz50 Qz45 Qzc9e.
Import Qzc9f.
Import Qzca0 Qzc98.
Import ProtectedGlobal Qz2a5.
Import Qz1a3 Qzca1 Qzca6 Qzca5.
Import Qz108d Qzcaa Qz5ea Qzccd Qzd43.
(* The header validator keeps the explicit payload count layout when both the payload slot and
   its count word lie above the actual digit workspace. *)
Theorem counted_header_from_invariant {F} root(start s t:state 64 F) si pl fr ret (I:state 64 F ->Prop):
mapped start ->reached root start header_body s ->I(state_frame s) ->
(forall u,I(state_frame u) ->counted_layout u si pl fr) ->
returning_frame_calls root start I division_writer ->
evaluate(header_body,s)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M Site Count Layout Writers Run.
destruct installed_header_fee_prefix as(Route & Check).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ Site Run) as(u & last & Path & Reach & _ & End).
pose proof(fee_prefix_frame root start I (proj1 M) Writers _ _ _ _ Path Site Check Count) as Inv.
destruct(Layout u Inv) as(hp & fp & sp & st & pad & P & O & Sc & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell).
destruct(marked_validation_frame u last hp fp sp st pad fr ret (path_mapped _ _ _ _ M Reach) P O Sc End) as(Ptr & Scratch & W).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(z & Body & Mg);rewrite Run in Body;injection Body as <-.
apply(counted_same last t si pl fr Mg);exists hp,fp,sp,st,pad;split;[exact Ptr|split;[exact O|split;[exact Scratch|]]].
split;[exact Lo|split;[exact Hi|split;[rewrite W by assumption;exact Obj|split;[exact PlLo|split;[exact PlHi|]]]]].
exists k;split;[exact Cap|rewrite W by assumption;exact Cell].
Qed.
Theorem header_words_keep_count {F}(start en t:state 64 F) ws si pl fr ret:
mapped start ->reached Qz1d.entry_call start header_body en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->
counted_layout en si pl fr ->w2n ws+640<=w2n si ->w2n ws+640<=w2n(pl+n2w 40)%w ->
evaluate(header_body,en)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M Root Ws (hp & fp & sp & st & pad & P & O & Sc & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell) Above AbovePl Run.
pose proof(validator_division_frame start en ws M Root Ws) as Words.
assert(Men:mapped en) by(exact(path_mapped _ _ _ _ M Root)).
set(I:=fun u:state 64 F=>arena_pointers u hp fp sp /\keccak_scratch_layout u st pad fr /\memory u si=panSem.Word pl /\ memory u (pl+n2w 40)%w=panSem.Word(n2w k)).
apply(counted_header_from_invariant header_body en en t si pl fr ret I Men (reached_root _ _) ltac:(unfold I;auto 6));[| |exact Run].
- intros u (Ptr & Scratch & A & B);exists hp,fp,sp,st,pad;repeat first[assumption|split|exists k].
- intros f vs pc ls sh H L u v val Reach E (Ptr & Scratch & A & B).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(Qz2a5.preserves_key_sound key 9 f (digit_writer_keys f key H K) vs pc ls sh L u v _ (path_code _ _ (proj1 Men) _ _ Reach) E)).
pose proof(Words f vs pc ls sh H L u v val Reach E si Above) as W.
pose proof(Words f vs pc ls sh H L u v val Reach E (pl+n2w 40)%w AbovePl) as V.
unfold I,arena_pointers,keccak_scratch_layout;change(globals(state_frame v)) with(globals v);change(memory(state_frame v)) with(memory v).
rewrite !Keys by(simpl;auto 6);rewrite W,V;auto 6.
Qed.
Import Qz22 Qz436 Qz7e Qz108e Qzd2f Qz891 Qz5eb Qz437 Qz865 Qz869 Qz60f Qz2f5.
Definition above_digit_workspace {F}(start:state 64 F)(si pl:word 64):=forall ws,heap_ptr_at(startup_mpt_state start)ws ->
w2n ws+640<=w2n si /\w2n ws+640<=w2n(pl+n2w 40)%w.


(* The validated payload count from the actual header and digit workspace of every covered
   initialized execution, under the release hypotheses of the arena induction. *)




(* The transaction receipt allocation of every covered initialized execution cannot wrap. *)
End Qz108f.

Module Qz1090.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qzc9d Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Import Qz65a Qz659 Qz19d Qz50 Qz45 Qzc9e.
Import Qzc9f.
Import Qzca0 Qzc98.
Import ProtectedGlobal Qz2a5.
Import Qz1a3 Qzca1 Qzca6 Qzca5.
Import Qz31f Qz2f4 Qzc7b Qz34f.
Import Qz108d Qz108f Qz108e Qzd43 Qz5ea Qz5eb Qz22 Qz437 Qz436 Qz7e Qz2f5 Qz60f Qz320.
Lemma route_clock {F} ds p (s:state 64 F) q t:follows_route ds p s q t ->clock t<=clock s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[_ ->];lia|].
destruct R as(b & u & _ & Edge & Tail);pose proof(child_clock_bound _ _ _ _ Edge);pose proof(IH _ _ Tail);lia.
Qed.
(* validated_payload_count restricted to environment setups at or after a clock cutoff. *)
Definition timed_payload_count {F}(start:state 64 F) lower:=forall s si,
reached Qz1d.entry_call start environment_setup s ->lower<=clock s ->has_word s(strlit "si")si ->
exists hp fp sp pl,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n si+8<=w2n hp /\
memory s si=panSem.Word pl /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.
Section Timed.
Variable Q:word 64->word 64->Prop.
Variable lower:N.
Theorem timed_counted_at_versioned_binding {F}(start:state 64 F):mapped start ->
(forall s si,reached Qz1d.entry_call start block_hash_allocation s ->lower<=clock s ->has_word s(strlit "si")si ->counted_at Q s si) ->
forall t si,reached Qz1d.entry_call start vvh_site t ->lower<=clock t ->has_word t(strlit "si")si ->counted_at Q t si.
Proof.
intros M Counts t si Site Cut Si;destruct allocated_hash_route as(U & Slot & Check & Pure).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site) as(s & At & Path);pose proof(path_mapped _ _ _ _ M At) as Ms.
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (proj1 Ms) Path) as Vars;pose proof(route_clock _ _ _ _ _ Path) as Later.
destruct(Counts s si At ltac:(lia) ltac:(unfold has_word in *;rewrite <-Vars;exact Si)) as(pl & front & (hp & fp & sp & st & pad & P & O & Scratch & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell) & Qp).
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b st pad front).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz2a5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz2a5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp st pad front hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
exists pl,front;split;[|exact Qp];exists next,fp,sp,st,pad;unfold arena_pointers,keccak_scratch_layout;rewrite Gt,Mt.
split;[exact Pu|split;[exact Om|split;[exact Su|split;[exact Lo|split;[lia|]]]]].
assert(Keep:forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a) by(intros a A B;rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[rewrite Keep by assumption;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Cap|rewrite Keep by assumption;exact Cell]]]].
Qed.
Theorem timed_counted_payload_count {F}(start:state 64 F):mapped start ->
(forall s si,reached Qz1d.entry_call start block_hash_allocation s ->lower<=clock s ->has_word s(strlit "si")si ->counted_at Q s si) ->
(forall si pl fr s en out ret,reached Qz1d.entry_call start validation_site s ->has_word s(strlit "si")si ->
reached validation_call s header_body en ->counted_layout en si pl fr ->Q si pl ->
evaluate(header_body,en)=(Some(panSem.Return ret),out) ->counted_layout out si pl fr) ->
timed_payload_count start lower.
Proof.
intros M Counts Writers t si At Cut Si.
destruct count_validation_path as(Entry & U & Slot & Spine & Pure).
destruct(recover_route _ _ _ _ start t Entry (proj1 M) At) as(s & Vs & q & z & [= <-] & Edge & _ & ->).
assert(Check:evaluate(validation_call,s)=(None,t)) by(inversion Edge;subst;assumption);pose proof(child_clock_bound _ _ _ _ Edge) as Late1.
assert(Sis:has_word s(strlit "si")si) by(unfold has_word in *;rewrite(proj1(discard_done _ _ _ _ Check)) in Si;exact Si).
destruct(recover_route _ _ _ _ start s U (proj1 M) Vs) as(b & V & Steps).
pose proof(path_mapped _ _ _ _ M V) as Mb.
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (proj1 Mb) Steps) as Vars;pose proof(route_clock _ _ _ _ _ Steps) as Late2.
destruct(timed_counted_at_versioned_binding start M Counts b si V ltac:(lia) ltac:(unfold has_word in *;rewrite <-Vars;exact Sis)) as(pl & fr & Pre & Qp).
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(versioned_counted_layout Q en mid si pl fr rv Mb Pre Run) as Post end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
assert(PreS:counted_layout s si pl fr) by(exact(counted_same mid s si pl fr Same Post)).
destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(args & pc2 & ps & sh & ret & out & Args2 & L & Eval & _ & ->).
assert(Clock:clock s<>0) by(intro Z;pose proof Check as Bad;rewrite(evaluate_eqn validation_call) in Bad;cbn [evaluate_body validation_call] in Bad;rewrite Args2,L,Z in Bad;discriminate Bad).
assert(Fn2:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One))) by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Vs) as Ms.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn2 L) as ->.
assert(HeaderEntry:reached validation_call s header_body (set_locals ps(dec_clock s))).
{ eapply reached_child;[apply reached_root|eapply called_run with (rt:=sh);exists args;repeat split;eassumption]. }
apply layout_implies_input_count;apply(counted_pre_hash _ _ pl fr);exact(Writers si pl fr s _ out ret Vs Sis HeaderEntry PreS Qp Eval).
Qed.
End Timed.

Theorem timed_count_source {F}(start pub:state 64 F) n:mapped start ->
reached Qz1d.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")n ->
exists en si pl,reached Qz1d.entry_call start block_body en /\clock pub<=clock en /\has_word en(strlit "si")si /\
memory en si=panSem.Word pl /\gas_cell en pl 40=panSem.Word n.
Proof.
intros M Site N;destruct(recover_route _ _ _ _ _ _ block_array_path (proj1 M) Site) as(st & At & Tail).
pose proof(route_clock _ _ _ _ _ Tail) as T0;destruct Tail as(q & after & [= <-] & Edge & Steps).
assert(Alloc:evaluate(allocate_output,st)=(None,after)) by(inversion Edge;subst;assumption).
pose proof(lexical_slot [seq_second;binding_tail;seq_second] at_receipt_array (Seq clear_output output_tail) receipt_alloc (strlit "ntx") after pub (proj2 block_array_path) (proj2 count_read_path) (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1(path_mapped _ _ _ _ M At))) Steps) as Slots.
rewrite(global_call_locals _ _ _ _ _ Alloc) in Slots.
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) At) as(en & Re & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
pose proof(child_clock_bound _ _ _ _ E1) as T1;pose proof(child_clock_bound _ _ _ _ E2) as T2;inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(pl & ->);destruct(local_field_pointer en(strlit "si")0 pl V) as(si & Si & Object) end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(count & ->);destruct(local_field_pointer _ (strlit "pl")40 count V) as(pl2 & Pl & C) end.
unfold has_word in Pl;cbn [locals set_var set_locals] in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as <-.
unfold has_word in N;rewrite Slots in N;cbn [locals set_var set_locals] in N;rewrite FLOOKUP_UPDATE in N;injection N as <-.
exists en,si,pl;split;[exact Re|split;[lia|];split;[exact Si|split;[unfold gas_cell in Object;rewrite(proj1 WORD_ADD_0) in Object;exact Object|exact C]]].
Qed.
Theorem timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached Qz1d.entry_call start block_body en ->
exists u,reached Qz1d.entry_call start exec_call u /\clock en<=clock u /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents Qz1d.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
pose proof(child_clock_bound _ _ _ _ Edge) as T;apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls Qz1d.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[exact T|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "si")) as[tx|] eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Si;reflexivity.
Qed.
Theorem timed_validation_count {F}(start pub:state 64 F) n:mapped start ->
reached Qz1d.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")n ->
exists s si,reached Qz1d.entry_call start environment_setup s /\clock pub<=clock s /\has_word s(strlit "si")si /\
forall hp fp sp previous,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n si+8<=w2n hp ->memory s si=panSem.Word previous ->w2n(previous+n2w 40)%w+8<=w2n hp ->gas_cell s previous 40=panSem.Word n.
Proof.
intros M Site N;destruct(timed_count_source start pub n M Site N) as(en & si & pl & At & T0 & Si & Obj & Count).
destruct(timed_execute_caller start en M At) as(c & Call & T1 & _ & Mc & _ & SiC).
destruct execute_from_setup as(Q & U & Ch & Slot).
destruct(recover_route _ _ _ _ start c Q (proj1 M) Call) as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c) by(inversion Edge;subst;reflexivity);subst z.
destruct(recover_route _ _ _ _ start c U (proj1 M) Z) as(s & Src & Steps).
pose proof(route_clock _ _ _ _ _ Steps) as T2;pose proof(path_mapped _ _ _ _ M Src) as Ms.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Steps)) as(last & Run & Mg).
change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix c) in Steps.
destruct Steps as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest).
assert(Sk':evaluate(panLang.Skip,s)=(None,i)) by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j)) by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix) by(exact(proj2(proj2 U))).
pose proof(lexical_slot _ _ _ _ _ _ _ U' Slot (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest) as Slots.
exists s,si;split;[exact Src|split;[lia|];split;[unfold has_word in *;rewrite SiC,Slots,(global_call_locals _ _ _ _ _ Alloc) in Si;exact Si|]].
intros hp fp sp previous P O Low Orig Lp;pose proof(before_execute_words s last hp fp sp Ms P O Run) as Frame.
assert(Rel:forall a,w2n a+8<=w2n hp ->memory en a=memory s a) by(intros a Bound;rewrite Mc,<-(f_equal fst Mg:memory last=memory c);apply Frame,Bound).
rewrite(Rel si Low),Orig in Obj;injection Obj as <-;unfold gas_cell in *;rewrite <-(Rel _ Lp);exact Count.
Qed.

Lemma timed_receipt_count_size {F}(start:state 64 F) lower:
mapped start ->timed_payload_count start lower ->forall u n,
reached Qz1d.entry_call start receipt_alloc u ->lower<=clock u ->has_word u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros M Count u n Site Cut N;destruct(timed_validation_count start u n M Site N) as(s & si & At & Late & Si & Transfer).
destruct(Count s si At ltac:(lia) Si) as(hp & fp & sp & pl & P & O & SiFit & Obj & PlFit & k & Cap & Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit) as Stored;unfold gas_cell in Stored;rewrite Word in Stored;injection Stored as <-.
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;change(k<=4294967296) in Cap;lia).
change(dimword 64) with 18446744073709551616;change(k<=4294967296) in Cap;lia.
Qed.
Example validation_call_keeps_workspace':
keeps_key workspace_key post_workspace_function validation_call=true /\before_call "validate_header" validation_site=true.
Proof. vm_compute;split;reflexivity. Qed.
(* The validated payload count after an arbitrary clock cutoff, from releases and saved pairs
   at that cutoff. *)
Theorem initialized_timed_payload_count input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
timed_payload_count start lower.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(timed_counted_payload_count(above_digit_workspace start)lower start M).
- intros s si At Cut Si.
destruct(allocation_count_layout input ctxt s0 k s si lower D At Si Cut Prior Saved)as(pl & hdr & Layout & Digit & Gap & PlHi).
exists pl,sponge_frontier;split;[exact Layout|].
intros ws Hw;specialize(Digit ws Hw).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
- intros si pl fr s en out ret Vs Sis Entry Layout Above Run.
destruct validation_call_keeps_workspace' as(Keeps & Mark).
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) Mark Vs)as(ws & Hw & Ws).
assert(Root:reached Qz1d.entry_call start header_body en)by(eapply reached_trans;[eapply reached_child;[exact Vs|apply seq_left_run]|exact Entry]).
assert(Wen:FLOOKUP(globals en)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked validation_call s header_body en (proj1(path_mapped _ _ _ _ M Vs)) Keeps Entry));exact Ws. }
destruct(Above ws Hw)as(SiAbove & PlAbove).
exact(header_words_keep_count start en out ws si pl fr ret M Root Wen Layout SiAbove PlAbove Run).
Qed.
(* The receipt allocations at or after the cutoff cannot wrap. *)
Theorem initialized_timed_receipt_count_size input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall u n,reached Qz1d.entry_call start receipt_alloc u ->lower<=clock u ->has_word u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(timed_receipt_count_size start lower M (initialized_timed_payload_count input ctxt s0 k lower D Prior Saved)).
Qed.
End Qz1090.

Module Qz1091.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz7e Qze6 Qz3e.
Open Scope N_scope.

Import Classical.
Import string.
Import Qz191 Qz3e.
Definition bound_shape {F}(s:state 64 F) key sh:=
exists v,FLOOKUP(locals s)key=Some v /\ shape_of v=sh.
Definition shape_after_bind key (accept:shape->bool) name actual known:=
if bool_decide(key=name:>mlstring) then accept actual else known.
Fixpoint shape_spine (mark:prog 64->bool) key (accept:shape->bool) known p:bool:=
if mark p then known else match p with
|Dec k actual _ b|DecCall k actual _ _ b=>shape_spine mark key accept (shape_after_bind key accept k actual known)b
|Seq a b=>shape_spine mark key accept (known && framed key a)b
|_=>false end.
Lemma bound_shape_after {F} key sh accept k actual known (s t:state 64 F) v:
(forall sh',accept sh'=true -> sh'=sh) -> shape_of v=actual -> (known=true ->bound_shape s key sh) ->
shape_after_bind key accept k actual known=true ->bound_shape(set_var k v(set_locals(locals s)t))key sh.
Proof.
intros Sound A Before;unfold shape_after_bind;destruct(bool_decide(key=k))eqn:K.
- apply bool_decide_spec in K;subst k;intro S;apply Sound in S;subst actual.
exists v;split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|congruence].
- intro Live;destruct(Before Live)as(w & W & S);exists w;split;[|exact S].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;assert(bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);congruence|exact W].
Qed.
Theorem shape_spine_sound {F} mark target (u:state 64 F) p s key sh accept :
(forall sh',accept sh'=true ->sh'=sh) ->
caller_path mark target u p s ->forall known,shape_spine mark key accept known p=true ->
(known=true ->bound_shape s key sh) ->bound_shape u key sh.
Proof.
intro Sound;induction 1;intros known Check Live.
- destruct target;cbn [shape_spine]in Check;rewrite H in Check;exact(Live Check).
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
change(set_var k v s)with(set_var k v(set_locals(locals s)s));apply bound_shape_after;auto.
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
intros Both;apply andb_true_iff in Both as(K & Frame);destruct(Live K)as(v & V & S).
exists v;split;[rewrite(framed_sound _ _ Frame _ _ _ H0 Logic.I);exact V|exact S].
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check);apply bound_shape_after;auto.
Qed.
End Qz1091.

Module Qz1092.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qzfe8 Qzfe9 Qzfd7 Qz99b Qz46b Qz431 Qz60 Qz4bf Qz31c.
Definition stable_element_mark(p:prog 64):=match p with
|Store(Op asm.Add [Var Local k;_])_=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition outside_transaction f:=outside_block_callers f &&negb(bool_decide(f=strlit "process_transaction")).
Definition zero_log_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition read_signature(p:prog 64):=match p with
|Dec k sh e (Seq a (Seq b c))=>Some(k,sh,e,a,b,excludes_site stable_element_mark outside_transaction c)
|_=>None end.
Definition stable_signature:=Some(strlit "stable_lp",One,stable_ptr_read,zero_log_index,stable_copy_loop,true).
Example stable_element_paths:
forallb(cut_entry stable_read_mark stable_element_mark (fun _=>true))(functions guestAst)=true /\
before_cut stable_read_mark stable_element_mark (fun _=>true) receipt_prefix=true /\
before_cut stable_read_mark stable_element_mark (fun _=>true) stable_element_store=false /\
map read_signature(guest_sites stable_read_mark receipt_prefix)=[stable_signature;stable_signature] /\
forallb(excluded_entry stable_element_mark outside_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma stable_read_spine p:read_signature p=stable_signature ->
exists rest,p=Dec(strlit "stable_lp")One stable_ptr_read (Seq zero_log_index(Seq stable_copy_loop rest)) /\
excludes_site stable_element_mark outside_transaction rest=true.
Proof.
destruct p;try discriminate;destruct p;try discriminate;destruct p2;try discriminate.
unfold stable_signature;intros E;injection E as -> -> -> -> -> Ex;eauto.
Qed.

Local Opaque receipt_prefix guestAst guest_table.
End Qz1092.

Module Qz1093.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qz1091 Qz1092 Qz196.
Inductive receipt_payload:= receipt_first |receipt_second | receipt_log_pointer.
Definition payload_name k:=match k with receipt_log_pointer=>strlit "stable_logs"|_=>strlit "rc" end.
Definition payload_shape k:=match k with receipt_log_pointer=>One|_=>Comb[One;One] end.
Definition payload_mark k (p:prog 64):=match k,p with
|receipt_first,Store _ (RField 0 (Var Local n))=>bool_decide(n=strlit "rc")
|receipt_second,Store _ (RField 1 (Var Local n))=>bool_decide(n=strlit "rc")
|receipt_log_pointer,Store (Var Local x)(Var Local n)=>bool_decide(x=strlit "rl") &&bool_decide(n=strlit "stable_logs")
|_,_=>false end.
Definition payload_parent k (p:prog 64):=match p with Seq a b=>payload_mark k a &&negb(payload_mark k b)|_=>false end.
Definition payload_accept k s:=match k,s with
|receipt_log_pointer,One=>true|receipt_first,Comb[One;One]|receipt_second,Comb[One;One]=>true|_,_=>false end.
Lemma accepted_payload_shape k sh:payload_accept k sh=true ->sh=payload_shape k.
Proof. destruct k,sh;cbn [payload_accept payload_shape];try discriminate;try reflexivity;
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end;reflexivity. Qed.
Example receipt_payload_sites:forall k,
receipt_origins(payload_mark k)(payload_parent k) /\
forallb(excluded_entry(payload_parent k) outside_transaction_entry)(functions guestAst)=true /\
checked_spine(payload_parent k)outside_transaction_entry receipt_prefix=true /\
shape_spine(payload_parent k)(payload_name k)(payload_accept k)false receipt_prefix=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.

Theorem typed_receipt_store {F}(s u:state 64 F) k a e v:
code s=guest_table ->reached receipt_prefix s (Store a e) u ->payload_mark k (Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct(receipt_payload_sites k)as(Origin & Closed & Check & Shape).
destruct(receipt_parent _ _ _ _ _ Origin C At Mark)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(shape_spine_sound _ _ _ _ _ _ _ _ (accepted_payload_shape k) Way false Shape ltac:(discriminate))as(raw & Var & Sh).
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
destruct k;cbn [payload_mark]in Mark.
all:repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
all:try apply andb_true_iff in Mark as(_ & Mark);apply bool_decide_spec in Mark;subst.
all:cbn [payload_name]in Var;cbn [payload_shape]in Sh.
1,2:destruct(shaped_pair raw Sh)as(w & z & ->);cbn [eval]in V;rewrite Var in V;injection V as <-;eauto.
destruct(shaped_one raw Sh)as(w & ->);cbn [eval]in V;rewrite Var in V;injection V as <-;eauto.
Qed.
End Qz1093.

Module Qz1094.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Definition receipt_field_address high:exp 64:=Op asm.Add
([gas_load(strlit "bo")32;Panop Mul[Var Local(strlit "index");Const(n2w 16)]]++
(if high:bool then [Const(n2w 8)]else [])).
Definition remaining_receipt_stores :list(exp 64*exp 64):=
[(receipt_field_address false,RField 0 (Var Local(strlit "rc")));
(receipt_field_address true,RField 1 (Var Local(strlit "rc")));
(Var Local(strlit "slot"),panLang.Load One(log_index_address(strlit "lp")));
(Var Local(strlit "rl"),Var Local(strlit "stable_logs"))].
Definition direct_receipt_store p:=receipt_store p && negb(receipt_block_store p || stable_write_mark p || stable_element_mark p).
Example remaining_stores_checked:
filter direct_receipt_store (invariant_sites receipt_leaf receipt_prefix) =
map(fun ae=>Store(fst ae)(snd ae))remaining_receipt_stores /\
filter stable_element_mark(invariant_sites receipt_leaf receipt_prefix)=[stable_element_store].
Proof. vm_compute;split;reflexivity. Qed.

Theorem remaining_receipt_store_shape {F}(s u:state 64 F) a e v:
code s=guest_table ->reached receipt_prefix s (Store a e) u ->List.In(a,e)remaining_receipt_stores ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At [E|[E|[E|[E|[]]]]] V;injection E as <- <-.
- exact(typed_receipt_store s u receipt_first _ _ v C At eq_refl V).
- exact(typed_receipt_store s u receipt_second _ _ v C At eq_refl V).
- exact(scalar_load_word u _ v V).
- exact(typed_receipt_store s u receipt_log_pointer _ _ v C At eq_refl V).
Qed.
End Qz1094.

Module Qz1095.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz5 Qz3 Qz480 Qz45.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz4f6 Qz4f1 Qz4a.
Import Qz4f7 Qz162 Qz45b Qz63.
Lemma heap_alloc_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_alloc).
Proof.
apply(avoids_exception_sound _ (fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L.
rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply trap_excludes_evm|discriminate L].
- vm_compute;reflexivity.
Qed.
Lemma list_push_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_lst_push).
Proof.
apply(avoids_exception_sound _ (fun f=>(bool_decide(f=strlit "alloc") || bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+ rewrite alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply heap_alloc_excludes_evm|discriminate L].
+ rewrite(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t err _;exact(memcpy_never_throws s t _ err).
- vm_compute;reflexivity.
Qed.

Lemma receipt_push_returns {F}(s t:state 64 F) r:
code s=guest_table -> evaluate(function_body guestFn_lst_push,s)=(r,t) ->finish_or_error r ->
exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
cbn [finish_or_error]in Flow;subst tag;exfalso;exact(list_push_excludes_evm s t err C E).
Qed.
End Qz1095.

Module Qz1096.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz46b Qz1095 Qz1094 Qz95b Qz45b.
Definition list_slot_name (stable:bool):=if stable then strlit "rl" else strlit "slot".
Definition list_slot_offset (stable:bool):N:=if stable then 72 else 40.
Definition receipt_list_args stable: list(exp 64):=[gas_load(strlit "bo")(list_slot_offset stable);Const(n2w 8)].
Definition push_store_payload stable:exp 64:=if stable:bool then Var Local(strlit "stable_logs") else panLang.Load One(log_index_address(strlit "lp")).
Definition pushed_store stable:=Store(Var Local(list_slot_name stable))(push_store_payload stable).
Definition pushed_store_mark stable (p:prog 64):=if stable:bool then payload_mark receipt_log_pointer p else
match p with Store(Var Local k)(panLang.Load One(Op asm.Add [Var Local name;_]))=>
bool_decide(k=strlit "slot") && bool_decide(name=strlit "lp")|_=>false end.
Definition pushed_store_parent stable (p:prog 64):=match p with Seq a b=>pushed_store_mark stable a &&negb(pushed_store_mark stable b)|_=>false end.
Definition push_parent_mark (p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")|_=>false end.
Definition bound_call_signature (p:prog 64):=match p with DecCall k sh f args _=>Some(k,sh,f,args)|_=>None end.
Definition receipt_push_signature stable:=Some(list_slot_name stable,One,strlit "lst_push",receipt_list_args stable).
Definition push_command (p:prog 64):=match p with DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "lst_push")|_=>false end.
Example receipt_push_bindings :
map bound_call_signature(filter push_command(invariant_sites receipt_leaf receipt_prefix))=
[receipt_push_signature false;receipt_push_signature true].
Proof. vm_compute;reflexivity. Qed.
Example pushed_store_origins:forall stable,
receipt_origins(pushed_store_mark stable)(pushed_store_parent stable) /\
receipt_origins(pushed_store_parent stable)push_parent_mark /\
map bound_call_signature(guest_sites(immediate_mark(pushed_store_parent stable))receipt_prefix)=
[receipt_push_signature stable;receipt_push_signature stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition receipt_vector_slots {F}(s:state 64 F) frame:=forall stable tail u l,
reached receipt_prefix s (DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail)u ->
eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->returning_log_slot u l (cells frame).

Lemma receipt_push_entry {F}stable (u:state 64 F)b ls rt:
code u=guest_table ->Qz7e.entry_call u (strlit "lst_push")(receipt_list_args stable)b ls rt ->
exists l,eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) /\ b=function_body guestFn_lst_push /\
set_locals ls(dec_clock u)=log_push_entry u l.
Proof.
intros C(vs & A & L & _);cbn [receipt_list_args extra.OPT_MMAP]in A.
destruct(eval u (gas_load(strlit "bo")(list_slot_offset stable)))as[val|]eqn:E;[|discriminate A].
destruct(scalar_load_word u _ _ E)as[l ->];injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exists l;repeat split.
Qed.

Lemma push_signature_site stable p:bound_call_signature p=receipt_push_signature stable ->
exists tail,p=DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail.
Proof. destruct p;try discriminate;intro E;injection E as -> -> -> ->;eauto. Qed.

Theorem receipt_push_invocation {F}(s:state 64 F) frame p args:
code s=guest_table -> receipt_vector_slots s frame ->List.In p(invariant_sites receipt_leaf receipt_prefix) ->
calls_here p (strlit "lst_push") args ->
preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p (strlit "lst_push")args.
Proof.
intros C Slots In Here.
assert(Push:push_command p=true)by(destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Member:List.In p(filter push_command(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
pose proof(in_map bound_call_signature _ _ Member)as Sig;rewrite receipt_push_bindings in Sig.
assert(Site:exists stable tail,p=DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply push_signature_site;symmetry;exact E. }
destruct Site as(stable & tail & ->);destruct Here as(_ & <-).
intros u b ls rt r z At Live Enter Run Flow.
pose proof(path_code _ _ C _ _ At)as Cu.
destruct(receipt_push_entry stable u b ls rt Cu Enter)as(l & Operand & -> & State).
destruct(receipt_push_returns (set_locals ls(dec_clock u)) z r Cu Run Flow)as[v ->].
rewrite State in Run;destruct(Slots stable tail u l At Operand z v Run)as(ptr & _ & Keep).
apply(holds_local frame(memory u)(memory z));[|exact Live];intros a Own;exact(proj2(Keep a Own)).
Qed.

Theorem pushed_destination_separate {F}stable (s u:state 64 F) frame dst:
code s=guest_table ->receipt_vector_slots s frame ->reached receipt_prefix s (pushed_store stable)u ->
eval u (Var Local(list_slot_name stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(pushed_store_origins stable)as(First & Second & Shapes).
assert(Mark:pushed_store_mark stable(pushed_store stable)=true)by(destruct stable;reflexivity).
destruct(receipt_parent _ _ _ _ _ First C At Mark)as(q & y & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [pushed_store_parent]in Q;apply andb_true_iff in Q as(L & R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:pushed_store_parent stable(Seq(pushed_store stable) q2)=true)by(cbn [pushed_store_parent];rewrite Mark,R;reflexivity).
destruct(receipt_parent _ _ _ _ _ Second C Seen SeqMark)as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [push_parent_mark]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup) as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(reached_selected (immediate_mark(pushed_store_parent stable)) _ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map bound_call_signature _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:bound_call_signature cmd=receipt_push_signature stable)by(destruct Sig as[<-|[<-|[]]];reflexivity) end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
destruct(receipt_push_entry stable _ _ _ _ Cx H)as(l0 & Operand & Body & State);subst;rewrite State in * end.
rewrite Eshape in Prev.
match goal with H:evaluate(function_body guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _ =>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr & Value & Keep)end.
rewrite Value in Addr.
cbn [eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as <-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
End Qz1096.

Module Qz1097.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2b8 Qz2f5 Qz2f4 Qz4f6 Qz480.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Closed.
Variable tag:mlstring.
Variable allowed:funname->bool.
Definition exception_leaf (p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>false
|panLang.Break|panLang.Continue|Primitive _ _ _=>false
|_=>negb(avoids_exception tag (fun _=>false) p) end.
Hypothesis table_closed:forallb(excluded_entry exception_leaf allowed)(functions guestAst)=true.
Local Lemma leaf_contracts {F} (f:funname)(vs:list(panSem.v 64)) b ls rt:
(fun _:funname=>false) f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@excludes_tag tag F b.
Proof. discriminate 1. Qed.
Lemma closed_exception_free {F}(x:prog 64*state 64 F):
code(snd x)=guest_table ->excludes_site exception_leaf allowed(fst x)=true ->
forall err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q err t E.
assert(Desc:forall q u,child_run p st q u ->forall z,evaluate(q,u)<>(Some(Exception tag err),z)).
{ intros q u Step;apply(IH(q,u)(child_decreases _ _ _ _ Step)).
- exact(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root p st) Step)).
- exact(exclusion_step _ _ table_closed _ _ _ _ Cs Step Q). }
assert(Leaf:avoids_exception tag (fun _=>false) p=true ->False).
{ intros Safe;exact(@avoids_exception_sound tag (fun _=>false) (@leaf_contracts) F p Safe st t err Cs E). }
clear IH;destruct p;try solve[apply Leaf;cbn [excludes_site exception_leaf] in Q;
rewrite Bool.andb_true_r,Bool.negb_involutive in Q;exact Q].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try discriminate E.
all:try solve[destruct(OPT_MMAP _ _) as [vs|] in E;[destruct(pan_primop _ _) in E;[destruct(is_valid_value _ _ _ _) in E|]|];discriminate E].
- destruct(eval st e) as [v|] eqn:V;[|discriminate E];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ B).
- destruct(evaluate(p1,st)) as [[res|] u] eqn:L.
+ injection E as -> <-;exact(Desc _ _ (seq_left_run _ _ _) _ L).
+ exact(Desc _ _ (seq_right_run _ _ _ _ L) _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate E;pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by(intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ R)].
all:exact(Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto)) _ E).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res as [| | | |val|label exn|event]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct o as [[[[k name]|] h]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
+ pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) u) as D.
destruct o as [[dst [[caught [binding body]]|]]|];try solve[injection E as -> -> _;exact(D B)].
destruct(bool_decide(label=caught)) eqn:T;[apply bool_decide_spec in T;subst caught|injection E as -> -> _;exact(D B)].
destruct(FLOOKUP(eshapes st)label) as [shape|] eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E];apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ E).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Ent:entry_call st m0 l b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res|];try discriminate E.
+ destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
exact(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent B S T) _ Tail).
+ injection E as -> -> _;exact(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Ent) _ B).
Qed.
End Closed.
End Qz1097.

Module Qz1098.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Definition receipt_field_source high:= RField(if high:bool then 1 else 0)(Var Local(strlit "rc")):exp 64.
End Qz1098.

Module Qz1099.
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
Import Qz2a0 Qz3 Qz1 Qz159 Qz17e Qz15f Qz17 Qz63 Qz5 Qz93 Qz162 Qz4b.
Import Qza4.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation cpbody:=(function_body guestFn_acct_copy).
Lemma acct_copy_range {F}(s t:state 64 F)hp rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=heap_next hp(n2w 56)in rv=ValWord hp /\w2n hp+56<=w2n next<=w2n heap_limit /\globals t=globals s |+(strlit "heap_ptr",ValWord next) /\ unchanged_around_bytes s t (w2n hp) 56.
Proof.
intros M H Hi Run next;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & last & Args & Look & Alloc & Tail & ->).
change(Some[ValWord(n2w 56)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z(n2w 56) val(proj1 M)eq_refl Alloc)as(base & Ptr & Grow & Top & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Grow Hi).
set(b:=set_var(strlit "b")(ValWord hp)(set_locals(locals s)z))in *.
set(copy:=copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))).
destruct(returning_sequence copy (panLang.Return(Var Local(strlit "b"))) b last rv eq_refl Tail)as(u & Write & Ret).
assert(Cb:code b=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
assert(Key:has_word b(strlit "b")hp)by(unfold b;apply bind_same).
destruct(Qz15f.copy_call_range b u (Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56)) hp 56 Cb Key eq_refl ltac:(vm_compute;reflexivity) ltac:(pose proof(w2n_lt next);change(w2n hp+56<=w2n next)in Grow;lia) Write)as(Lu & Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ copy_globals_env copy eq_refl b u _ Cb Write)).
assert(Ku:has_word u(strlit "b")hp)by(unfold has_word;rewrite Lu;exact Key).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;unfold has_word in Ku;rewrite Ku in Ret;destruct(_<=?_)in Ret;[injection Ret as <- <-|discriminate Ret].
split;[reflexivity|split;[exact(conj Grow Top)|split;[change(globals u=globals s |+(strlit "heap_ptr",ValWord next));rewrite Gu;exact G|intros a Old;change(memory u a=memory s a);rewrite Range by exact Old;exact(f_equal(fun m=>m a)Mem)]]].
Qed.
End Qz1099.

Module Qz109a.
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
Import Qz2a0 Qz3 Qz1 Qz159 Qz17e Qz15f Qz17 Qz63 Qz5 Qz93 Qz162 Qz4b.
Import Qza4.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1099.
Definition fresh_allocation_frame {F}(s t:state 64 F)(floor next:word 64):=
globals t=globals s |+(strlit "heap_ptr",ValWord next) /\forall a,w2n a+8<=w2n floor ->memory t a=memory s a.
Local Abbreviation cpbody:=(function_body guestFn_acct_copy).
Lemma acct_copy_fresh {F}(s t:state 64 F)hp rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=heap_next hp(n2w 56)in rv=ValWord hp /\w2n hp+56<=w2n next<=w2n heap_limit /\fresh_allocation_frame s t hp next.
Proof.
intros M H Hi Run next;destruct(acct_copy_range s t hp rv M H Hi Run)as(R & B & G & Range).
refine(conj R(conj B(conj G _)));intros a Old;exact(Range a(or_introl Old)).
Qed.
End Qz109a.

Module Qz109b.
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
Import Qz109a Qz464 Qz2a0 Qz3 Qzddd Qz1 Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma fresh_account_copy_call {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(account_copy_call,s)=(None,t) ->
has_word t(strlit "a")hp /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\fresh_allocation_frame s t hp(heap_next hp(n2w 56)).
Proof.
intros M H Hi Run.
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Run)as(pc & ls & rt & rv & z & (vs & A & L & NZ) & Body & Frame & Bind).
assert(Fn:FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(acct_copy_fresh en z hp rv M H Hi Body)as(-> & Bound & G & W)end.
split;[unfold has_word;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Bound|]].
split;[change(globals(state_frame t)=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Frame;exact G|intros a Low;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(W a Low)].
Qed.
Lemma account_update_before_commit {F} root (start b fin:state 64 F) hp rv:
mapped start ->reached root start after_account_lookup b ->heap_ptr_at b hp ->w2n hp<=w2n heap_limit ->
evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin) ->
exists mid post,reached root start commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) /\state_frame fin=state_frame post /\clock fin=clock post /\
fresh_allocation_frame b mid hp(heap_next hp(n2w 56)) /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\
memaddrs mid=memaddrs b /\be mid=be b.
Proof.
intros M Next H Hi Rest.
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached root start after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached root start commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu].
Qed.
End Qz109b.

Module Qz109c.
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
Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Definition returning_account_leaf {F} root (start:state 64 F) body (P Q:state 64 F->Prop):=
forall u v rv,reached root start body u ->evaluate(body,u)=(Some(panSem.Return rv),v) ->P u ->Q v.
Definition funded_heap_assertion {F}(frame:heap_assertion)(s:state 64 F):=
holds frame(memory s) /\exists hp,heap_ptr_at s hp /\owned_below frame hp /\w2n hp<=w2n heap_limit.
Lemma commit_balance_returns_frame {F} root (start mid post:state 64 F) frame rv:
mapped start ->returning_account_leaf root start commit_body (funded_heap_assertion frame) (fun s=>holds frame(memory s)) ->
reached root start commit_balance mid ->funded_heap_assertion frame mid ->
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) ->holds frame(memory post).
Proof.
intros M Commit At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At) Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun Ready)as Kept.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
change(holds frame(memory(state_frame u)));rewrite Frame;exact Kept.
Qed.
Theorem credit_preserves_older_frame {F} root (start:state 64 F) frame:
mapped start ->
returning_account_leaf root start lookup_body (fun s=>holds frame(memory s)) (funded_heap_assertion frame) ->
returning_account_leaf root start commit_body (funded_heap_assertion frame) (fun s=>holds frame(memory s)) ->
returning_account_leaf root start credit_body (fun s=>holds frame(memory s)) (fun s=>holds frame(memory s)).
Proof.
intros M Lookup Commit s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
destruct(Lookup _ _ _ Enter Look Input)as(Live & hp & H & Owned & Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(account_update_before_commit _ start b fin hp rv M Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & _).
assert(Ready:funded_heap_assertion frame mid).
{ split;[exact(frame_below frame hp (memory b)(memory mid) W Owned Live)|].
exists(heap_next hp(n2w 56));split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[intros a Own;specialize(Owned a Own);lia|lia]]. }
pose proof(commit_balance_returns_frame _ _ _ _ _ _ M Commit At Ready After)as Kept.
change(holds frame(memory(state_frame t)));rewrite End;change(holds frame(memory(state_frame fin)));rewrite Finish;exact Kept.
Qed.
End Qz109c.

Module Qz109d.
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
Import Qz2a0 Qz3 Qzddd Qz1 Qz109b Qz109c Qz46 Qz4d Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz70 Qz162 Qz1a2 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).
Definition clear_after_destroy:=match clear_body with Seq _ q=>q|_=>Skip end.
Definition clear_after_lookup:=match clear_after_destroy with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition clear_first_store:=match clear_after_lookup with Seq _ q=>q|_=>Skip end.
Definition clear_last_store:=match clear_first_store with Seq _ q=>q|_=>Skip end.

Lemma copied_field_frame {F}(s t:state 64 F)hp off value frame:
mapped s ->has_word s(strlit "a")hp ->w2n hp+off<dimword 64 ->owned_below frame hp ->
holds frame(memory s) ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->
holds frame(memory t) /\globals t=globals s /\has_word t(strlit "a")hp.
Proof.
intros M A Room Owned Live E;destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
split;[|split;[exact G|unfold has_word;rewrite L;exact A]].
apply(holds_local frame (memory s)(memory t));[|exact Live].
intros x Cell;refine(store_above s t _ _ _ (w2n hp) M (increment_eval _ _ _ _ A) _ E x _).
- rewrite frame_slot_offset by exact Room;lia.
- specialize(Owned x Cell);lia.
Qed.
Theorem clear_preserves_older_frame {F} root (start:state 64 F) frame:
mapped start ->
returning_account_leaf root start (function_body guestFn_destroy_storage) (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)) ->
returning_account_leaf root start (function_body guestFn_get_account) (fun s=>holds frame(memory s))(funded_heap_assertion frame) ->
returning_account_leaf root start (function_body guestFn_modify_state_commit)(funded_heap_assertion frame)(fun s=>holds frame(memory s)) ->
returning_account_leaf root start clear_body (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)).
Proof.
intros M Destroy Lookup Commit s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "destroy_storage")args) clear_after_destroy s t rv eq_refl Run)as(u & Invoke & Tail).
destruct(returning_local_call s u None(strlit "destroy_storage")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn D)as ->.
assert(Lu:holds frame(memory u))by(change(holds frame(memory(state_frame u)));rewrite Frame;exact(Destroy _ _ _ Child CallRun Live)).
assert(AtU:reached root start clear_after_destroy u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & _).
assert(Fn2:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ AtU) Fn2 L)as ->.
destruct(Lookup _ _ _ Enter Look Lu)as(Lz & hp & H & Owned & Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence account_copy_call clear_first_store b fin rv eq_refl Rest)as(c & Copy & Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b c hp Mb H Hi Copy)as(Ac & Range & (G & W)).
assert(Lc:holds frame(memory c))by(exact(frame_below frame hp (memory b)(memory c) W Owned Lz)).
assert(AtC:reached root start clear_first_store c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 0))(Const(n2w 0))) clear_last_store c fin rv eq_refl Writes)as(d & Zero & More).
pose proof(w2n_lt(heap_next hp(n2w 56)))as Limit.
destruct(copied_field_frame c d hp 0 _ frame (path_mapped _ _ _ _ M AtC) Ac ltac:(lia) Owned Lc Zero)as(Ld & Gd & Ad).
assert(AtD:reached root start clear_last_store d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash"))) commit_balance d fin rv eq_refl More)as(mid & Hash & After).
destruct(copied_field_frame d mid hp 48 _ frame (path_mapped _ _ _ _ M AtD) Ad ltac:(lia) Owned Ld Hash)as(Lm & Gm & _).
assert(At:reached root start commit_balance mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
assert(Ready:funded_heap_assertion frame mid).
{ split;[exact Lm|];exists(heap_next hp(n2w 56));split;[unfold heap_ptr_at;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity|split;[intros x Cell;specialize(Owned x Cell);lia|lia]]. }
change(holds frame(memory(state_frame t)));rewrite End;exact(commit_balance_returns_frame _ _ _ _ _ _ M Commit At Ready After).
Qed.
End Qz109d.

Module Qz109e.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Definition receipt_helper_names:=map strlit ["create_ether";"encode_receipt";"clear_account_preserving_balance"].
Definition receipt_helper_family:=map strlit [
"_rlp_validate_items_body";"acct_copy";"acct_empty";"acct_is_empty";"acct_new";
"add_to_bloom";"alloc";"clear_account_preserving_balance";"create_ether";"decode_account_from_leaf";
"destroy_account";"destroy_storage";"encode_logs";"encode_receipt";"get_account";
"get_account_optional";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_del";
"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";
"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";
"jset";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";
"logs_bloom";"logs_encoded_bound";"memcpy";"memeq";"memzero";
"modify_state_commit";"mpt_fail";"record_pre_state_read";"rlp_be_len";"rlp_decode_fully";
"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_fail";"rlp_finish_list";
"rlp_header_len";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_header_len";"rlp_list_to_slices";"rlp_put_be";"rlp_read_length";
"rlp_validate_items";"rlp_write_header";"scratch_alloc";"scratch_mark";"scratch_release";
"set_account";"sk_make";"trap_with";"trie_lookup";"trie_walk";
"u256_add";"u256_is_zero";"ws_account_leaf";"ws_get_account_optional"].
Definition receipt_family_member (f:funname):=existsb(fun k=>bool_decide(f=k))receipt_helper_family.
Example checked_receipt_family:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))receipt_family_member)(functions guestAst)=true /\
forallb receipt_family_member receipt_helper_names=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz109e.

Module Qz109f.
Import Base Classical.
Import panLang.
Import panSem.
Import Qz7e Qz31f Qz191 Qz248 Qz391 Qz431 Qz1a3.
Local Opaque evaluate.
Section Origin.
Context {F:Type}.
Definition call_origins (p:prog 64)(s:state 64 F)(q:prog 64)(t:state 64 F):=
forall site u f args b ls rt,reached q t site u ->calls_here site f args ->
Qz7e.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Lemma enter_observed_call p(s:state 64 F)site u f args b ls rt:
reached p s site u ->calls_here site f args ->Qz7e.entry_call u f args b ls rt ->
reached p s b(set_locals ls(dec_clock u)).
Proof.
intros At Here Enter;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply reached_child;[exact At|eapply called_run;exact Enter|exact At|eapply bound_run;exact Enter].
Qed.
Lemma before_mark_call_origins mark p(s:state 64 F):call_origins p s (before_mark mark p)s.
Proof.
revert s;induction p;intros origin site0 state0 fn argv body0 vars retshape At Here Enter;
cbn[before_mark]in At;destruct(mark _)eqn:Hit in At.
all:try solve[destruct(reach_first _ _ _ _ At)as[(<- & <-)|(q & z & Edge & _)];[contradiction|inversion Edge]].
all:try solve[eapply enter_observed_call;[exact At|exact Here|exact Enter]].
all:destruct(reach_first _ _ _ _ At)as[(<- & <-)|(q & z & Edge & Tail)];try contradiction.
all:try solve[eapply reached_child;[apply reached_root|cbn[calls_here]in Here;destruct Here as[-> ->];eapply bound_run;exact Enter]].
all:inversion Edge;subst.
all: first [
eapply reached_trans;[eapply reached_child;[constructor|eapply dec_run;[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply reached_trans;[eapply reached_child;[constructor|apply seq_left_run]|eapply enter_observed_call;[exact Tail|exact Here|exact Enter]]
|eapply reached_trans;[eapply reached_child;[constructor|eapply seq_right_run;eassumption]|exact(IHp2 _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply reached_trans;[eapply reached_child;[constructor|eapply bound_run;eassumption]|eapply enter_observed_call;[exact Tail|exact Here|exact Enter]]
|eapply reached_trans;[eapply reached_child;[constructor|eapply continuation_run;first[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]].
Qed.
End Origin.
End Qz109f.

Module Qz10a0.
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
Import Qz72 Qz3 Qz109c Qz357 Qz356 Qz39b Qz17 Qz2ff Qz19d Qz50 Qz40a Qzc2c Qz65a Qz5 Qz954 Qz1a2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation empty_body:=(function_body guestFn_acct_empty).
Local Abbreviation get_body:=(function_body guestFn_get_account).
Definition after_optional:=match get_body with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qz10a0.

Module Qz10a1.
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
Lemma scoped_sole_parent {F} root mark parent (wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
mark root=false ->collect_sites(immediate_mark mark)root=[] ->code wrapper=guest_table ->
reached root wrapper q u ->mark q=true ->
exists x,reached root wrapper parent x /\child_run parent x q u.
Proof.
intros ((D & P) & Only & _) Good Off Empty C At Mark.
destruct(reached_incoming mark _ _ D P root wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Visit Here)as I.
unfold guest_sites in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map (collect_decl(immediate_mark mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma scoped_fresh_destination {F} root (wrapper caller:state 64 F)(floor:N) call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qz5da.writer_family)(functions guestAst)=true) ->
collect_sites(immediate_mark mark)root=[] ->collect_sites(immediate_mark seqmark)root=[] ->output_tail_floor_check root=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=guest_table ->pointer_property(above_floor floor)wrapper ->
reached root wrapper call caller ->
exists dst,has_word caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(scoped_sole_parent root mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(scoped_sole_parent root seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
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

Import Qzfe3 Qzfe5.
End Qz10a1.

Module Qz10a2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz3a5 Qz1 Qz39b Qz638 Qz46b Qz46c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8 Qz5d9 Qz5db Qz5da.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Definition lookup_family_member f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"_rlp_validate_items_body";"alloc";"decode_account_from_leaf";"get_account_optional";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";
"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";
"memeq";"memzero";"mpt_fail";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"trap_with";"trie_lookup";"trie_walk";
"ws_account_leaf";"ws_get_account_optional"]).
Example only_lookup_hash:forallb(excluded_entry other_dispatch_hash lookup_family_member)(functions guestAst)=true /\
excludes_site other_dispatch_hash lookup_family_member query=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition receipt_sponge {F}(s:state 64 F)(base:word 64):=w2n sponge_frontier<=w2n base /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Example fixed_receipt_sponge:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->
keeps_key k after_keccak_init message_wrapper=true /\keeps_key k after_keccak_init receipt_prefix=true /\scratch_key_table k=true.
Proof. intros k[<-|[<-|[]]];vm_compute;repeat split;reflexivity. Qed.
Theorem returned_receipt_sponge {F}(start wrapper ret:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start message_wrapper wrapper ->
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord base)),ret) ->receipt_sponge ret base.
Proof.
intros M B Enter Run;pose proof(path_code _ _ (proj1 M) _ _ Enter)as C.
destruct(message_buffer_allocated _ _ _ C Run)as(out & V & Hp & _);unfold ValWord in V;injection V as <-.
destruct(wrapper_sponge_region start wrapper base M B Enter Hp)as(Floor & Layout).
destruct(Layout _ _ (reached_root _ _))as(St & Pad & Rest).
assert(Keep:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals ret)k=FLOOKUP(globals wrapper)k).
{ intros k Name;destruct(fixed_receipt_sponge k Name)as(G & _ & T);exact(run_keeps_key _ _ T (message_wrapper,wrapper) C G _ _ Run). }
split;[exact Floor|unfold keccak_scratch_layout;rewrite(Keep _ ltac:(left;reflexivity)),(Keep _ ltac:(right;left;reflexivity));auto].
Qed.


Lemma exact_account_hash p:hash_site p=true ->p=account_hash.
Proof.
destruct p;try discriminate 1;unfold hash_site;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F & A) & N) & H);apply bool_decide_spec in F,A,N,H;subst;reflexivity.
Qed.
End Qz10a2.

Module Qz10a3.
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
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).




Example lookup_nibble_arguments:
forallb(excluded_entry invalid_key_copy receipt_family_member)(functions guestAst)=true /\
excludes_site invalid_key_copy receipt_family_member query=true /\keeps_key nibble_key after_mpt_calls receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz10a3.

Module Qz10a4.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz191 Qz248 Qz7e Qz51.
Open Scope N_scope.
Local Opaque evaluate.

Theorem before_mark_clock {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\clock t=clock u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as (t & Tail & Mem).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite H0.
destruct(bool_decide _) eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
- cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as (t & Tail & Mem);destruct H0 as (vs & Args & Look & Cl).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
Import Qz63b.
End Qz10a4.

Module Qz10a5.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Definition list_growth:=match function_body guestFn_lst_push with
|Dec _ _ _ (Dec _ _ _ (Seq (If _ yes _) _))=>yes|_=>panLang.Skip end.
Local Lemma split_normal {F} p q (s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto]. Qed.

Theorem growing_log_storage {F}(s t:state 64 F) l hp count:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "esz")(n2w 8) ->has_word s(strlit "cap")(n2w count) ->
has_word s(strlit "n")(n2w count) ->has_word s(strlit "l")l ->
evaluate(list_growth,s)=(None,t) ->
gas_cell t l 0=panSem.Word hp /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(8*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w 8:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(8*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by lia.
destruct(split_normal _ _ _ _ Tail)as(u & Copy & Stores);destruct(split_normal _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:has_word b(strlit "np")hp /\has_word b(strlit "esz")(n2w 8) /\has_word b(strlit "n")(n2w count) /\has_word b(strlit "cap")(n2w count) /\has_word b(strlit "l")l)by(unfold has_word;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _ [?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(8*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w 8:word 64)*n2w count)%w))=Some(ValWord(n2w(8*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp (8*count) (proj1 Mb) Np Len ltac:(change(w2n(heap_next hp(n2w(8*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Copy)as(Loc & Keep)
end.
assert(Lu:has_word u(strlit "l")l)by(unfold has_word;now rewrite Loc).
assert(Npu:has_word u(strlit "np")hp)by(unfold has_word;now rewrite Loc).
destruct(stored_word u v _ (Var Local(strlit "np")) _ hp (increment_eval u _ l (n2w 0) Lu) Npu Put)as(_ & Base & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Lv.
assert(Lv':has_word v(strlit "l")l)by(unfold has_word;now rewrite Lv,Loc).
assert(Cv:has_word v(strlit "cap")(n2w count))by(unfold has_word;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ l (n2w 16) Lv') Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold gas_cell;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold gas_cell;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold leave_local;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(store_keeps_bindings _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End Qz10a5.

Module Qz10a6.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Theorem full_log_slot_state {F}(s t:state 64 F) l hp count rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 8) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w /\gas_cell t l 0=panSem.Word hp /\gas_cell t l 8=panSem.Word(n2w(count+1)) /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w 8:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")n /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(growing_log_storage entry g l hp count M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:has_word g(strlit "l")l /\has_word g(strlit "n")n /\has_word g(strlit "esz")esz)by(unfold has_word;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval g _ l (n2w 8) Lg) (increment_eval g _ n (n2w 1) Ng) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word hp).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u (l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u (l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.

Theorem full_log_slot {F}(s t:state 64 F) l hp count rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 8) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
destruct(full_log_slot_state s t l hp count rv M H Lim Room List Size N Cap Run)as(Ptr & _ & _ & _ & Span & Keep);auto.
Qed.
End Qz10a6.

Module Qz10a7.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a6 Qz39b.
Definition growing_log_cells (l hp:word 64)(count:N):footprint:=fun a=>
(exists i,List.In i [0;8;16] /\a=(l+n2w i)%w) \/
(w2n hp<w2n a+8 /\w2n a<w2n hp+8*(count+1)).
Definition spare_log_cells (l data n:word 64):footprint:=fun a=>a=(l+n2w 8)%w \/a=(data+n*n2w 8)%w.
Lemma log_slot_from_layout {F}(s:state 64 F)l data hp count cap P:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w cap) ->
(count<cap ->disjoint_cells P (spare_log_cells l data (n2w count))) ->
(count=cap ->w2n hp+16*count<=w2n heap_limit ->disjoint_cells P (growing_log_cells l hp count)) ->
returning_log_slot s l P.
Proof.
intros M H Limit Size Fit Base N Cap Spare Grow z rv Run;set(en:=log_push_entry s l)in *.
destruct(N.lt_ge_cases count cap)as[Room|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(spare_list_slot en z l data (n2w count) (n2w cap) (n2w 8) rv eq_refl eq_refl Base N Cap Lt Run)as(-> & _ & Keep).
exists(data+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Spare Room a Read);split;[intro Eq;apply Spare;now right|apply Keep;intro Eq;apply Spare;now left]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(full_log_slot en z l hp count rv M H Limit Size eq_refl eq_refl N Cap Run)as(-> & Span & Keep).
assert(Addr:w2n(hp+n2w count*n2w 8)%w=w2n hp+count*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);reflexivity).
exists(hp+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Grow eq_refl Span a Read);split].
+ intro Eq;subst a;apply Grow;right;rewrite Addr;lia.
+ apply Keep;[destruct(N.le_gt_cases(w2n a+8)(w2n hp));[auto|right;apply NNPP;intro No;apply Grow;right;lia]|].
intros i I Eq;apply Grow;left;exists i;auto.
Qed.
End Qz10a7.

Module Qz10a8.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a6 Qz10a7 Qz39b.
Definition vector_words {F}(s:state 64 F) l data count cap:=
gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word(n2w count) /\gas_cell s l 16=panSem.Word(n2w cap).
Theorem pushed_log_header {F}(s t:state 64 F) l data hp count cap rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
vector_words s l data count cap ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
rv=ValWord(base+n2w count*n2w 8)%w /\vector_words t l base (count+1) capacity /\
(spare=false ->w2n hp+16*cap<=w2n heap_limit).
Proof.
intros M Hp Limit Size Fit (Base & N & Cap) Run;cbn zeta;set(en:=log_push_entry s l)in *.
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(spare_list_slot en t l data (n2w count)(n2w cap)(n2w 8) rv eq_refl eq_refl Base N Cap Lt Run)as(-> & Count & Keep).
split;[reflexivity|split;[|discriminate]];unfold vector_words;rewrite <-word_add_n2w;split;[|split;[exact Count|]];
unfold gas_cell;rewrite Keep;[exact Base|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact Cap|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst cap.
destruct(full_log_slot_state en t l hp count rv M Hp Limit Size eq_refl eq_refl N Cap Run)as(-> & B & C & K & Span & _).
unfold vector_words;rewrite(N.mul_comm 2 count);auto.
Qed.
End Qz10a8.

Module Qz10a9.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1098 Qz10a7 Qz10a8 Qz95b.
Definition separate_from_output (out base:word 64) bytes:=
(w2n base+bytes<=w2n out \/ w2n out+96<=w2n base) /\w2n base+bytes<=w2n heap_limit.








Example push_excludes_heap_writers:forallb(excluded_entry push_parent_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz10a9.

Module Qz10aa.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Definition before_receipt_message:=outside_names(map strlit
["execute_block";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example receipt_key_checks:
forallb(cut_entry tail_marker message_entry_observer before_receipt_message)(functions guestAst)=true /\
before_cut tail_marker message_entry_observer before_receipt_message Qz1d.entry_call=true /\
before_cut tail_marker message_entry_observer before_receipt_message message_wrapper=false /\
keeps_key sk_key after_init_name message_wrapper=true /\ keeps_key sk_key after_init_name receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wrapper_after_attempt_init {F}(start en:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start message_wrapper en ->
exists st,reached Qz1d.entry_call start initialized_attempt_tail st /\reached initialized_attempt_tail st message_wrapper en.
Proof.
intros C Enter;destruct receipt_key_checks as(Closed & Init & Bad & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Enter)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
exists st;auto.
Qed.
End Qz10aa.

Module Qz10ab.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import Qz2f4 Qz634 Qz5da Qz31b Qz31a Qz5d6 Qz319 Qz316 Qz5f9 Qz5db ProtectedGlobal Qz31c Qz5d9 Qz5dc Qz5dd Qzfe5.
Definition receipt_writer_observer(p:prog 64):=match p with
|Seq(Call _ f _) _=>bool_decide(f=strlit "htab_set")
|DecCall k _ f _ _=>bool_decide(k=strlit "old") &&bool_decide(f=strlit "htab_get")
|_=>false end.
End Qz10ab.

Module Qz10ac.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Qz1 Qzd7 Qz384 Qz885 Qz1b Qz29f Qz5 Qz3 Qz195.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition receipt_tag_address:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Definition receipt_tagged_pair:=panLang.RStruct[receipt_tag_address;Op asm.Add[loc "w";Const(n2w 1)]].
Definition receipt_plain_pair:=panLang.RStruct[loc "start";loc "w"].
Lemma receipt_tag_result {F} g val(s t:state 64 F) buf w ret:
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "w")w ->
evaluate(Seq(If g(Seq(StoreByte receipt_tag_address val)(panLang.Return receipt_tagged_pair))Skip)
(panLang.Return receipt_plain_pair),s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(w+n2w 1)%w] \/
ret=panSem.RStruct[ValWord(buf+n2w 1)%w;ValWord w].
Proof.
intros Start Width Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;right;pose proof(returned_expression _ _ _ _ Run)as R.
cbn[receipt_plain_pair eval OPT_MMAP loc]in R;rewrite Start,Width in R;injection R as <-;reflexivity. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(after_byte_store _ _ _ _ _ _ Body)as(u & Put & R).
pose proof(returned_expression _ _ _ _ R)as E;pose proof(store_byte_locals _ _ _ _ Put)as L.
left;cbn[receipt_tagged_pair receipt_tag_address eval OPT_MMAP loc]in E;rewrite L,Start,Width in E.
change(Some(panSem.RStruct[ValWord((buf+n2w 1)-n2w 1)%w;ValWord(w+(n2w 1+n2w 0))%w])=Some ret)in E.
rewrite WORD_ADD_SUB,(proj1 WORD_ADD_0)in E;injection E as <-;reflexivity.
- destruct(seq_done _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;
destruct(eval u receipt_tagged_pair);[destruct(_<=?_)|];discriminate Bad.
Qed.

Import Parameters.
Definition receipt_encoding_result(buf:word 64)(yes no:exp 64)ret:Prop:=
yes=receipt_tagged_pair ->no=receipt_plain_pair ->64<=w2n buf ->
exists ptr n,(ptr=buf \/ptr=(buf+n2w 1)%w) /\1<=n<=heapEnd /\
ret=panSem.RStruct[ValWord ptr;ValWord(n2w n)].
End Qz10ac.

Module Qz10ad.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Definition log_rows := While(Cmp asm.Less(loc "i")(loc "n"))log_entry_body.
Definition row_cursor {F}(s t:state 64 F)base:=mapped t /\exists next,has_word t(strlit "q")next /\
base<=w2n next<=heapEnd+49 /\globals t=globals s /\older_words s t base.
Theorem completed_log_rows {F}(s t:state 64 F) q:
mapped s ->has_word s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(log_rows,s)=(None,t) ->row_cursor s t (w2n q).
Proof.
intros M Q Fit;apply(normal_while_invariant(fun u=>row_cursor s u (w2n q)) _ log_entry_body).
- reflexivity.
- intros;assumption.
- intros u v(Mu & p & P & Bound & G & Old) Run.
destruct(completed_log_row u v p Mu P (proj2 Bound) Run)as(next & N & Range & Gv & Mem).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|exists next;split;[exact N|split;[lia|split;[congruence|]]]].
intros a A;rewrite Mem by lia;exact(Old a A).
- split;[exact M|exists q;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
Definition finish_logs:=DecCall(strlit "total")One(strlit "rlp_finish_list")[loc "dst";loc "q"](panLang.Return(loc "total")).
Theorem encoded_logs_range {F}(s t:state 64 F) dst ret:
mapped s ->has_word s(strlit "dst")dst ->w2n dst<=heapEnd+40 ->
evaluate(function_body guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->
exists size,1<=size /\w2n dst+size<=heapEnd+49 /\ret=ValWord(n2w size) /\globals t=globals s /\older_words s t (w2n dst).
Proof.
intros M D Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q & z2 & Read & Run3 & ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in * end.
assert(Du:has_word u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(increment_eval _ _ _ _ Du)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i & z3 & _ & Run4 & ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq log_rows finish_logs,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(seq_return_after log_rows finish_logs head z3 ret (fun a b w E=>byte_flow_sound log_rows eq_refl a b _ E) Run4)as(v & Loop & Tail).
assert(Dh:has_word head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:has_word head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply frame_slot_offset;lia).
destruct(completed_log_rows head v base M Q ltac:(lia) Loop)as(Mv & endp & E & Bound & Gv & Mem).
assert(Dv:has_word v(strlit "dst")dst)by(unfold has_word;rewrite(framed_sound(strlit "dst")log_rows eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & R & ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:has_word entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry mid dst payload val Mv De Ee ltac:(lia) Call)as(-> & G & W).
set(size:=header_width(n2w payload)+payload)in *.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn [eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return _ _ _ _ _ Result R)as(-> & ->).
pose proof(header_width_bounds(n2w payload));exists size;split;[unfold size;lia|split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(left;lia);apply Mem;lia.
Qed.
End Qz10ad.

Module Qz10ae.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import Qz10ad Qz384 Qz885.
Definition tag_byte_addr:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Lemma optional_receipt_tag {F} g val yes no (s t:state 64 F) buf ret:
has_word s(strlit "start")(buf+n2w 1)%w ->
evaluate(Seq(If g(Seq(StoreByte tag_byte_addr val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\older_words s t (w2n buf).
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn [evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(after_byte_store _ _ _ _ _ _ Body)as(u & Put & R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s tag_byte_addr=Some(ValWord buf))by(unfold tag_byte_addr;cbn [eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(byte_write_range _ _ _ _ buf (w2n buf) 1 D ltac:(lia) Put)as(_ & Gl & W);split;[exact Gl|intros a Low;apply W;left;exact Low].
- destruct(seq_done _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn [evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Definition receipt_bloom_write:=width_call(strlit "rlp_encode_bytes")[loc "p";loc "bloom";Const(n2w 256)].
Definition receipt_logs_write:=width_call(strlit "encode_logs")[loc "p";loc "logs"].
Lemma receipt_logs_call {F}(s t:state 64 F) p:
mapped s ->has_word s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(receipt_logs_write,s)=(None,t) ->
exists size,has_word t(strlit "w")(n2w size) /\1<=size /\w2n p+size<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;destruct(eval s(loc "logs"))as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(function_body guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(encoded_logs_range entry z p val M D Fit Run)as(k & Lo & End & -> & G & W).
exists k;split;[at_words|split;[exact Lo|split;[exact End|split;[exact G|split;[exact W|]]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz10ae.

Module Qz10af.
Import Qz10ac.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import Qz10ad Qz384 Qz885.
Import Qz10ae.
Definition finish_receipt_tail(g yes no:exp 64):prog 64:=
Seq receipt_bloom_write(Seq(copy_width "p" "p")(Seq receipt_logs_write(Seq(copy_width "p" "p")
(Seq(finish_at "start" "p")(Seq(If g(Seq(StoreByte tag_byte_addr(loc "tx_type"))(panLang.Return yes))Skip)(panLang.Return no)))))).
Theorem finished_receipt_result {F}(s t:state 64 F) buf p g yes no ret:
mapped s ->has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(finish_receipt_tail g yes no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf yes no ret /\
(globals t=globals s /\older_words s t (w2n buf)).
Proof.
intros M S P Low Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returning_sequence receipt_bloom_write _ _ _ _ eq_refl Run)as(a & Bloom & Rest).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest)as(b & Inc & Tail).
destruct(receipt_data_call s a (loc "p")(loc "bloom")(Const(n2w 256)) p M P ltac:(lia) Bloom)as(n & Wa & N & End & Ga & A & La).
unfold string_frontier in End.
assert(Pa:has_word a(strlit "p")p)by(unfold has_word;rewrite La by discriminate;exact P).
pose proof(copy_width_effect "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in *.
assert(B:has_word b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply frame_slot_offset;lia).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(returning_sequence receipt_logs_write _ _ _ _ eq_refl Tail)as(c & Logs & Rest2).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest2)as(d & Inc2 & Tail2).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Bloom M).
destruct(receipt_logs_call b c pb Ma B ltac:(lia) Logs)as(k & Wc & K & Bound & Gc & C & Lc).
assert(Pc:has_word c(strlit "p")pb)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in *.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply frame_slot_offset;lia).
assert(D:has_word d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:has_word d(strlit "start")(buf+n2w 1)%w)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply frame_slot_offset;lia).
destruct(returning_sequence(finish_at "start" "p") _ _ _ _ eq_refl Tail2)as(e & Compact & Tag).
destruct(receipt_finish_call d e (loc "start")(loc "p")(buf+n2w 1)%w pd (mapped_preserved _ _ _ _ Logs Ma) Sd D ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Se:has_word e(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite Le by discriminate;exact Sd).
split.
{ intros -> -> Floor.
destruct(receipt_tag_result g (loc "tx_type") e t buf (n2w h) ret Se We Tag)as[Yes|No].
- exists buf,(h+1);split;[left;reflexivity|split;[lia|now rewrite word_add_n2w in Yes]].
- exists (buf+n2w 1)%w,h;split;[right;reflexivity|split;[lia|exact No]]. }
destruct(optional_receipt_tag _ _ _ _ e t buf ret Se Tag)as(Gt & W).
split;[exact(eq_trans Gt(eq_trans Ge(eq_trans Gc Ga)))|intros addr Old;rewrite W,Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia].
Qed.
End Qz10af.

Module Qz10b0.
Import Qz10ac.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import ast.
Import Qz162 Qz1085 Qz7ce Qzb24 Qz4b Qz7cc Qz6a2 Qz3fc Qz400 Qz39b Qz7 Qz51 Qz885.
Import Qz1086 Qz50e Qz2f5 Qz435.
Import Qz1087 Qz4d4.
Import Qz1088 Qz10af.
Definition receipt_bloom_call:=discard "logs_bloom"[loc "logs";loc "bloom"].
Definition receipt_bloom_scope g y no:=DecCall(strlit "bloom") One(strlit "alloc")[Const(n2w 256)]
(Seq receipt_bloom_call (finish_receipt_tail g y no)).
Lemma receipt_bloom_scope_result {F}(s t:state 64 F) hp buf p st pad front g y no ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(receipt_bloom_scope g y no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf y no ret /\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n buf ->memory t addr=memory s addr).
Proof.
intros M H Fit S Start P Older Lo Bound Run.
destruct(exact_allocate_binding s t (strlit "bloom")(Const(n2w 256)) _ 256 hp ret M H Fit ltac:(vm_compute;reflexivity) eq_refl Run)as(b & fin & Mb & L & Mem & Hb & Room & Top & Body & Last & _ & G).
destruct(returning_sequence receipt_bloom_call _ _ _ _ eq_refl Body)as(u & Call & Tail).
assert(Ob:has_word b(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:has_word b(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:keccak_scratch_layout b st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Call Mb).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Bloom & _ & ->).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Ob in Args;destruct(FLOOKUP(locals b)(strlit "logs"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
destruct(finished_receipt_result _ fin buf p g y no ret Mu Sb Pb Lo Bound Tail)as(Result & _ & W);split;[exact Result|].
intros a High Low;rewrite Last,W by exact Low;change(memory z a=memory s a).
rewrite(logs_bloom_frame entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia) Bloom a High ltac:(lia) ltac:(lia));exact(f_equal(fun m=>m a)Mem).
Qed.
End Qz10b0.

Module Qz10b1.
Import Qz10ac.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import ast.
Import Qz162 Qz1085 Qz7ce Qzb24 Qz4b Qz7cc Qz6a2 Qz3fc Qz400 Qz39b Qz7 Qz51 Qz885.
Import Qz1086 Qz50e Qz2f5 Qz435.
Import Qz1087 Qz4d4.
Import Qz1088 Qz10af.
Import Qz10b0 Qz1083 Qz10ae.
Definition status_arm n:=Seq(StoreByte(loc "p")(Const(n2w n)))(Assign Local(strlit "w")(Const(n2w 1))).
Definition receipt_status g:=If g(status_arm 1)(status_arm 128).
Lemma status_write {F}(s t:state 64 F)g p:has_word s(strlit "p")p ->
evaluate(receipt_status g,s)=(None,t) ->
locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\older_words s t (w2n p).
Proof.
intros P Run;assert(Arm:forall n,evaluate(status_arm n,s)=(None,t) ->locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\older_words s t(w2n p)).
{ intros n E;destruct(seq_done _ _ _ _ E)as(u & Put & SetW);destruct(assignment_state _ _ _ _ SetW)as(v & [= <-] & ->).
destruct(byte_write_range (loc "p") _ _ _ p (w2n p) 1 P ltac:(lia) Put)as(L & G & W).
split;[cbn [set_var set_locals locals];now rewrite L|split;[exact G|intros a Low;apply W;left;exact Low]]. }
rewrite evaluate_eqn in Run;cbn [receipt_status evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Lemma join_normal_steps {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Definition receipt_fields guard g yes no:=Seq(receipt_status guard)(Seq(copy_width "p" "p")
(Seq(width_call(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])(Seq(copy_width "p" "p")(receipt_bloom_scope g yes no)))).
Theorem receipt_fields_result {F}(s t:state 64 F) buf hp st pad front guard g yes no ret:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf yes no ret /\
(forall a,w2n front<=w2n a ->w2n a+8<=w2n buf ->memory t a=memory s a).
Proof.
intros M H Room S St P Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(seq_return_after(receipt_status guard) _ _ _ _ (fun a b w E=>byte_flow_sound (receipt_status guard) eq_refl a b _ E) Run)as(u & Status & Tail).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail)as(v & Advance & Tail2).
destruct(status_write s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(returning_sequence(width_call(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"]) _ _ _ _ eq_refl Tail2)as(x & Word & Tail3).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail3)as(y & Inc & Scope).
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
destruct(receipt_bloom_scope_result y t hp buf _ st pad front g yes no ret (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout Sy Py (proj1 Room) ltac:(lia) ltac:(lia) Scope)as[Result Frame];split;[exact Result|].
intros a High Low;rewrite(Frame a High Low).
rewrite Area by(left;lia);apply W;lia.
Qed.
End Qz10b1.

Module Qz10b2.
Import Qz10ac.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.

Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Import Qz107f Qz1080 Qz18.
Import Qz3c Qz1083 Qz1082 Qz5fd Qz6aa.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz1084 Qz465 Qz3e Qz8c Qz49 Qz7f.
Import ast.
Import Qz162 Qz1085 Qz7ce Qzb24 Qz4b Qz7cc Qz6a2 Qz3fc Qz400 Qz39b Qz7 Qz51 Qz885.
Import Qz1086 Qz50e Qz2f5 Qz435.
Import Qz1087 Qz4d4.
Import Qz1088 Qz10af.
Import Qz10b0 Qz1083 Qz10ae.
Import Qz10b1 Qz464 Qz3a3.
Definition receipt_alloc_size:=Op asm.Add[loc "bound";Const(n2w 400)].
Definition nonzero_receipt k:=Cmp asm.NotEqual(loc k)(Const(n2w 0)).
Definition typed_receipt_pair:=panLang.RStruct[tag_byte_addr;Op asm.Add[loc "w";Const(n2w 1)]].
Definition plain_receipt_pair:=panLang.RStruct[loc "start";loc "w"].
Theorem encoded_receipt_result {F}(s t:state 64 F) hp st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result hp typed_receipt_pair plain_receipt_pair ret /\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M H Fit S Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & _ & Look & Bound & Alloc & ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
assert(Size:exists w,eval b receipt_alloc_size=Some(ValWord w)).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc)as(vs' & pc' & ls' & sh' & val' & mid' & last' & A & _).
change(OPT_MMAP(eval b)[receipt_alloc_size]=Some vs')in A;cbn [OPT_MMAP]in A;destruct(eval b receipt_alloc_size)as[x|]eqn:E;[|discriminate A].
destruct(single_word_value b receipt_alloc_size x eq_refl E)as(w & ->);exists w;reflexivity. }
destruct Size as(size & Sz).
destruct(exact_allocate_binding b last (strlit "buf")receipt_alloc_size _ (w2n size) hp ret Mb Hb Fit (w2n_lt size) ltac:(rewrite n2w_w2n;exact Sz) Alloc)as(c & fin & Mc & Lc & Mcb & Hc & Room & Top & Body & Last & _ & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start & z & Read & Run1 & ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Read & Run2 & ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w & z2 & _ & Fields & ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair,head)=(Some(panSem.Return ret),z2))in Fields.
destruct(receipt_fields_result head z2 hp _ st pad front _ _ _ _ ret Mc Hc ltac:(lia) Layout A P Fields)as[Result Frame].
split;[exact Result|].
intros addr High Low;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr High Low).
change(memory c addr=memory s addr);rewrite Mcb;exact(f_equal(fun m=>m addr)Mem).
Qed.
Theorem encoded_receipt_frame {F}(s t:state 64 F) hp st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M H Fit S Run;exact(proj2(encoded_receipt_result s t hp st pad front ret M H Fit S Run)).
Qed.
End Qz10b2.

Module Qz10b3.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz17e Qza4 Qz19d.
Import Qz2f4 Qz634 Qz5da Qz31b Qz31a Qz5d6 Qz319 Qz316 Qz5f9 Qz5db ProtectedGlobal Qz31c Qz5d9 Qz5dc Qz5dd Qzfe5.
Import Qz10a2 Qz10b2 Qz109e Qz435 Qz2f5 Qz400 Qz436 Qz1098 Qz109f Qz39b.
Definition receipt_encoder_entry(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "logs_encoded_bound")|_=>false end.
Example receipt_encoder_observed:forallb(excluded_entry receipt_encoder_entry Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
End Qz10b3.

Module Qz10b4.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import Qz1a3 Qz320 Qz109f Qzfe3 Qz39b Qz2f4.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Definition optional_query_entry(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g [panLang.Load One(Op asm.Add[Var Global k;Const n]);_] _) =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(k=strlit "ts") &&bool_decide(n=n2w 16)
|_=>false end.
Definition optional_query_name f:=bool_decide(f=strlit "get_account_optional").
Example optional_query_origin:
forallb(declaration_origin optional_query_entry optional_query_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent optional_query_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
optional_query_entry query=true /\excludes_site(disallowed_parent optional_query_entry(fun _=>false))(fun _=>true)receipt_prefix=true /\
optional_query_entry receipt_prefix=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem receipt_lookup_source {F}(start caller en:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start message_continuation caller ->
reached receipt_prefix caller query en ->reached Qz1d.entry_call start query en.
Proof.
intros C Root At;destruct optional_query_origin as(Decl & Parents & Mark & Good & Off).
pose proof(path_code _ _ C _ _ Root)as Cc.
destruct(reached_incoming optional_query_entry (fun _=>false)optional_query_name Decl Parents receipt_prefix caller en query Cc Good Off At Mark)
as(p & u & Visit & _ & [Bad|(f & args & ls & rt & _ & Here & Enter & ->)]);[discriminate Bad|].
exact(reached_trans _ _ _ _ _ _ Root (before_mark_call_origins tx_merge_marker message_continuation caller p u f args query ls rt Visit Here Enter)).
Qed.
End Qz10b4.

Module Qz10b5.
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
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz4b Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz97e Qz63b Qz6c5.
Import Qzfd8 Qz10b4 Qz10a4 Qz10a1 Qzfe3 Qz2c8 Qz19b Qz5f Qzfe2 Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5d9 Qz5db Qz5f9 Qzfe5 Qz634.
Lemma receipt_decoder_output_args {F}(s:state 64 F) args b ls rt dst:
code s=guest_table ->has_word s(strlit "a")dst ->calls_here decode_call(strlit "decode_account_from_leaf")args ->
Qz7e.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "acct_out")dst.
Proof.
intros C A Here Enter.
cbn[calls_here]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a"))) with (FLOOKUP(locals s)(strlit "a")) in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal (fun opt=>match opt with Some (_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end)) in Lookup.
symmetry;exact Lookup.
Qed.
End Qz10b5.

Module Qz10b6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz19d Qz3e Qz2f4 Qz431 Qz4bf.
Import Qz461 Qz466 Qz51 Qz31f.
Section LeafPrefix.
Variables (leaf_mark:prog 64->bool)(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint leaf_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else if mark p &&leaf_mark p then true else match p with
|Dec _ _ _ b=>leaf_prefix_check b
|Seq a b=>leaf_prefix_check a &&leaf_prefix_check b &&(excludes_site mark allow b ||invariant_check leaf callee a)
|If _ a b=>leaf_prefix_check a &&leaf_prefix_check b
|DecCall _ _ f _ b=>allow f &&callee f &&leaf_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Hypothesis childless:forall p,leaf_mark p=true ->forall (s u:state 64 F) q,~child_run p s q u.
Theorem leaf_prefix_sound p:leaf_prefix_check p=true ->forall s q t,code s=guest_table ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[leaf_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ C Safe At);congruence];
try(match type of Check with context[if ?test then _ else _]=>destruct test eqn:Marked end;
[apply andb_true_iff in Marked as(_ & Childless);destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & _)];[exact Init|exfalso;exact(childless _ Childless _ _ _ Edge)]|]);
try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(child_code _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st (set_var m val st) eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(excluded_reach mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(invariant_check_sound root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Paid) & Rest);inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End LeafPrefix.
End Qz10b6.

Module Qz10b7.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz51 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz17e Qza4 Qz19d.
Import Qz2f4 Qz634 Qz5da Qz31b Qz31a Qz5d6 Qz319 Qz316 Qz5f9 Qz5db ProtectedGlobal Qz31c Qz5d9 Qz5dc Qz5dd Qzfe5.
Import Qz10a2 Qz10b2 Qz109e Qz435 Qz2f5 Qz400 Qz436 Qz1098 Qz109f Qz39b.
Import Qz1093 Qz10b3 Qz194 Qz464 Qzfe4 Qz1097 Qz10b6 Qz461 Qz466 Qz4b2 Qz4c Qz7f Qza5 Qz1094.
(* The receipt array word bo+32 from the message return to either receipt field store. *)
Definition field_store_mark (p:prog 64):=match p with panLang.Store _ (RField i (Var Local k))=>bool_decide(k=strlit "rc") &&(N.eqb i 0 ||N.eqb i 1)|_=>false end.
Definition outside_receipt f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_transaction"]).
Definition counter_store(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Global k;panLang.Const c])(Op _ _)=>bool_decide(k=strlit "bo") &&existsb(fun n=>bool_decide(c=n2w n))[0;8;16;48]
|_=>false end.
Definition pre_leaf p:=counter_store p ||field_store_mark p ||arithmetic_read_only receipt_reader p.
Definition pre_callee f:=receipt_reader f ||receipt_division f ||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"].
Example field_prefix_checked:
forallb(excluded_entry field_store_mark outside_receipt)(functions guestAst)=true /\
leaf_prefix_check field_store_mark field_store_mark outside_receipt pre_leaf pre_callee receipt_prefix=true /\
field_store_mark(panLang.Store(receipt_field_address false)(receipt_field_source false))=true /\
field_store_mark(panLang.Store(receipt_field_address true)(receipt_field_source true))=true /\
keeps_key(strlit "bo")outside_block_callers receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma counter_shape p:counter_store p=true ->exists n o args,
p=panLang.Store(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w n)])(Op o args) /\List.In n [0;8;16;48].
Proof.
unfold counter_store;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
intro K;apply andb_true_iff in K as[Kb Kc];apply bool_decide_spec in Kb;subst.
apply existsb_exists in Kc as(n & In & Kc);apply bool_decide_spec in Kc;subst.
eexists _,_,_;split;[reflexivity|exact In].
Qed.
Example encoder_entry_marked:receipt_encoder_entry(function_body guestFn_encode_receipt)=true.
Proof. vm_compute;reflexivity. Qed.
Example list_entry_marked:incorporation_factory(function_body guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma encoder_no_error {G}(u:state 64 G) args ls rt err v:code u=guest_table ->
Qz7e.entry_call u (strlit "encode_receipt") args (function_body guestFn_encode_receipt) ls rt ->
evaluate(function_body guestFn_encode_receipt,set_locals ls(dec_clock u))<>(Some(Exception(strlit "EvmErr")err),v).
Proof.
intros Cu Enter E.
destruct checked_receipt_family as(Closed & Roots).
assert(Member:receipt_family_member(strlit "encode_receipt")=true)by(vm_compute;reflexivity).
pose proof(excluded_body _ _ Closed u _ args _ ls rt Cu Enter Member)as Good.
exact(closed_exception_free _ _ Closed (function_body guestFn_encode_receipt,set_locals ls(dec_clock u)) Cu Good err v E).
Qed.
Lemma field_store_typed {G}(s u:state 64 G) a e v:code s=guest_table ->reached receipt_prefix s (panLang.Store a e) u ->
field_store_mark(panLang.Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct e;try discriminate Mark;destruct e;try discriminate Mark;destruct v0;try discriminate Mark.
cbn [field_store_mark]in Mark;apply andb_true_iff in Mark as[K I];apply bool_decide_spec in K;subst.
apply orb_true_iff in I as[I|I];apply N.eqb_eq in I;subst.
- exact(typed_receipt_store s u receipt_first _ _ v C At eq_refl V).
- exact(typed_receipt_store s u receipt_second _ _ v C At eq_refl V).
Qed.
Section Field.
Context {F:Type}(s:state 64 F)(bo arr out:word 64).
Definition field_word(st:state 64 F):=memory st(bo+n2w 32)%w=panSem.Word arr.
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Old:w2n bo+88<=w2n out.
Hypothesis Fit:w2n out+96<=dimword 64.
Hypothesis Floor:pointer_property(above_floor(w2n out+96))s.
Hypothesis Sponge:receipt_sponge s out.
Hypothesis Front:w2n sponge_frontier<=w2n bo.
Lemma field_counter_leaf p:counter_store p=true ->preserves_phrase receipt_prefix s field_word p.
Proof.
intros K u r v At Live W _.
destruct(counter_shape p K)as(n & o0 & l0 & -> & In).
assert(Small:n<=48)by(cbn [List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Diff:n<>32)by(cbn [List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate).
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked)))) At))as Name.
rewrite Bo in Name.
unfold field_word in *;rewrite <-Live.
pose proof(gas_address_eval u (strlit "bo") bo n Name) as A;unfold gas_addr in A.
set(e:=Op o0 l0:exp 64)in *.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word u _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
Qed.

Lemma field_word_same(x y:state 64 F):memory_globals y=memory_globals x ->field_word x ->field_word y.
Proof. intros Eq;unfold field_word;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma word_below_out a:a=(bo+n2w 32)%w ->w2n a+8<=w2n out /\w2n sponge_frontier<=w2n a.
Proof. intros ->;rewrite frame_slot_offset by lia;lia. Qed.
Lemma field_list_invocation p args:calls_here p (strlit "lst_new") args ->preserves_invocation receipt_prefix s field_word p (strlit "lst_new") args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix s (function_body guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Re list_entry_marked)as(hp & Heap & Low & Limit).
unfold field_word in *;rewrite(fresh_list_keeps_cell en v hp r (bo+n2w 32)%w (path_mapped _ _ _ _ M Re) Heap Limit ltac:(pose proof(word_below_out _ eq_refl);lia) E).
exact Live.
Qed.
Lemma encoder_entry_keys en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
FLOOKUP(globals en)(strlit "keccak_st")=FLOOKUP(globals s)(strlit "keccak_st") /\FLOOKUP(globals en)(strlit "keccak_pad")=FLOOKUP(globals s)(strlit "keccak_pad").
Proof.
intros Re;split;[destruct(fixed_receipt_sponge (strlit "keccak_st") ltac:(cbn;auto))as(_ & Q & T)|destruct(fixed_receipt_sponge (strlit "keccak_pad") ltac:(cbn;auto))as(_ & Q & T)];exact(proj2(reached_keeps_key _ _ T _ s _ en (proj1 M) Q Re)).
Qed.
Lemma encoder_entry_layout en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros Re (S & P & Rest);destruct(encoder_entry_keys en Re)as(K1 & K2).
split;[rewrite K1;exact S|split;[rewrite K2;exact P|exact Rest]].
Qed.
Lemma encoder_entry_heap en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
exists hp,heap_ptr_at en hp /\w2n out+96<=w2n hp /\w2n hp<=w2n heap_limit.
Proof.
intros Re;destruct(observed_output_floor receipt_encoder_entry receipt_prefix s en (function_body guestFn_encode_receipt) _ receipt_encoder_observed (proj1 M) receipt_heap_track Floor Re encoder_entry_marked)as(hp & H & Low & Hi).
exists hp;auto.
Qed.
Lemma encoder_return_keeps en v rv:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),v) ->field_word en ->field_word v.
Proof.
intros Re E Live.
destruct(encoder_entry_heap en Re)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout en Re (proj2 Sponge))as Actual.
destruct(word_below_out _ eq_refl)as(Top & Bottom).
assert(Room:w2n(bo+n2w 32)%w+8<=w2n hp)by lia.
pose proof(encoded_receipt_frame en v hp _ _ _ rv (path_mapped _ _ _ _ M Re) H Hi Actual E (bo+n2w 32)%w Bottom Room)as Same.
unfold field_word in *;rewrite Same;exact Live.
Qed.
Lemma field_encoder_invocation p args:calls_here p (strlit "encode_receipt") args ->preserves_invocation receipt_prefix s field_word p (strlit "encode_receipt") args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached receipt_prefix s (function_body guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- exact(encoder_return_keeps _ v rv Re E Live).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(encoder_no_error u args ls rt err v Cu Enter E).
Qed.
Lemma field_division_invocation p f args:receipt_division f=true ->preserves_invocation receipt_prefix s field_word p f args.
Proof.
intros Div;unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *.
unfold field_word in *;rewrite <-Live.
refine(run_memory_cell b entry _ Cu _ (b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter) r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(excluded_reach _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem field_word_at_store:
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s field_word p (strlit "create_ether") args) ->
(forall p,field_store_mark p=true ->preserves_phrase receipt_prefix s field_word p) ->
forall high u,reached receipt_prefix s (panLang.Store(receipt_field_address high)(receipt_field_source high))u ->field_word s ->field_word u.
Proof.
intros Create Fields high u At Init.
destruct field_prefix_checked as(Closed & Check & Low & High & _).
refine(leaf_prefix_sound field_store_mark field_store_mark outside_receipt pre_leaf pre_callee receipt_prefix s field_word field_word_same _ _ Closed _ receipt_prefix Check s _ u (proj1 M) (reached_root _ _) Init At _).
- intros p Leaf;unfold pre_leaf in Leaf;destruct(counter_store p)eqn:K;[exact(field_counter_leaf p K)|].
destruct(field_store_mark p)eqn:Fm;[exact(Fields p Fm)|];change(false||false||arithmetic_read_only receipt_reader p=true)in Leaf;cbn [orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(arithmetic_read_only_sound _ receipt_read_env p Leaf w v r (path_code _ _ (proj1 M) _ _ Aw) Ev)as Data.
exact(field_word_same w v Data Live).
- intros p f args Allow Here;unfold pre_callee in Allow.
destruct(receipt_reader f)eqn:R.
{ intros w b ls rt r v Aw Live (vs & A & L & Tick) Ev Good.
pose proof(path_code _ _ (proj1 M) _ _ Aw)as Cw;rewrite Cw in L.
pose proof(receipt_read_env f R vs b ls rt L (set_locals ls(dec_clock w)) v r Cw Ev)as Data.
exact(field_word_same _ v Data Live). }
destruct(receipt_division f)eqn:Dv;[exact(field_division_invocation p f args Dv)|].
change(false||(false||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"])=true)in Allow;cbn [orb]in Allow;apply existsb_exists in Allow as(k & In & Ek);apply bool_decide_spec in Ek;subst f.
cbn [List.In]in In;destruct In as[<-|[<-|[<-|[]]]].
+ exact(Create p args Here).
+ exact(field_list_invocation p args Here).
+ exact(field_encoder_invocation p args Here).
- intros p Mark0 st w q Edge.
destruct p;try discriminate Mark0;inversion Edge.
- destruct high;assumption.
Qed.

Definition field_destinations:=forall a e w dst,reached receipt_prefix s (panLang.Store a e) w ->field_store_mark(panLang.Store a e)=true ->
field_word w ->eval w a=Some(ValWord dst) ->dst<>(bo+n2w 32)%w.
Lemma field_store_leaf:field_destinations ->forall p,field_store_mark p=true ->preserves_phrase receipt_prefix s field_word p.
Proof.
intros Dest p Mark w r v At Live E _.
destruct p;try discriminate Mark.
unfold field_word in *;rewrite <-Live.
destruct(eval w e)as[[[dst]| | ]|]eqn:A;try solve[rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A in E;injection E as _ <-;reflexivity].
destruct(eval w e0)as[val|]eqn:V;[|rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity].
destruct(field_store_typed s w e e0 val (proj1 M) At Mark V)as[x ->].
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A,V in E;cbn [ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V E)as(_ & _ & Keep);apply Keep.
intro Eq;apply(Dest e e0 w dst At Mark Live A);symmetry;exact Eq.
Qed.
Theorem field_word_to_store:
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s field_word p (strlit "create_ether") args) ->
field_destinations ->
forall high u,reached receipt_prefix s (panLang.Store(receipt_field_address high)(receipt_field_source high))u ->field_word s ->field_word u.
Proof. intros Create Dest;exact(field_word_at_store Create (field_store_leaf Dest)). Qed.
End Field.
End Qz10b7.

Module Qz10b8.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* The create_ether frame lemmas of ReceiptAccountLeaves, generalised from saved_arena_packet to
   any frame whose cells lie in a window [lo, base+96): the nibble buffer and the storage key end
   at or below lo, the permanent sponge ends at or below lo, and the decoder/hash outputs and every
   fresh heap allocation start at or above base+96. *)
Definition frame_window (frame:heap_assertion)(lo hi:N):=forall a,cells frame a ->lo<=w2n a /\w2n a+8<=hi.










(* create_ether preserves any window frame, given the table writers (htab_set/jset/jdel) as the
   exposed receipt_account_leaves premise; the EvmErr exit is excluded by checked_receipt_family. *)


(* The receipt array word bo+32: the create_ether premise of ReceiptPrefixField.field_word_to_store. *)
End Qz10b8.

Module Qz10b9.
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
(* The nibble buffer and the attempt storage key are both allocated before the block output
   record: at the block record allocation the heap pointer is above buf+64 and key+64, and both
   globals stay fixed for the rest of the block. *)
Theorem observed_block_allocation {F} mark site (start en:state 64 F) lower :
(forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qz5da.writer_family)(functions guestAst)=true /\
excludes_site mark Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start site en -> lower<=clock en ->
exists bo initial,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
reached Qz1d.entry_call start output_init initial /\heap_ptr_at initial bo /\reached output_init initial site en.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark) M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(q & s & K & At & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
exists bo,s;split;[|exact(conj At(conj (proj1 Ps) Path))].
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq allocate_output(Seq clear_output output_tail))s site en)in Path.
change(mark(Seq allocate_output(Seq clear_output output_tail))=false)in NoInit.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Writers _ _ _ _ (proj1 Ms) Xa R)as X;congruence. }
destruct(reach_first _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(excluded_reach _ _ T _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Ex Tail)as X;congruence. }
match goal with Run:evaluate(allocate_output,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space) end.
match goal with Run:evaluate(clear_output,_)=(None,_) |- _ =>
pose proof(clearing_block_globals _ _ bo (child_code _ _ _ _ (proj1 Ms) Edge) B
(proj1(proj2(proj2(proj2(proj2(proj2 Os)))))) ltac:(pose proof(w2n_lt(heap_next bo (n2w 88)));lia) Run)as G end.
pose proof(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Edge2)as Ct.
rewrite(proj2(reached_keeps_key _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qz10b9.

Module Qz10ba.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import Qz10aa Qz5d9 Qz5db Qzd57 Qzd59.
Definition receipt_journal {F}(s:state 64 F)(out:word 64):=exists log,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\w2n log+journal_bytes<=w2n out.
End Qz10ba.

Module Qz10bb.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz29d Qz630 Qzfea Qz1a3 Qz2f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qz10b9 Qzd59 Qz10ba.
Import SourceSemantics.
Import Qz9ed Qzc97 Qzd56 Qz99a Qz99b.
Theorem initialized_state_record_before_output input ctxt s0 k s bo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start output_init s ->heap_ptr_at s bo ->
exists bs,w2n bs+80<=w2n bo /\forall p u,reached output_init s p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hp & Heap & Hi & bs & tab & Bs & Slot & Low & Gap & End & Rep).
assert(Floor:pointer_property(above_floor(w2n bs+80))st)by(exists hp;split;[exact Heap|lia]).
destruct(observed_output_floor alloc_output_mark initialized_attempt_tail st s output_init (w2n bs+80)
output_init_observer C (proj1(proj2 initialized_tail_checked)) Floor Sub eq_refl)as(old & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists bs;split;[exact Bound|intros p u Path].
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 Qzc97.block_pointer_after_init) _ _ _ _ C
(proj2 Qzc97.block_pointer_after_init) (reached_trans _ _ _ _ _ _ Sub Path))) Bs).
Qed.
End Qz10bb.

Module Qz10bc.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz29d Qz630 Qzfea Qz1a3 Qz2f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qz10b9 Qzd59 Qz10ba.
Import SourceSemantics.
Import Qz9ed Qzc97 Qzd56 Qz99a Qz99b.
Import Qz10bb Qza21 Qz103d.
Theorem initialized_output_key_floor input ctxt s0 k s bo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start output_init s ->heap_ptr_at s bo ->start_key_before start bo.
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st output_init s D Reach Sub)as(key & bs & Key & B & Low).
destruct(initialized_state_record_before_output input ctxt s0 k s bo D M At H)as(bs' & Fit & Glob).
rewrite(Glob _ _ (reached_root _ _))in B;injection B as <-.
intros other G;fold start in Key;rewrite Key in G;injection G as <-;lia.
Qed.
End Qz10bc.

Module Qz10bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Example receipt_tail_slots:
forallb(fun k=>keeps_local k receipt_tail &&nobind k receipt_tail)
[strlit "txs";strlit "rcs";strlit "ntx"]=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz107c.
Theorem reached_execution_builder_arrays input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall u w,reached Qz1d.entry_call start receipt_alloc u ->has_word u(strlit "ntx")w ->exists n,n<=2^32 /\n2w n=w) ->
reached Qz1d.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached Qz1d.entry_call start receipt_alloc source /\reached Qz1d.entry_call start receipt_tail rows /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites Counts En Path Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(prefix_before_calls_sound _ _ _ _ en caller _ _ receipt_binding_before_builders Path Here)as(u & At & To).
pose proof(reached_trans _ _ _ _ _ _ En At)as Pub.
destruct(reached_array_publication_locals start u M B Sites Pub)
as(bo & tx & w & rc & (init & Begin & BoHeap) & Tx & N & Bo & Dom & Slot & Gap & Fit & Hp & Cap).
pose proof(initialized_output_key_floor input ctxt s0 k init bo D M Begin BoHeap)as Scratch.
destruct(Counts u w Pub N)as(n & Bound & <-).
destruct(lreach_deccall _ _ _ _ _ _ _ _ To)as[(-> & _)|(body & ls & rt & val & z & Enter & Run & Sh & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
pose proof Enter as(vs & Args & Look & Tick).
assert(Ret:rt=One)by exact(proj2(proj2(mapped_call_signature u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Pub) alloc_lookup_fields Look))).
assert(Edge:reached Qz1d.entry_call start receipt_tail(set_var(strlit "rcs")val(set_locals(locals u)z)))by(eapply reached_child;[exact Pub|eapply continuation_run;[exact Enter|exact Run|exact Sh|rewrite Ret;exact Sh]]).
destruct(count_bytes_read u vs Args)as(arg & A & ->).
unfold has_word in A;rewrite N in A;injection A as <-.
destruct(entry_locals u _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Pub)
alloc_lookup_fields Enter Args)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (array_bytes(n2w n)) val
(path_code _ _ (proj1 M) _ _ Pub) eq_refl Run)as(ptr & P0 & Space & Limit & -> & Mem & G)end.
change(heap_ptr_at u ptr)in P0;unfold heap_ptr_at in Hp,P0;rewrite Hp in P0;injection P0 as <-.
specialize(Space Cap).
assert(Bytes:w2n(array_bytes(n2w n))=16*n+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;
change(n<=4294967296)in Bound;rewrite !N.mod_small by lia;lia. }
lazymatch type of Rest with lreach _ ?st _ _=>set(rows:=st)in * end.
assert(Local:forall key,In key[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)key=FLOOKUP(locals rows)key).
{ intros key In;apply(lreach_lkeep key receipt_tail rows site caller);[|exact Rest].
exact(proj1(forallb_forall _ _)receipt_tail_slots key In). }
exists u,rows,tx,rc,n,(heap_next rc(array_bytes(n2w n)));split;[exact Pub|split;[exact Edge|split;[exact Rest|]]].
unfold has_word;rewrite !Local by(cbv;tauto);unfold rows;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Tx|split;[reflexivity|split;[exact N|]]];rewrite Bytes in Fit,Space.
split;[intros key K;specialize(Scratch key K);lia|split;[intros key K;specialize(Scratch key K);lia|]].
split;[exact Bound|split;[lia|split;[lia|split;[exact Limit|]]]].
unfold heap_ptr_at;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz10bd.

Module Qz10be.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1090 Qz10bd Qz103d Qzc7e Qz31f Qz7e Qz19d Qz100d Qz1d Qz22 Qz17 Qz869 Qz865 Qz60f Qz1 Qz437 Qz7f Qz162 Qz3 Qz5 Qz8c Qzdb Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem initialized_execution_array_rows input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached Qz1d.entry_call start receipt_alloc source /\reached Qz1d.entry_call start receipt_tail rows /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\
w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites En Path Here.
refine(reached_execution_builder_arrays input ctxt s0 k en site caller args D Sites _ En Path Here).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
intros u w Pub N;destruct(timed_validation_count start u w M Pub N)as(s & si & AtS & Late & Si & Transfer).
destruct(initialized_timed_payload_count input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)
as(hp & fp & sp & pl & P & O & SiFit & Obj & PlFit & n & Bound & Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold gas_cell in Stored;rewrite Word in Stored;injection Stored as <-.
exists n;auto.
Qed.
Theorem initialized_execution_arrays input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached Qz1d.entry_call start receipt_alloc source /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\
w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites En Path Here.
destruct(initialized_execution_array_rows input ctxt s0 k en site caller args D Sites En Path Here)
as(u & rows & tx & rc & n & top & Pub & _ & Rest & All).
exists u,rows,tx,rc,n,top;exact(conj Pub(conj Rest All)).
Qed.
End Qz10be.

Module Qz10bf.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Definition block_list_key (receipt:bool):=if receipt then strlit "rls" else strlit "logs".
Definition block_list_args:list(exp 64):=[Const(n2w 8);Const(n2w 16)].
Definition block_list_mark receipt (p:prog 64):=match p with
|DecCall k One f [Const w;Const n] _=>bool_decide(k=block_list_key receipt) &&
bool_decide(f=strlit "lst_new") && bool_decide(w=n2w 8) &&bool_decide(n=n2w 16)
|_=>false end.
Definition list_tail_check(p:prog 64):=match p with DecCall _ _ _ _ q=>output_tail_floor_check q|_=>false end.
Definition heap_list_family:=fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"alloc";"trap_with"]).
Example block_list_cuts:forall receipt,
forallb(cut_entry(block_list_mark receipt)message_alloc_head before_block_output)(functions guestAst)=true /\
before_cut(block_list_mark receipt)message_alloc_head before_block_output Qz1d.entry_call=true /\
before_cut(block_list_mark receipt)message_alloc_head before_block_output message_wrapper=false /\
forallb list_tail_check(guest_sites(block_list_mark receipt)Qz1d.entry_call)=true /\
forallb(excluded_entry message_alloc_head heap_list_family)(functions guestAst)=true /\
forallb(excluded_entry(block_list_mark receipt)arena_family)(functions guestAst)=true /\
forallb(excluded_entry(block_list_mark receipt)init_only)(functions guestAst)=true.
Proof. destruct receipt;vm_compute;repeat split;reflexivity. Qed.
Lemma block_list_syntax receipt p:block_list_mark receipt p=true ->exists tail,
p=DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail.
Proof. destruct p;try discriminate;unfold block_list_mark;repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as(((K & N) & W) & Cap).
apply bool_decide_spec in K,N,W,Cap;subst;eauto.
Qed.
Definition initial_vector_entry {F}(s:state 64 F):=set_locals
((FEMPTY |+ (strlit "esz",ValWord(n2w 8))) |+ (strlit "cap",ValWord(n2w 16)))(dec_clock s).
Lemma block_list_entry {F}(s:state 64 F)b ls rt:
code s=guest_table ->Qz7e.entry_call s(strlit "lst_new")block_list_args b ls rt ->
b=function_body guestFn_lst_new /\set_locals ls(dec_clock s)=initial_vector_entry s.
Proof.
intros C(vs & A & L & _);injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;split;reflexivity|discriminate L].
Qed.

Local Opaque guestAst guest_table guest_sites message_wrapper.
Theorem initial_block_list_before_message {F} receipt (start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start message_wrapper en ->lower<=clock en ->
exists tail s ret l data hp,
reached Qz1d.entry_call start (DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail)s /\
evaluate(function_body guestFn_lst_new,initial_vector_entry s)=(Some(panSem.Return(ValWord l)),ret) /\
heap_ptr_at s l /\
reached Qz1d.entry_call start tail(set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret)) /\
vector_words ret l data 0 16 /\ w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp /\
reached tail(set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret))message_wrapper en.
Proof.
intros M Base Prior Saved Visit Time.
destruct(block_list_cuts receipt)as(Closed & Root & Bad & Tails & Ex & NoArena & NoInit).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(cmd & s & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as Member.
apply forallb_forall with(x:=cmd)in Tails;[|exact Member].
destruct(block_list_syntax _ _ Mark)as(tail & ->).
pose proof(path_code _ _ (proj1 M) _ _ Seen)as C.
assert(A:guest_arenas s).
{ eapply(paired_source_arena (block_list_mark receipt) start s _ lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|destruct receipt;vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(l & fp & sp & Ptr & Ord).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & caller & Edge & Rest)];[discriminate E|];inversion Edge;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
pose proof(excluded_body _ _ Ex _ _ _ _ _ _ C H (eq_refl:heap_list_family(strlit "lst_new")=true))as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ C Edge) No Rest)as X;
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Yes);congruence.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
destruct(block_list_entry _ _ _ _ C H)as(Body & State);subst;rewrite State in * end.
match goal with Run:evaluate(function_body guestFn_lst_new,initial_vector_entry s)=(Some(panSem.Return ?rv),?ret) |- _ =>
destruct(heap_list_vector_storage (initial_vector_entry s) ret l rv C (proj1 Ptr)(proj1(proj2 Ord)) Run)
as(esz & cap & Esz & Cap & Next & Room & -> & Header & Words);
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap;
injection Esz as <-;injection Cap as <-;
set(data:=heap_next l(n2w 24))in *;set(next:=heap_next data(n2w 128))in *;
change(heap_ptr_at ret next)in Next;change(w2n data+128<=w2n next<=w2n heap_limit)in Room end.
lazymatch type of Rest with reached ?tail0 ?st _ _=>set(caller:=st)in * end.
assert(Floor:pointer_property(above_floor(w2n data+128))caller)by(exists next;exact(conj Next Room)).
destruct block_output_dominates_messages as(_ & _ & _ & _ & Writers & _ & Yes).
destruct(observed_output_floor _ _ _ _ _ _ Writers (child_code _ _ _ _ C Edge) Tails Floor Rest Yes)as(hp & Heap & Lo).
lazymatch type of Rest with reached ?tail0 _ _ _=>eexists tail0,s,_,l,data,hp end;split;[exact Seen|split;[eassumption|split;[exact(proj1 Ptr)|split;[eapply reached_child;eassumption|split;[exact Words|]]]]].
exact(conj(proj1 Header)(conj Lo(conj Heap Rest))).
Qed.
End Qz10bf.

Module Qz10c0.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10bf Qzc7e Qzc7d Qz194 Qz4c Qzdb Qz7f Qz3e Qz3c Qz2f5 Qz159.
Definition receipt_alloc_mark(p:prog 64):=match p with DecCall k One f _ _=>bool_decide(k=strlit "rcs") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition publish_receipt_array:=Store(gas_addr(strlit "bo")32)(Var Local(strlit "rcs")).
Definition after_receipt_array:=match receipt_tail with Seq _ q=>q|_=>Skip end.
Example receipt_array_cuts:
forallb(cut_entry receipt_alloc_mark message_alloc_head before_block_output)(functions guestAst)=true /\
before_cut receipt_alloc_mark message_alloc_head before_block_output Qz1d.entry_call=true /\
before_cut receipt_alloc_mark message_alloc_head before_block_output message_wrapper=false /\
guest_sites receipt_alloc_mark Qz1d.entry_call=[receipt_alloc] /\
forallb(excluded_entry receipt_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry receipt_alloc_mark init_only)(functions guestAst)=true /\
output_tail_floor_check receipt_tail=true /\
receipt_tail=Seq publish_receipt_array after_receipt_array.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz10c0.

Module Qz10c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz634 Qz5da Qz5db Qz10c0 Qzc7e Qz2f4 Qz1d Qz100d Qz31f Qz7e Qz19b Qz162 Qz4b Qz5.
Open Scope N_scope.
Local Definition builder_site(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(excluded_entry builder_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem execution_descriptor_frontier {F}(rows caller:state 64 F)site args top:
code caller=guest_table ->lreach receipt_tail rows site caller ->calls_here site(strlit "build_mpt_indexed")args ->
heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
exists mark,heap_ptr_at caller mark /\w2n top<=w2n mark<=w2n heap_limit.
Proof.
intros C Path Here Hp Fit.
assert(P:=lreach_reached _ _ _ _ Path).
assert(C0:code rows=guest_table)by(rewrite <-(reached_code _ _ _ _ P);exact C).
assert(On:builder_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
refine(observed_output_floor builder_site receipt_tail rows caller site (w2n top) outside_writers C0
ltac:(pose proof receipt_array_cuts;tauto) _ P On).
exists top;split;[exact Hp|lia].
Qed.
End Qz10c1.

Module Qz10c2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz10be Qz10c1 Qz103d Qz1050 Qzc7e Qz103e Qzb90 Qzb8f Qz162 Qz4b Qz19d Qz31f Qz100d Qz100e Qz1 Qz1d Qz869 Qz7e Qz3 Qz1a2 Qz5 Qz22 Qz29f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma mapped_three_args {A B}(f:A->option B) x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z);[intros _;eexists;reflexivity|discriminate]. Qed.

Definition execution_array_values {F}(start:state 64 F):=forall en site caller key root arr n mark,
reached Qz1d.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->
calls_here site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->
has_word caller key arr ->has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
heap_ptr_at caller mark ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values caller arr mark n.

Definition execution_withdrawal_entry {F}(start:state 64 F):=forall en site caller args ls,
reached Qz1d.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
Some args=List.nth_error execute_builder_args 2 ->execution_index_inputs start(set_locals ls(dec_clock caller)).

Theorem populated_execution_builder_inputs input ctxt s0 k en site caller args ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->
reached Qz1d.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
(Some args=List.nth_error execute_builder_args 0 \/Some args=List.nth_error execute_builder_args 1) ->
execution_index_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values En Path Here Enter Which.
destruct(initialized_execution_arrays input ctxt s0 k en site caller args D Sites En Path Here)
as(source & rows & tx & rc & n & top & _ & Tail & Tx & Rc & N & TxOrder & RcOrder & Bound & TxRoom & RcRoom & Fit & Hp).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code caller=guest_table)by exact(lreach_code _ _ _ _ (path_code _ _ Cs _ _ En) Path).
destruct(execution_descriptor_frontier rows caller site args top C Tail Here Hp Fit)as(mark & Mark & High & Cap).
assert(Build:forall key root arr,((key=strlit "txs" /\root=strlit "txroot" /\arr=tx) \/(key=strlit "rcs" /\root=strlit "rroot" /\arr=rc)) ->
args=[Var Local key;Var Local(strlit "ntx");Var Local root] ->execution_index_inputs start(set_locals ls(dec_clock caller))).
{ intros key root arr Ch ->.
assert(Ar:has_word caller key arr)by(destruct Ch as[(-> & -> & ->)|(-> & -> & ->)];assumption).
assert(Order:start_key_before start arr)by(destruct Ch as[(_ & _ & ->)|(_ & _ & ->)];assumption).
assert(Room:w2n arr+16*n<=w2n mark)by(destruct Ch as[(_ & _ & ->)|(_ & _ & ->)];lia).
assert(V:indexed_descriptor_values caller arr mark n)by(eapply(Values en site caller key root arr n mark En Path);try eassumption;tauto).
pose proof Enter as(vs & Args & Lookup & Tick).
destruct(mapped_three_args (eval caller) (Var Local key) (Var Local(strlit "ntx")) (Var Local root)
_ _ _ Ar N Args)as(out & A).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_ & ->).
exists mark,arr,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold indexed_descriptor_call;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]]. }
destruct Which as[Which|Which];injection Which as ->.
- apply(Build (strlit "txs")(strlit "txroot")tx);[left;auto|reflexivity].
- apply(Build (strlit "rcs")(strlit "rroot")rc);[right;auto|reflexivity].
Qed.
Theorem execution_entries_from_descriptors input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->execution_withdrawal_entry start ->execution_index_entries start.
Proof.
intros D start Sites Values Withdraw en site caller args ls En Path Here Enter Which.
destruct Which as[<-|[<-|[<-|[]]]].
- apply(populated_execution_builder_inputs input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);left;reflexivity.
- apply(populated_execution_builder_inputs input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);right;reflexivity.
- exact(Withdraw en site caller _ ls En Path Here Enter eq_refl).
Qed.
End Qz10c2.

Module Qz10c3.
Import Qz1a3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1073 Qz1075 Qz107d Qz108c Qz10c2 Qz1c7 Qz103e Qz103d Qz39b Qz162 Qz19d Qz5 Qz3 Qz7e Qz100d Qz31f Qz4b Qz1 Qz101c Qz100e Qz1d Qz869 Qz17 Qz437 Qz1a2 Qz22 Qz436.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_final_builder_suffix input ctxt s0 k block s site caller args hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->
reached Qz1d.entry_call start block_body block ->lreach block_body block tx_root_allocation s ->
lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\start_key_before start a /\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites Values At Start Trail Here Which H0 Limit Cells Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(execution_two_roots_before_bloom block s caller site args hp frame C Start Trail Here Which H0 Limit Held)
as(b & top & AtB & R & Hb & Before & Cap & Fb).
{ intros u z key x y dst mark actual Earlier L Out Hp Low Fit Bound F0 Run.
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ L))as Call.
eapply(execution_discard_builder_frame input ctxt s0 k u z x y (strlit key) dst mark frame D Sites Call).
- intros ls En;eapply(populated_execution_builder_inputs input ctxt s0 k block _ u _ ls D Sites Values At L);[split;reflexivity|exact En|exact Earlier].
- exact Out.
- exact Hp.
- pose proof(w2n_lt mark);lia.
- intros a Own;destruct(Cells a Own)as(Front & Key & Old);repeat first[assumption|split|left;lia|lia].
- exact F0.
- exact Run. }
eapply(bloom_allocation_to_withdrawal_builder start b caller site args top frame M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ AtB)) R Here Hb Cap);[|exact Fb].
intros a Own;destruct(Cells a Own)as(Front & _ & Old);split;[exact Front|lia].
Qed.
End Qz10c3.

Module Qz10c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz102a Qz102d Qz320 Qz19d Qz31f Qz1d Qz100d Qz7e Qz2f4 Qz5 Qz3 Qz101c.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=
match p with DecCall _ One f [] (DecCall _ One g _ _)=>
bool_decide(f=strlit "heap_mark") && bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:
forallb(declaration_origin builder_shape builder_named)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent builder_shape(fun _=>false))(fun _=>true)Qz1d.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qz100e Qz1031 Qzb90 Qzb8f Qz162 Qz9ed Qzb52 Qz4b Qz1.
Import Qz103e Qz1073 Qz1c7.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_tx_output_owner {F}(start s caller:state 64 F)site args:
code start=guest_table ->reached Qz1d.entry_call start tx_root_allocation s ->
lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->
exists block,reached Qz1d.entry_call start block_body block /\lreach block_body block tx_root_allocation s.
Proof.
intros C Path Trail Here Which.
destruct(activation_split _ _ _ _ Path)as[Local|(p & initial & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ (lexical_route_append _ _ _ _ _ _ Local Trail) Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz1d.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ (lexical_route_append _ _ _ _ _ _ Local Trail) Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "build_mpt_indexed") args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite (proj1 ProofBatch0059.Qz103e.lists_checked) in M.
destruct ProofBatch0059.Qz103e.declarations as(B & S);destruct ProofBatch0059.Qz103e.lists_checked as(_ & BA & _).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;injection Which as ->;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=block_body)by(unfold block_body;congruence);subst pc;eauto.
Qed.
End Qz10c4.

Module Qz10c5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc6c Qzc6a Qza22 Qzc6d Qz99b Qz99a Qz99c Qz1a3 Qz7e Qz19d Qz31f Qz2f4 Qz46b Qz1d Qz9e4 Qz3e Qz52 Qz51 Qz3 Qz5 Qz1 Qz29f Qz431 Qz30c Qzdb Qz194 Qz9e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz4be Qzd40.
Import SourceSemantics.
Import Qzc69 Qz9e6 Qz9ed Qz436 Qz162 Qz4b Qzb8f Qzb52 Qzb90 Qzc6b Qz22 Qzbd0.
Import Qzd31 Qzd2e Qz46 Qzd33.
Import Qzd2f Qz891.
Import Qz1049 Qz869 Qz100e Qz1c7.
Import Qz1067 Qz1048 Qzd3f Qz9e4 Qz17 Qz437 Qz1a2 Qz8c Qz1 Qz384 Qz106b Qz1070 Qz103d Qz100d.
Import extra.
Lemma payload_count_after_scratch input ctxt s0 k en si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
w2n sponge_frontier<=w2n(pl0+n2w 56)%w /\ start_key_before start(pl0+n2w 56)%w.
Proof.
intros D start At Input Payload.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).

assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_input_before_payload input ctxt s0 k h si pl D To Si Obj)as(Front & Gap & _ & Keys).
assert(Cap64:w2n heap_limit+56<dimword 64)by(vm_compute;reflexivity).
unfold start_key_before;rewrite frame_slot_offset by lia;split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Theorem builder_count_after_scratch input ctxt s0 k block site caller args pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->has_word caller(strlit "pl")pl ->
w2n sponge_frontier<=w2n(pl+n2w 56)%w /\start_key_before start(pl+n2w 56)%w.
Proof.
intros D start Sites At Path Here Pl.
destruct(execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller D Sites At (lreach_reached _ _ _ _ Path))
as(rows & arr & n & hdr & mark & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & en & si & p & Header & Si & Obj & _ & _ & InSi & InObj & _).
pose proof(builder_payload_local block caller site args si p InSi InObj Path Here)as Pc.
unfold has_word in Pc;rewrite Pl in Pc;injection Pc as <-.
exact(payload_count_after_scratch input ctxt s0 k en si pl D Header Si Obj).
Qed.
Import Qz106f Qz39b Qzb8f Qz7fa.
Lemma withdrawal_frame_cells_after_scratch {F}(start:state 64 F) pl arr mark n:
w2n sponge_frontier<=w2n(pl+n2w 56)%w ->start_key_before start(pl+n2w 56)%w ->
w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->
forall a,cells(execution_withdrawal_frame pl arr mark n)a ->
w2n sponge_frontier<=w2n a /\ start_key_before start a /\w2n a+8<=w2n mark.
Proof.
intros Front Keys Gap Room a Cell.
assert(Order:w2n(pl+n2w 56)%w<=w2n a /\ w2n a+8<=w2n mark).
{ destruct Cell as[Eq|(j & J & [->| ->])].
- change(a=(pl+n2w 56)%w)in Eq;subst a;lia.
- rewrite (frame_slot_offset arr (16*j)) by(pose proof(w2n_lt mark);lia);lia.
- unfold tx_length_cell;rewrite (frame_slot_offset arr (16*j+8)) by(pose proof(w2n_lt mark);lia);lia. }
split;[lia|split;[intros key K;specialize(Keys key K);lia|lia]].
Qed.
End Qz10c5.

Module Qz10c6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1073 Qzc7e Qzcdb Qz1072 Qz191 Qz248 Qz2c8 Qz51 Qz100d Qz100e Qz101c Qz31f Qz7e.
Open Scope N_scope.
Fixpoint first_mark_before_call (mark:prog 64->bool) name p:option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q=>first_mark_before_call mark name q
|DecCall _ _ f _ q=>if bool_decide(f=name)then None else first_mark_before_call mark name q
|Seq a b=>match allcalls name a with []=>first_mark_before_call mark name b|_=>None end
|_=>None end.
Lemma first_mark_run {F} mark name p q(s u:state 64 F)target args:
first_mark_before_call mark name p=Some q ->lreach p s target u ->calls_here target name args ->
exists mid,caller_path mark q mid p s /\lreach q mid target u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[first_mark_before_call]in Check;
lazymatch type of Check with context[if mark ?p then _ else _]=>destruct(mark p)eqn:On in Check end;
try solve[injection Check as <-;exists entry;split;[apply at_mark;exact On|exact Path]];try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & t & Edge & Rest)];[contradiction|].
inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(allcalls name p1)eqn:No in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[contradiction| |].
+ pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
+ destruct(IHp2 _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(bool_decide _)eqn:N in Check;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)].
+ destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
+ inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
Lemma caller_path_lexical {F} mark q(t:state 64 F)p s:caller_path mark q t p s ->lreach p s q t.
Proof.
induction 1;[apply lr0| | |];eapply lexical_route_append;[eapply lrs;[apply lr0|eapply l_dec;eassumption]|exact IHcaller_path|
eapply lrs;[apply lr0|apply l_seqr;eassumption]|exact IHcaller_path|
eapply lrs;[apply lr0|eapply l_cont;eassumption]|exact IHcaller_path].
Qed.
End Qz10c6.

Module Qz10c7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1073 Qzc7e Qzcdb Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz7e Qz162 Qz4b Qz5 Qz40a.
Open Scope N_scope.
Local Example txroot_outside_heap_writers:
forallb(excluded_entry(bind_key(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example beacon_tracks_floor:output_tail_floor_check beacon_call_site=true.
Proof. vm_compute;reflexivity. Qed.
Theorem txroot_preserves_beacon_floor {F}(s t:state 64 F)low:
code s=guest_table ->allocated_through low(globals s) ->reached beacon_call_site s tx_root_allocation t ->
exists hp,heap_ptr_at t hp /\low<=w2n hp<=w2n heap_limit.
Proof.
intros C Floor Path;exact(observed_output_floor (bind_key(strlit "txroot")) beacon_call_site s t tx_root_allocation low
txroot_outside_heap_writers C beacon_tracks_floor Floor Path eq_refl).
Qed.
End Qz10c7.

Module Qz10c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz106b Qz106d Qz106e Qzcdb Qz106f Qz39b Qzb52 Qz162 Qz46 Qz7fa Qzb8f Qzcd3 Qz1056 Qzb1c Qz436 Qz891 Qz1a3 Qz7e Qz31f Qz100d Qz1c7 Qz869 Qz17 Qz1d Qz40a Qz22 Qz437 Qz1a2 Qz1 Qz4b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz29e Qz103e Qzb90 Qzb33 Qz19d Qz1a3 Qz100e Qz19b Qz3 Qz437 Qz1a2.
Import Qz1070 Qz1071 Qz103d Qzdb Qz7f Qz29f Qz384 Qz39b.
Local Lemma mapped_second {A B}(f:A->option B) x y z vs:
OPT_MMAP f[x;y;z]=Some vs ->exists value,f y=Some value.
Proof. cbn[OPT_MMAP];destruct(f x), (f y)eqn:Y;try discriminate;eauto. Qed.

Theorem execution_withdrawal_entry_from_counted_frame input ctxt s0 k block site caller args ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
(forall t bo pl arr n mark,reached block_body block beacon_call_site t ->lreach beacon_call_site t site caller ->
has_word caller(strlit "pl")pl ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->allocated_through(w2n bo+88)(globals t) ->
w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(execution_withdrawal_frame pl arr mark n)mark ->
holds(execution_withdrawal_frame pl arr mark n)(memory t) ->holds(execution_withdrawal_frame pl arr mark n)(memory caller)) ->
execution_index_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites At Path Here Which Enter Preserve.
destruct(counted_withdrawals_at_beacon input ctxt s0 k block site caller args D Sites At Path Here)
as(t & bo & pl & arr & n & mark & Reach & Tail & Pl & Ptr & Bound & Fits & Room & Gap & Order & Bo & Floor & Below & Held).
destruct(Preserve t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held)as(_ & CountWord & Values).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ct:code t=guest_table)by exact(path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ At Reach)).
pose proof(lreach_reached _ _ _ _ Tail)as Rest.
assert(On:ProofBatch0059.Qz1071.at_index_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct ProofBatch0059.Qz1071.frontier_checks as[Outside Flow].
destruct(observed_output_floor _ beacon_call_site t caller site (w2n bo+88) Outside Ct Flow Floor Rest On)as(top & Hp & High).
change(Some args=Some[Var Global published_withdrawals_key;header_load(strlit "pl")56;Var Local(strlit "wroot")])in Which;injection Which as ->.
pose proof Enter as(vs & A & Look & Tick).
destruct(mapped_second _ _ _ _ _ A)as(value & Read).
destruct(scalar_load_word _ _ _ Read)as(w & ->).
destruct(local_field_pointer _ _ _ _ Read)as(x & X & W).
unfold has_word in X;rewrite Pl in X;injection X as <-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold gas_cell in W;rewrite CountWord in W;injection W as <-.
destruct(ProofBatch0059.Qz1071.three_builder_arguments (eval caller) (Var Global published_withdrawals_key) (header_load(strlit "pl")56) (Var Local(strlit "wroot")) _ _ _ Ptr Read A)as(out & Args).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ (path_code _ _ Ct _ _ Rest) builder_decl Enter Args)as(_ & ->).
exists top,arr,n;split;[|split;[intros _;exact Order|lia]].
split;[exact Hp|split;[reflexivity|split;[reflexivity|split;[exact Bound|split;[lia|]]]]].
apply(descriptor_values_frame caller caller arr mark mark top n Values Room ltac:(lia));auto.
Qed.
End Qz10c8.

Module Qz10c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc9f Qz65a Qz659 Qz50 Qz39b Qz45 Qz5 Qz7e Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition memory_only_control (p:prog 64):=match p with Assign Global _ _=>true|_=>fee_primitive p end.
Lemma memory_only_control_sound {F} root(start:state 64 F)frame p:
memory_only_control p=true ->normal_frame root start (fun s=>holds frame(memory s))p.
Proof.
destruct p;try solve[apply primitive_frame_control];try discriminate.
destruct v;[discriminate|];intros _ s t r R E Good Held;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]in E;[destruct(is_valid_value _ _ _ _)in E|];injection E as <- <-;exact Held.
Qed.
Fixpoint returning_memory_reader (depth:nat) f:bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with
|O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (p,_))=>checked_frame_control memory_only_control (returning_memory_reader d)p|None=>false end end.
Lemma returning_memory_reader_sound {F} root(start:state 64 F)frame depth:
code start=guest_table ->returning_frame_calls root start (fun s=>holds frame(memory s))(returning_memory_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_memory_reader]in Safe;
destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _ (trap_excludes_return _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP guest_table f)as[[args [b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(checked_normal_frame_control root start _ C memory_only_control (returning_memory_reader d) IH
(memory_only_control_sound root start frame) b Safe s t _ R Run Logic.I).
Qed.
End Qz10c9.

Module Qz10ca.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10c9 Qz65a Qz659 Qz191 Qz7e Qz5 Qz19d Qz50 Qz39b Qz31f Qz10c6 Qzc7e Qzcdb Qz1073.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint prefix_frame_check (mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=
if mark p then true else match p with
|Dec _ _ _ q=>prefix_frame_check mark allow q
|Seq a b=>checked_frame_control memory_only_control allow a &&prefix_frame_check mark allow b
|DecCall _ _ f _ q=>allow f &&prefix_frame_check mark allow q
|_=>false end.


Definition beacon_writing_helpers:=List.map strlit
["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";
"decode_transaction";"process_transaction";"process_withdrawals";"process_general_purpose_requests";
"build_block_access_list_rlp";"compute_state_root"].
Definition beacon_writer f:=existsb(fun k=>bool_decide(f=k))beacon_writing_helpers.
End Qz10ca.

Module Qz10cb.
Import Qz1a3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz10ca Qz10c7 Qzcdb Qz1d Qz5 Qz3 Qz7e Qz19d Qz31f Qz100d Qz2ff Qz17 Qz869 Qz865 Qz60f Qz62f Qz3a8 Qz40a Qz39b Qz162 Qz5da Qz5db Qz5f9 Qz2f4 Qz65a Qz50 Qz436 Qz996 Qz1a2 Qz437 Qz22 Qz5f2 Qz441 Qz43c Qz5f Qz4b Qz634.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition fresh_tx_body_mark(p:prog 64):=match p with
|Seq(panLang.Call(Some(Some(Global,k),None)) f [Const _])_=>bool_decide(k=strlit "ts" /\f=strlit "alloc")
|_=>false end.
Local Example fresh_tx_exclusions:
forallb(excluded_entry fresh_tx_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry fresh_tx_body_mark init_only)(functions guestAst)=true /\
forallb(excluded_entry fresh_tx_body_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem beacon_fresh_transaction_frame input ctxt s0 k b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start beacon_call_site b ->
allocated_through low(globals b) ->reached beacon_call_site b(function_body guestFn_state_fresh_tx)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order _ M Base(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct fresh_tx_exclusions as(A & I & W).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena fresh_tx_body_mark start s (function_body guestFn_state_fresh_tx) 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp & fp & sp & Ptr & O).
destruct(observed_output_floor fresh_tx_body_mark beacon_call_site b s (function_body guestFn_state_fresh_tx) low W C
Qz10c7.beacon_tracks_floor Floor Site eq_refl)as(mark & Hp & Bound).
pose proof(proj1 Ptr)as H;change(heap_ptr_at s hp)in H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
apply(holds_local frame (memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(fresh_transaction_preserves s t ret a (path_mapped _ _ _ _ M R) Run mark fp sp Ptr O ltac:(lia))as(next & _ & _ & _ & Same);exact Same.
Qed.
End Qz10cb.

Module Qz10cc.
Import finite_map.
Import Qz1a3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz10ca Qz10c7 Qzcdb Qz1d Qz5 Qz3 Qz7e Qz19d Qz31f Qz100d Qz2ff Qz17 Qz869 Qz865 Qz60f Qz62f Qz3a8 Qz40a Qz39b Qz162 Qz5da Qz5db Qz5f9 Qz2f4 Qz65a Qz50 Qz436 Qz996 Qz1a2 Qz437 Qz22 Qz5f2 Qz441 Qz43c Qz5f Qz4b Qz634.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10cb Qz191 Qzc7e Qz1073.
Definition other_beacon_writer f:=beacon_writer f && negb(bool_decide(f=strlit "state_fresh_tx")).
End Qz10cc.

Module Qz10cd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10c9 Qz65a Qz659 Qz191 Qz7e Qz5 Qz19d Qz50 Qz39b Qz31f Qz10c6 Qzc7e Qzcdb Qz1073.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint contextual_prefix_check (special mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=
if mark p then true else match p with
|Dec _ _ _ q=>contextual_prefix_check special mark allow q
|Seq a b=>checked_frame_control special allow a &&contextual_prefix_check special mark allow b
|DecCall _ _ f _ q=>allow f &&contextual_prefix_check special mark allow q
|_=>false end.
Theorem contextual_prefix_sound {F} root(start:state 64 F)frame special mark allow q u p s:
code start=guest_table ->(forall p,special p=true ->normal_frame root start (fun st=>holds frame(memory st))p) ->returning_frame_calls root start (fun st=>holds frame(memory st))allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
reached root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply reached_child;[exact At|apply dec_run;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply reached_child;[exact At|apply seq_right_run;assumption]|].
exact(checked_normal_frame_control root start _ C special allow Calls Special
a Head s mid None (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply reached_child;[exact At|eapply continuation_run;eassumption].
+ pose proof H0 as(vs & Args & Look & Tick);rewrite(path_code _ _ C _ _ At)in Look.
assert(Body:reached root start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply bound_run;exact H0]).
exact(Calls f vs pc ls rt Allowed Look _ mid v Body H1 Held).
Qed.
Import Qz10ca Qz10cc Qzd20.
Definition literal_ancestor(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)
|_=>false end.
Lemma literal_ancestor_exact p:literal_ancestor p=true ->p=history_ancestor_call.
Proof.
destruct p;try discriminate;destruct o as[[[x|][y|]]|];try discriminate.
destruct l as[|e[|t l]];try discriminate;destruct e;try discriminate.
cbn[literal_ancestor];intros P;apply bool_decide_spec in P as[-> ->];reflexivity.
Qed.
Definition contextual_memory p:=literal_ancestor p ||memory_only_control p.
Definition seven_beacon_writers f:=other_beacon_writer f && negb(bool_decide(f=strlit "track_ancestor_access")).
Definition contextual_allows f:=seven_beacon_writers f || bool_decide(f=strlit "state_fresh_tx") ||returning_memory_reader 8 f.
Example contextual_prefix_checked:contextual_prefix_check contextual_memory (bind_key(strlit "txroot")) contextual_allows beacon_call_site=true.
Proof. vm_compute;reflexivity. Qed.
End Qz10cd.

Module Qz10ce.
Import Qzb1c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc6c Qzc6a Qza22 Qzc6d Qz99b Qz99a Qz99c Qz1a3 Qz7e Qz19d Qz31f Qz2f4 Qz46b Qz1d Qz9e4 Qz3e Qz52 Qz51 Qz3 Qz5 Qz1 Qz29f Qz431 Qz30c Qzdb Qz194 Qz9e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz4be Qzd40.
Import SourceSemantics.
Import Qzc69 Qz9e6 Qz9ed Qz436 Qz162 Qz4b Qzb8f Qzb52 Qzb90 Qzc6b Qz22 Qzbd0.
Import Qzd31 Qzd2e Qz46 Qzd33.
Import Qzd2f Qz891.
Import Qzc6c Qz2f5 Qzd3f Qz1048 Qz1049 Qz384 Qz8c Qz437 Qz1a2 Qz1067 Qz100e Qz105e Qz2ff Qz17.
Import extra.
Lemma decoded_payload_before_block_record input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs.
Proof.
intros D start Site Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Site)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(_ & Mem & G & _ & _ & Loc).
unfold has_word in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & Bs & Before).
unfold has_word in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
exists bs;split;[rewrite G;exact Bs|lia].
Qed.
Import Qz9ec.
Theorem returned_withdrawals_after_block_key input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->reached payload_header_body en withdrawal_builder_tail rows ->
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0) ->
exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n(pl0+n2w 56)%w+8<=w2n bs /\w2n bs+80<=w2n arr0 /\w2n(block_key_address bs)+64<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).

assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(decoded_payload_before_block_record input ctxt s0 k h si pl D To Si Obj)as(bs & Block & RecordLow).
destruct(late_digest_before_withdrawals true _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst & arr & R & W & Hd & Up & _).
rewrite Array in W;injection W as <-.
destruct Table as(bs1 & tab & B & _ & _ & Gap & Fit & _);rewrite Block in B;injection B as <-.
destruct(reached_header_block_tables input ctxt s0 k h D To)as(bs2 & hp & Name & Heap & KeyEnd & _).
rewrite Block in Name;injection Name as <-.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists bs;split;[|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia].
rewrite(run_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init)(payload_header_body,_) (proj1 Me) eq_refl _ _ Run);exact Block.
Qed.
End Qz10ce.

Module Qz10cf.
Import Qz100d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31f Qz320 Qz2f4 Qz1c7 Qzc7b Qz34f Qz195.
Import Qz2a0 Qzc82 Qz4be Qzc7e.
Import Qzc84 Qz1057 Qz1060 Qz105b Qz1059 Qz1d Qz869 Qzb52 Qzb8f Qz9ed Qz40a Qz436 Qz162 Qz19d Qz9e4 Qza00 Qz1a3 Qz22 Qz437 Qz384 Qzb1c Qz1056 Qz3a6 Qz104a.
Import SourceSemantics.
Import Qz105f Qz1066 Qz1067 Qz1068 Qz1069.
Import Qz106a Qz1070 Qz10ce Qz2f5 Qzc6c Qz191.
Import Qz9ec.
Theorem builder_withdrawal_key_order input ctxt s0 k block site caller args pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
has_word caller(strlit "pl")pl0 ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr0) ->
exists bs,FLOOKUP(globals block)(strlit "bs")=Some(ValWord bs) /\ w2n(pl0+n2w 56)%w+8<=w2n bs /\ w2n bs+80<=w2n arr0 /\w2n(block_key_address bs)+64<=w2n arr0.
Proof.
intros D start Sites At Path Here Local Published;pose proof(lreach_reached _ _ _ _ Path)as Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_execute_edge start block M At)as(before & A & Edge).
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ To Edge) Inside)as Rest.
destruct(returned_header_count_and_descriptors input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & Num & Bound & Front & Room & Cap & Order & Table & Bs & Heap & Values & Payload).
assert(Ptr:FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key)
by(exact(execution_uses_published_pointer en rows caller h fin ret site (path_code _ _ (proj1 M) _ _ En) Hit Whole Rest)).
destruct Payload as(si & pl & initial & Si & Obj & Count & FrontCell & Fits & Digit & InitialFloor & FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before initial (pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(returning_header_input_object input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig & SiDigit & SiFront & SiFit & SiFloor & SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia) SiFloor);exact SiValue. }
assert(SiBefore:has_word before(strlit "si")si).
{ unfold has_word in *;rewrite(execution_caller_input_slot _ resumed before (path_code _ _ (proj1 M) _ _ Resume) To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite <-SiCall;exact Si. }
pose proof(execute_input_local before block si (path_code _ _ (proj1 M) _ _ A) Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(builder_payload_local block caller site args si pl SiBlock PtrBlock Path Here)as L.
unfold has_word in L,Local;rewrite L in Local;injection Local as <-.
rewrite Ptr,Addr in Published;injection Published as <-.
destruct(returned_withdrawals_after_block_key input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as(bs & Record & Before & After).
exists bs;split;[|exact(conj Before After)].
destruct(reached_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) constructor_tail resumed _ before (path_code _ _ (proj1 M) _ _ Resume) eq_refl To)as(_ & Const).
assert(Rec:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(rewrite Const;exact Record).
inversion Edge;subst;exact Rec.
Qed.
End Qz10cf.

Module Qz10d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz106b Qz106d Qz106e Qzcdb Qz106f Qz39b Qzb52 Qz162 Qz46 Qz7fa Qzb8f Qzcd3 Qz1056 Qzb1c Qz436 Qz891 Qz1a3 Qz7e Qz31f Qz100d Qz1c7 Qz869 Qz17 Qz1d Qz40a Qz22 Qz437 Qz1a2 Qz1 Qz4b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz29e Qz103e Qzb90 Qzb33 Qz19d Qz1a3 Qz100e Qz19b Qz3 Qz437 Qz1a2.
Import Qz1070 Qz1071 Qz103d Qzdb Qz7f Qz29f Qz384 Qz39b.
Import Qz10c3 Qz10c4 Qz10c5 Qz10c6 Qz191 Qzc7e Qz1073 Qz10c7 Qz10c8 Qz10c2 Qz1050.
Definition withdrawal_prefix_frame {F}(start:state 64 F):=forall block t s site caller args bo pl arr n mark,
reached Qz1d.entry_call start block_body block ->lreach block_body block site caller ->reached block_body block beacon_call_site t ->
caller_path(bind_key(strlit "txroot"))tx_root_allocation s beacon_call_site t ->lreach tx_root_allocation s site caller ->
calls_here site(strlit "build_mpt_indexed")args ->Some args=List.nth_error execute_builder_args 2 ->
has_word caller(strlit "pl")pl ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->allocated_through(w2n bo+88)(globals t) ->
w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(execution_withdrawal_frame pl arr mark n)mark ->
holds(execution_withdrawal_frame pl arr mark n)(memory t) ->holds(execution_withdrawal_frame pl arr mark n)(memory s).
Theorem execution_entries_from_prefix input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->withdrawal_prefix_frame start ->execution_index_entries start.
Proof.
intros D start Sites Values Prefix.
apply(execution_entries_from_descriptors input ctxt s0 k D Sites Values).
intros block site caller args ls At Path Here Enter Which.
apply(execution_withdrawal_entry_from_counted_frame input ctxt s0 k block site caller args ls D Sites At Path Here Which Enter).
intros t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held.
destruct(first_mark_run (bind_key(strlit "txroot"))(strlit "build_mpt_indexed")beacon_call_site tx_root_allocation t caller site args eq_refl Tail Here)as(s & Cut & Rest).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Cut))as Step.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as AtT;pose proof(reached_trans _ _ _ _ _ _ AtT Step)as AtS.
destruct(reached_tx_output_owner start s caller site args Cs AtS Rest Here Which)as(owner & Owner & Local).
destruct(txroot_preserves_beacon_floor t s (w2n bo+88) (path_code _ _ Cs _ _ AtT) Floor Step)as(hp & H & Low & Cap).
pose proof(Prefix block t s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held)as F0.
destruct(builder_count_after_scratch input ctxt s0 k block site caller args pl D Sites At Path Here Pl)as(Front & Key).
apply(execution_final_builder_suffix input ctxt s0 k owner s site caller args hp (execution_withdrawal_frame pl arr mark n)
D Sites Values Owner Local Rest Here Which H Cap);[|exact F0].
intros a Cell;destruct(withdrawal_frame_cells_after_scratch start pl arr mark n Front Key Fits Room a Cell)as(F & K & Old).
split;[exact F|split;[exact K|lia]].
Qed.
End Qz10d0.

Module Qz10d1.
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

Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz39b Qz3a1.
Import Qzc89 Qz399.
Theorem optional_access_old_word {F}(s t:state 64 F) tx hp fp sp a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(optional_access,s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as <-;exists hp;auto 8 using N.le_refl. }
destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L.
assert(Pre:Qz97.framed (set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:has_word bound(strlit "tx")tx)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M)as Mb.
destruct(access_binding_table bound last _ _ _ _ Mb Pm O Tb Fit Body)
as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Grow & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(installed_access_frame bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_ & H & H' & _);lia.
Qed.
End Qz10d1.

Module Qz10d2.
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

Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz39b Qz3a1.
Import Qzc89 Qz399.
Import Qz10d1 Qzc8c Qz3e.
Lemma word_tag_or_skip {F}(s t:state 64 F) key (tag:word 64) body:
evaluate(If(Cmp asm.Equal(Var Local key)(Const tag))body Skip,s)=(None,t) ->
has_word s key tag \/t=s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn [evaluate_body eval]in E.
destruct(FLOOKUP(locals s)key) as[[[w]| |]|]eqn:K;try discriminate E.
destruct(classical_dec(w=tag))as[->|Diff];[left;exact K|right].
cbn [ValWord asm.word_cmp]in E;destruct(bool_decide(w=tag))eqn:Eq in E;[apply bool_decide_spec in Eq;contradiction|].
change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
Lemma blob_or_authorization_frame {F}(s t:state 64 F) auth tx a hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate((if auth:bool then tagged_arm else blob_arm),s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,i<400 ->a<>(tx+n2w i)%w)by(intros;apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
destruct auth.
- destruct(word_tag_or_skip s t (strlit "t")(n2w 4)list_arm Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(authorizations_preserve_cell s t a tx M Tx Tag (Away 272 ltac:(lia))(Away 280 ltac:(lia)) Run hp fp sp P O ltac:(lia)).
- destruct(word_tag_or_skip s t (strlit "t")(n2w 3)(match blob_arm with If _ body _=>body|_=>Skip end) Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(blob_arm_preserves s t a tx M Tx Tag ltac:(intros;apply Away;lia) Run hp fp sp P O ltac:(lia)).
Qed.
Theorem decoder_suffix_old_word {F}(s t:state 64 F) tx hp fp sp a rv:
mapped s ->has_word s(strlit "tx")tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate(Seq optional_access after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(returning_sequence optional_access after_access s t rv eq_refl Run)as(u & Acc & Rest).
destruct(optional_access_old_word s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1 & P1 & O1 & G1 & E1).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(mapped_preserved _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(returning_sequence blob_arm (Seq tagged_arm signature_fields) u t rv eq_refl Rest)as(v & Blob & R2).
destruct(blob_or_authorization_frame u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia) Low Blob)as(h2 & P2 & O2 & G2 & E2).
assert(Tv:has_word v(strlit "tx")tx)by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(mapped_preserved _ u v _ Blob Mu)as Mv.
destruct(returning_sequence tagged_arm signature_fields v t rv eq_refl R2)as(z & Auth & Sign).
destruct(blob_or_authorization_frame v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia) Low Auth)as(h3 & P3 & O3 & G3 & E3).
assert(Tz:has_word z(strlit "tx")tx)by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(signature_record_outside z t tx rv a ltac:(intros;apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|lia]) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv)) Tz Sign)as(_ & E4).
now rewrite E4,E3,E2,E1.
Qed.
End Qz10d2.

Module Qz10d3.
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
Import Qz3a6 Qzc8f Qz10d2 Qz2c8.
Import alignment.
Lemma cut_transaction_region {F} mark target (u s:state 64 F) p tx hp fp sp a:
caller_path mark target u p s -> @tx_region_step F (before_mark mark p) ->mapped s ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s (strlit "tx") tx -> aligned 3 tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx Al Fit Low;destruct(before_mark_state _ _ _ _ _ Path)as(z & Run & Same).
rewrite <-(f_equal fst Same:memory z=memory u);exact(proj2(Check _ _ _ _ _ _ M P O Tx Al Fit Run) a Low).
Qed.
Example decoder_before_alloc_check:read_only no_reads(before_mark(binding_name "tx")rlp_decoder)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_decoder_old_word {F}(s t:state 64 F) base frame scratch cell rv:
mapped s ->arena_pointers s base frame scratch ->ordered_arenas base frame scratch ->
w2n cell+8<=w2n base ->evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M Pin Oin Low E;assert(Arenas:guest_arenas s) by (exists base,frame,scratch;auto);destruct decoder_prefix_checks as (First & Second & Third & Heap2 & Heap3).
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & _ & Bind1).
destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path1 First M Arenas) as (tx & fp & sp & P & O).
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated tx fp sp v (proj1 Ma) P O L Alloc) as (-> & Room & P1 & O1 & CleanAlloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first(strlit "tx")tx) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path2 Second M1 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P1 O1))))) as (h & f & sp' & Pb & Ob).
pose proof(prefix_heap_slot _ _ _ _ _ Path2 (proj1 M1) Heap2) as H1.
assert(Hh:h=heap_next tx(n2w 400)).
{ pose proof(proj1 Pb) as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h)) in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h)) in H;rewrite(proj1 P1) in H;injection H;auto. }
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact T1).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(bounded_slices_frame (set_locals params(dec_clock b)) mid h f sp' out Mb Pb Ob Slices) as (n & -> & _ & SliceRoom & P2 & O2 & CleanSlice & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ (set_locals params(dec_clock b)) _ _ Slices Mb).
destruct(checked_prefix_path _ _ _ _ after_slices_path _ _ _ _ _ R3 Body) as (pre & last & Path3 & R & Slots3 & End).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path3 Third M2 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P2 O2))))) as (hp & ff & ss & P3 & O3).
pose proof(prefix_heap_slot _ _ _ _ _ Path3 (proj1 M2) Heap3) as H2.
assert(Hp:hp=heap_next h(n2w(w2n n*16))) by (pose proof(proj1 P3) as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp)) in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp)) in H;rewrite(proj1 P2) in H;injection H;auto).
assert(Tp:has_word pre(strlit "tx")tx) by (unfold has_word;rewrite(Slots3 _ (or_introl eq_refl));unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
destruct(returning_sequence optional_access after_access pre last rv eq_refl End) as (post & Arm & Rest).
assert(Before:w2n tx+400<=w2n hp) by (change(w2n(n2w 400:word 64)) with 400 in Room;subst h hp;lia).
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (e2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
(* Recover the exit frames of the two successful declaration calls. *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args) by congruence end;subst args'.
assert(FnEq:fn'=function_body guestFn_rlp_list_to_slices) by congruence;assert(ParamEq:params'=params) by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in End';rewrite Body in End';injection End' as <-.
destruct(before_mark_state _ _ _ _ _ Path1)as(zero & Run0 & Same0).
pose proof(read_only_sound _ (@no_reads_sound F) _ decoder_before_alloc_check _ _ _ (proj1 M) Run0)as SameStart.
pose proof(eq_trans(eq_sym Same0)SameStart)as PreAlloc.
assert(Base:tx=base)by(pose proof(proj1 P)as H;rewrite(f_equal snd PreAlloc:globals a=globals s)in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;pose proof(proj1 Pin)as J;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in J;rewrite J in H;injection H;auto).
assert(LowTx:w2n cell+8<=w2n tx)by(now rewrite Base).
assert(Al:aligned 3 tx)by(unfold ordered_arenas in O;tauto).
assert(Bound:w2n tx+400<=w2n h)by(change(w2n(n2w 400:word 64)) with 400 in Room;rewrite Hh;exact Room).
assert(T2:has_word second(strlit "tx")tx)by(unfold second,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
change(w2n(n2w 400:word 64)) with 400 in Room.
pose proof(cut_transaction_region _ _ _ _ _ _ _ _ _ cell Path2 (@checked_transaction_header F) M1 P1 O1 T1 Al Room LowTx)as Header.
pose proof(cut_transaction_region _ _ _ _ _ _ _ _ _ cell Path3 (@checked_transaction_fields F) M2 P2 O2 T2 Al ltac:(eapply N.le_trans;[exact Bound|];eapply N.le_trans;[|exact SliceRoom];lia) LowTx)as Fields.
pose proof(decoder_suffix_old_word _ _ _ _ _ _ cell _ Mp Tp P3 O3 Before LowTx End)as Suffix.
rewrite(f_equal fst (eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last),Suffix,Fields.
change(memory mid cell=memory s cell).
rewrite(proj2(proj2 CleanSlice) cell ltac:(lia));change(memory b cell=memory s cell);rewrite Header.
change(memory allocated cell=memory s cell);rewrite CleanAlloc;exact(f_equal(fun g=>fst g cell)PreAlloc).
Qed.
Theorem transaction_decoder_old_word {F}(s t:state 64 F) hp fp sp a rv:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n a+8<=w2n hp ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M P O Low Run.
destruct(transaction_decoder_call_frame s t rv M Run)as(en & last & Body & Me & Enter & Exit).
assert(Pe:arena_pointers en hp fp sp)by(unfold arena_pointers;rewrite(f_equal snd Enter:globals en=globals s);exact P).
rewrite(f_equal fst Exit:memory t=memory last),(returning_decoder_old_word en last hp fp sp a rv Me Pe O Low Body).
exact(f_equal(fun g=>fst g a)Enter).
Qed.
End Qz10d3.

Module Qz10d4.
Import Qz1a3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz10ca Qz10c7 Qzcdb Qz1d Qz5 Qz3 Qz7e Qz19d Qz31f Qz100d Qz2ff Qz17 Qz869 Qz865 Qz60f Qz62f Qz3a8 Qz40a Qz39b Qz162 Qz5da Qz5db Qz5f9 Qz2f4 Qz65a Qz50 Qz436 Qz996 Qz1a2 Qz437 Qz22 Qz5f2 Qz441 Qz43c Qz5f Qz4b Qz634.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10d3 Qz3a6.
Local Definition tx_decode_body_mark(p:prog 64):=match p with
|Dec tx _ (Const _) (Dec rc _ (Const _) _)=>bool_decide(tx=strlit "tx" /\rc=strlit "rc")
|_=>false end.
Local Example tx_decode_exclusions:
forallb(excluded_entry tx_decode_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry tx_decode_body_mark init_only)(functions guestAst)=true /\
forallb(excluded_entry tx_decode_body_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_decode_transaction_frame input ctxt s0 k root b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
output_tail_floor_check root=true ->checked_live_saved_pairs start ->reached Qz1d.entry_call start root b ->
allocated_through low(globals b) ->reached root b(function_body guestFn_decode_transaction)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(function_body guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Tracks Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order _ M Base(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct tx_decode_exclusions as(A & I & W).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena tx_decode_body_mark start s (function_body guestFn_decode_transaction) 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp & fp & sp & Ptr & O).
destruct(observed_output_floor tx_decode_body_mark root b s (function_body guestFn_decode_transaction) low W C
Tracks Floor Site eq_refl)as(mark & Hp & Bound).
pose proof(proj1 Ptr)as H;change(heap_ptr_at s hp)in H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
apply(holds_local frame (memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
exact(transaction_decoder_old_word s t mark fp sp a ret (path_mapped _ _ _ _ M R) Ptr O ltac:(lia) Run).
Qed.
Theorem beacon_decode_transaction_frame input ctxt s0 k b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start beacon_call_site b ->
allocated_through low(globals b) ->reached beacon_call_site b(function_body guestFn_decode_transaction)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(function_body guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start;exact(reached_decode_transaction_frame input ctxt s0 k beacon_call_site b s t low frame ret D Qz10c7.beacon_tracks_floor).
Qed.
End Qz10d4.

Module Qz10d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz106b Qz106d Qz106e Qzcdb Qz106f Qz39b Qzb52 Qz162 Qz46 Qz7fa Qzb8f Qzcd3 Qz1056 Qzb1c Qz436 Qz891 Qz1a3 Qz7e Qz31f Qz100d Qz1c7 Qz869 Qz17 Qz1d Qz40a Qz22 Qz437 Qz1a2 Qz1 Qz4b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz29e Qz103e Qzb90 Qzb33 Qz19d Qz1a3 Qz100e Qz19b Qz3 Qz437 Qz1a2.
Import Qz1070 Qz1071 Qz103d Qzdb Qz7f Qz29f Qz384 Qz39b.
Import Qz10c3 Qz10c4 Qz10c5 Qz10c6 Qz191 Qzc7e Qz1073 Qz10c7 Qz10c8 Qz10c2 Qz1050.
Import Qz10cd Qz10cf Qz10d0 Qz2f5 Qzc6c Qz65a.
Import Qz10d4.
Definition six_beacon_writers f:=seven_beacon_writers f && negb(bool_decide(f=strlit "decode_transaction")).
End Qz10d5.

Module Qz10d6.
Import Qz10 Qzc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz1c7 Qz1c8 Qz31 Qz2 Qz1 Qzf Qz5 Qz3 Qz4b Qz195.
Open Scope N_scope.
Import Qz6e2 Qzc7d Qz7e Qzb8f.
Definition output_descriptor_prefixes {F}(s:state 64 F)tx rc mark i:=
indexed_descriptor_values s tx mark i /\indexed_descriptor_values s rc mark i.
End Qz10d6.

Module Qz10d7.
Import Qz60.
Import Qz19d.
Import Qz195.
Import extra.
Import Qz9b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qzc87 Qzc88 Qzc91 Qzc90 Qz39f Qz399 Qz97 ProtectedGlobal Qz2a5 Qz3e Qz17.
Import Qz3c Qz1c7 Qzc Qz10 Qz1a3.
Import Qz107c Qz105 Qz103d.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Qz7e.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End Qz10d7.

Module Qz10d8.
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
Import Qz78e Qz9cc.

Import Qza02 Qz384 Qz19f.
Import Qz5da Qz5d9 Qz43b Qza0a.
Import Qz1c7 Qz10d7 Qz10d6.
Theorem iteration_heap_floor {F}(s t:state 64 F) low:let p:=Qz1c7.tx_iteration in
code s=guest_table ->allocated_through low(globals s) ->
evaluate(p,s)=(None,t) ->allocated_through low(globals t).
Proof.
intros p C Init E.
assert(Marks:check_marks [] p=true)by reflexivity.
assert(Pure:writes_other_heap p=true)by reflexivity.
assert(No:excludes_site mem_init_mark after_memory_init p=true)by reflexivity.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Logic.I (N.le_0_l _) Init).
Qed.

Lemma trace_heap_floor {F}(s t:state 64 F)ds js low:
block_transactions s t ds js ->code s=guest_table ->allocated_through low(globals s) ->allocated_through low(globals t).
Proof.
intros Trace;induction Trace;intros C Floor;[exact Floor|].
apply IHTrace;[change(code u=guest_table);rewrite(evaluate_code_invariant _ _ _ _ H0);exact C|].
exact(iteration_heap_floor(dec_clock s)u low C Floor H0).
Qed.
End Qz10d8.

Module Qz10d9.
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
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz865 Qz869 Qz1a2 Qz3ad.
Import Qz162 Qz29d Qzc7e Qz1c7 Qzc81 Qz2ff Qz4be Qz4bf Qzc7d Qz4c Qz4d Qz1 Qz7f Qz2a5 Qzdb Qz195 Qza6.
Import Qzc82.
Theorem timed_transaction_array_publication {F}(start u:state 64 F) lower:mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start receipt_alloc u ->lower<=clock u ->
exists bo array n top,has_word u(strlit "ntx")n /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 24)%w /\gas_cell u bo 24=panSem.Word array /\
w2n bo+88<=w2n array /\w2n array+w2n(array_bytes n)<=w2n top /\heap_ptr_at u top /\w2n top<=w2n heap_limit /\array=heap_next bo(n2w 88).
Proof.
intros M B Stand Pair Site Time.
destruct(recover_route _ _ _ _ start u block_array_path (proj1 M) Site) as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
assert(PriorTime:lower<=clock s).
{ pose proof(child_clock_bound _ _ _ _ Ea)as A;pose proof(child_clock_bound _ _ _ _ Eb)as B1;pose proof(child_clock_bound _ _ _ _ Ec)as C1;pose proof(child_clock_bound _ _ _ _ Ed)as D1;lia. }
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin PriorTime).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O);pose proof(path_mapped _ _ _ _ M Begin) as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a)) by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b)) by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc) as(Bo & Pa & Oa & Gap).
assert(G:globals b=globals a) by(apply(clearing_block_globals a b bo (proj1(mapped_preserved _ _ _ _ Alloc Ms)) Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(heap_next bo(n2w 88)));lia|exact Clear]).
set(array:=heap_next bo(n2w 88)) in *.
assert(Pb:arena_pointers b array fp sp) by(unfold arena_pointers;rewrite G;exact Pa).
assert(Mb:mapped b) by(exact(mapped_preserved _ _ _ _ Clear (mapped_preserved _ _ _ _ Alloc Ms))).
destruct(installed_binding_edge [seq_second] at_receipt_array _ _ _ _ _ receipt_alloc b c (proj2(proj2 block_array_path)) (proj1 Mb) Ec) as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(count_bytes_read b vs Args) as(n & Ntx & ->);set(top:=heap_next array(array_bytes n)).
rewrite(proj1 Mb) in L;destruct(alloc_array_call _ _ _ _ (dec_clock b) mid array fp sp val (proj1 Mb) Pb Oa L Run) as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qz2a5.preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);change(globals(set_locals ls(dec_clock b))) with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid)) in *.
assert(Wrote:evaluate(tx_store,bound)=(None,d)) by(inversion Ed;subst;assumption).
assert(V:has_word bound(strlit "txs")array) by(unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(stored_word bound d _ (loc "txs") _ array (gas_address_eval bound _ _ 24 Gb) V Wrote) as(D & Value & _).
destruct(store_keeps_bindings _ _ _ _ Wrote) as(Ld & Gd).
exists bo,array,n,top;split;[unfold has_word;rewrite Ld;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold heap_ptr_at;rewrite Gd;exact(proj1 Pm)|split;[exact(proj1(proj2 Om))|reflexivity]]]]]]].
Qed.
End Qz10d9.

Module Qz10da.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10bf Qzdb Qz46 Qz2f5 Qz4d Qz4c Qz7f Qz159.
Definition vector_offset (receipt:bool):N:=if receipt then 72 else 40.
Definition publish_block_vector receipt:=Store(gas_addr(strlit "bo")(vector_offset receipt))(Var Local(block_list_key receipt)).
Definition first_list_command(p:prog 64):=match p with DecCall _ _ _ _ (Seq w _) => Some w |_=>None end.
Example vector_publication_syntax:forall receipt,
map first_list_command(guest_sites(block_list_mark receipt)Qz1d.entry_call)=[Some(publish_block_vector receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Example vector_observer_checked:forall receipt tail,
let mark:=block_list_mark receipt in
let site:=DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail in
forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qz5da.writer_family)(functions guestAst)=true /\
excludes_site mark Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true.
Proof. intros [] tail;vm_compute;repeat split;reflexivity. Qed.
Definition vector_return_tail(p:prog 64):=match p with DecCall _ _ _ _ (Seq _ q)=>Some q|_=>None end.
Definition vector_continuation receipt:=match guest_sites(block_list_mark receipt)Qz1d.entry_call with
|p::_=>match vector_return_tail p with Some q=>q|None=>Skip end|_=>Skip end.
Example vector_return_unique:forall receipt,map vector_return_tail(guest_sites(block_list_mark receipt)Qz1d.entry_call)=[Some(vector_continuation receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Local Opaque vector_continuation guestAst guest_table message_wrapper guest_sites.
Import Qz40a.
Theorem funded_published_vector_canonical {F} receipt (start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start message_wrapper en ->lower<=clock en ->
exists rest t bo l data hp,rest=vector_continuation receipt /\
reached Qz1d.entry_call start rest t /\reached rest t message_wrapper en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n data+128)(globals t) /\
gas_cell t bo(vector_offset receipt)=panSem.Word l /\vector_words t l data 0 16 /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp /\data=heap_next l(n2w 24).
Proof.
intros M Base Prior Saved Visit Time.
destruct(initial_block_list_before_message receipt start en lower M Base Prior Saved Visit Time)
as(tail & s & ret & l & data & hp & Seen & Run & Ptr & Root & Words & Header & Room & Heap & Path).
set(caller:=set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret))in *.
assert(Ts:lower<=clock s).
{ pose proof(path_clock_bound _ _ _ _ Path)as P;change(clock en<=clock ret)in P;
pose proof(evaluate_clock _ _ _ _ Run)as R;change(clock ret<=clock s-1)in R;lia. }
destruct(block_record_at_observer _ _ start s lower (vector_observer_checked receipt tail) M Base Prior Saved Seen Ts)
as(bo & h & Bo & H & Old).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
assert(C:=path_code _ _ (proj1 M) _ _ Seen).
assert(Bc:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo));
rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (function_body guestFn_lst_new,initial_vector_entry s) C eq_refl _ _ Run);exact Bo. }
assert(Mark:block_list_mark receipt(DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail)=true)
by(destruct receipt;reflexivity).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as Member.
pose proof(in_map vector_return_tail _ _ Member)as Which;rewrite vector_return_unique in Which.
apply(in_map first_list_command)in Member;rewrite vector_publication_syntax in Member.
destruct Member as[Eq|[]];destruct tail;try discriminate Eq;cbn [first_list_command]in Eq;injection Eq as <-.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cc.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & t & Edge & Last)];[discriminate E|];inversion Edge;subst.
- destruct block_output_dominates_messages as(_ & _ & _ & _ & Writers & _ & Yes).
assert(No:excludes_site message_alloc_head Qz5da.writer_family(publish_block_vector receipt)=true)by(destruct receipt;reflexivity).
pose proof(excluded_reach _ _ Writers _ _ _ _ Cc No Last);congruence.
- destruct(stored_word caller t (gas_addr(strlit "bo")(vector_offset receipt))(Var Local(block_list_key receipt))
_ l (gas_address_eval _ _ _ _ Bc)(bind_same _ _ _) H4)as(_ & Cell & Keep).
assert(Canonical:data=heap_next l(n2w 24)).
{ destruct(heap_list_vector_header (initial_vector_entry s) ret l (ValWord l) C Ptr (proj2 Old) Run)as(cap & _ & _ & _ & W & _).
destruct Words as(W0 & _);rewrite W0 in W;now injection W. }
exists q,t,bo,l,data,hp.
split;[destruct Which as[Eq|[]];injection Eq;auto|].
split;[eapply reached_child;eassumption|split;[exact Last|]].
pose proof(proj2(store_keeps_bindings _ _ _ _ H4))as G.
split;[rewrite G;exact Bc|].
assert(Fund:allocated_through(w2n data+128)(globals ret)).
{ destruct(heap_list_vector_storage (initial_vector_entry s) ret l (ValWord l) C Ptr (proj2 Old) Run)
as(esz & cap & Esz & Cap & Next & Space & _ & _ & W & _).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-.
destruct Words as(W0 & _);rewrite W0 in W;injection W as ->.
eexists;split;[exact Next|exact Space]. }
split;[rewrite G;exact Fund|split;[exact Cell|]].
split;[|tauto].
assert(Off:vector_offset receipt<=72)by(destruct receipt;cbn;lia).
change(w2n data+128<=w2n hp<=2952790016)in Room.
destruct Words as(W0 & W8 & W16);unfold vector_words,gas_cell in *.
repeat split;rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;
rewrite !frame_slot_offset in Clash by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz10da.

Module Qz10db.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10bf Qzc7e Qzc7d Qz194 Qz4c Qzdb Qz7f Qz3e Qz3c Qz2f5 Qz159.
Import Qz10c0 Qzcd1 Qz40a Qz39b Qz1a3 Qz2a0 Qz70 Qz46 Qz4d.
Local Opaque guestAst guest_table message_wrapper.
Definition after_output_factories:=checked_suffix "bal_init" output_tail.
Definition receipt_field_ready {F}(s:state 64 F) bo arr:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals s) /\
gas_cell s bo 32=panSem.Word arr.
Definition receipt_factory_route p:=forall F(s en:state 64 F) bo arr,
mapped s ->receipt_field_ready s bo arr ->reached p s message_wrapper en ->
exists t,reached p s after_output_factories t /\reached after_output_factories t message_wrapper en /\receipt_field_ready t bo arr.
Lemma receipt_route_end:receipt_factory_route after_output_factories.
Proof. intros F s en bo arr M L R;exists s;split;[constructor|auto]. Qed.
Lemma receipt_route_store off e q:32<off<88 ->receipt_factory_route q ->
receipt_factory_route(Seq(Store(gas_addr(strlit "bo")off)e)q).
Proof.
intros O Next F s en bo arr M (Bo & Floor & Cell) Path.
destruct block_output_dominates_messages as(_ & _ & _ & _ & Ex & _ & Yes).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & u & Edge & Tail)];[rewrite <-E in Yes;discriminate Yes|];inversion Edge;subst.
- pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 M)
(eq_refl:excludes_site message_alloc_head Qz5da.writer_family(Store(gas_addr(strlit "bo")off)e)=true)Tail);congruence.
- lazymatch goal with W:evaluate(Store _ _,_)=(None,_)|-_=>pose proof(proj2(store_keeps_bindings _ _ _ _ W))as G;
pose proof(store_above s u (gas_addr(strlit "bo")off) e _ (w2n bo+off) M(gas_address_eval s _ _ _ Bo))as Keep;
pose proof(mapped_preserved _ _ _ _ W M)as Mu end.
assert(Space:w2n bo+88<dimword 64)by(destruct Floor as(h & H & Bounds);pose proof(w2n_lt h);lia).
assert(Ready:receipt_field_ready u bo arr).
{ split;[now rewrite G|split;[now rewrite G|]]. unfold gas_cell in *.
rewrite Keep;try assumption;rewrite frame_slot_offset by lia;lia. }
destruct(Next F u en bo arr Mu Ready Tail)as(t & A & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact A]|exact Rest].
Qed.
Lemma receipt_route_factory k key sh args q:
heap_list_family(block_factory_name k)=true ->receipt_factory_route q ->
receipt_factory_route(DecCall key sh(block_factory_name k)args q).
Proof.
intros A Next F s en bo arr M (Bo & Floor & Cell) Path.
destruct(block_list_cuts false)as(_ & _ & _ & _ & Ex & _).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Yes).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & u & Edge & Tail)];[rewrite <-E in Yes;discriminate Yes|];inversion Edge;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Ex _ _ _ _ _ _ (proj1 M) H A)as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);congruence.
- set(frame:=word_points_to(bo+n2w 32)%w(panSem.Word arr)).
assert(Owned:forall a,cells frame a ->w2n a+8<=w2n bo+88).
{ intros a ->;rewrite frame_slot_offset;[lia|destruct Floor as(h & _ & Space);pose proof(w2n_lt h);lia]. }
lazymatch goal with H:Qz7e.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st)=(Some(panSem.Return _),_)|-_=>
destruct(block_factory_frame k _ _ _ _ _ _ _ _ frame M H Floor Owned Cell W)as(Floor' & Cell');
pose proof(mapped_preserved _ _ _ _ W M)as Mu;
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) H ltac:(destruct k;reflexivity))as Allowed;
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (pr,st) (proj1 M) Allowed _ _ W)as G end.
lazymatch type of Tail with reached _ ?caller _ _=>assert(Ready:receipt_field_ready caller bo arr)
by(split;[cbn [set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Cell')]);destruct(Next F caller en bo arr Mu Ready Tail)as(t & At & Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|exact Rest].
Qed.
Theorem receipt_array_crosses_factories:receipt_factory_route after_receipt_array.
Proof.
repeat first[apply receipt_route_end|apply receipt_route_store;[cbn;lia|]|
apply(receipt_route_factory BlockAllocate);[reflexivity|]|apply(receipt_route_factory BlockList);[reflexivity|]].
Qed.
Import Qz10da.
Definition after_logs_binding:=match after_receipt_array with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem published_receipt_field_after_factories {F}(start t en:state 64 F) lower bo arr:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start after_receipt_array t ->reached after_receipt_array t message_wrapper en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->gas_cell t bo 32=panSem.Word arr ->
exists ready,reached Qz1d.entry_call start after_output_factories ready /\reached after_output_factories ready message_wrapper en /\
receipt_field_ready ready bo arr.
Proof.
intros M B Prior Saved Root Path Time Bo Cell.
destruct(block_record_at_observer _ _ start t lower (vector_observer_checked false after_logs_binding)
M B Prior Saved Root ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia))as(b & hp & Name & Heap & Room).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mt)
(eq_refl:keeps_key(strlit "bo")outside_block_callers after_receipt_array=true) Path))as Same.
rewrite Same,Name in Bo;injection Bo as <-.
assert(Ready:receipt_field_ready t b arr)by(split;[exact Name|split;[exists hp;auto|exact Cell]]).
destruct(receipt_array_crosses_factories F t en b arr Mt Ready Path)as(z & At & Rest).
exists z;split;[eapply reached_trans;eassumption|exact Rest].
Qed.
End Qz10db.

Module Qz10dc.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10bf Qzc7e Qzc7d Qz194 Qz4c Qzdb Qz7f Qz3e Qz3c Qz2f5 Qz159.
Import Qz10c0 Qzcd1 Qz40a Qz39b Qz1a3 Qz2a0 Qz70 Qz46 Qz4d.
Local Opaque guestAst guest_table message_wrapper.
Import Qz10db Qz4d1 Qz51 Qz8c Qz3c Qz172.
Definition first_system_site:=checked_suffix "process_unchecked_system_transaction" after_output_factories.
Definition setup_builder_call:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Definition builder_family f:=existsb(fun k=>bool_decide(f=k))(map strlit["bal_init";"htab_new";"alloc";"memzero";"trap_with"]).
Example receipt_builder_checks:
after_output_factories=Seq setup_builder_call(Seq Skip first_system_site) /\
forallb(excluded_entry message_alloc_head builder_family)(functions guestAst)=true /\
excludes_site message_alloc_head builder_family setup_builder_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition funded_block_frame {F}(s:state 64 F)bo low frame:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\allocated_through low(globals s) /\holds frame(memory s).
Lemma receipt_global_factory {F} k key args (s t:state 64 F) bo low frame:
(forall x,cells frame x ->w2n x+8<=low) ->key<>strlit "bo" ->key<>strlit "heap_ptr" ->mapped s ->funded_block_frame s bo low frame ->
evaluate(panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args,s)=(None,t) ->funded_block_frame t bo low frame.
Proof.
intros Owned Nb Nh M (Bo & Floor & Cell) Exec;rewrite evaluate_eqn in Exec;cbn [evaluate_body]in Exec.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate Exec].
destruct(lookup_code(code s)(block_factory_name k)vs)as[[pc [ls rt]]|]eqn:L;[|discriminate Exec].
destruct(clock s=?0)eqn:Tick;[discriminate Exec|];rewrite fix_clock_evaluate in Exec.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Run;[destruct r|];try discriminate Exec.
destruct(negb _)in Exec;[discriminate Exec|];destruct(is_valid_value _ _ _ _)in Exec;[|discriminate Exec].
injection Exec as <-.
assert(C:Qz7e.entry_call s(block_factory_name k)args pc ls rt)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(block_factory_frame k s mid args pc ls rt _ _ frame M C Floor Owned Cell Run)as((hp & Heap & Room) & Kept).
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) C ltac:(destruct k;reflexivity))as Ok.
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (pc,set_locals ls(dec_clock s)) (proj1 M) Ok _ _ Run)as G.
split;[|split;[exists hp;split;[|exact Room]|exact Kept]];cbn [set_kvar set_global set_globals set_locals globals];
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[congruence|rewrite G;exact Bo|congruence|exact Heap].
Qed.
Definition builder_fields_framed (p:prog 64):=forall F(s t:state 64 F)bo low frame ret,
(forall x,cells frame x ->w2n x+8<=low) ->mapped s ->funded_block_frame s bo low frame ->evaluate(p,s)=(Some(panSem.Return ret),t) ->funded_block_frame t bo low frame.
Lemma builder_field_step k key args q:key<>strlit "bo" ->key<>strlit "heap_ptr" ->builder_fields_framed q ->
builder_fields_framed(Seq(panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args)q).
Proof.
intros Nb Nh More F s t bo low frame ret Owned M L R;destruct(returning_sequence (panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args) q s t ret eq_refl R)as(u & W & Tail).
exact(More F u t bo low frame ret Owned (mapped_preserved _ _ _ _ W M)(receipt_global_factory k key args s u bo low frame Owned Nb Nh M L W) Tail).
Qed.
Lemma builder_field_done:builder_fields_framed(Seq(Assign Global(strlit "bal_index")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros F s t bo low frame ret Owned M (B & (hp & H & Room) & W)E.
destruct(returning_sequence (Assign Global(strlit "bal_index")(Const(n2w 0))) _ s t ret eq_refl E)as(u & Put & R).
rewrite evaluate_eqn in Put;cbn [evaluate_body eval]in Put;destruct(is_valid_value _ _ _ _)in Put;[injection Put as <-|discriminate Put].
rewrite evaluate_eqn in R;injection R as _ <-.
split;[|split;[exists hp;split;[|exact Room]|exact W]].
all:cbn [set_kvar set_global set_globals globals set_locals];try rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem builder_framed_prior:builder_fields_framed(function_body guestFn_bal_init).
Proof.
repeat first[apply builder_field_done|apply(builder_field_step BlockHashTable);[discriminate|discriminate|]|
apply(builder_field_step BlockAllocate);[discriminate|discriminate|]].
Qed.


Theorem prior_frame_at_first_system {F}(start z en:state 64 F) bo low frame:
(forall a,cells frame a ->w2n a+8<=low) ->mapped start ->reached Qz1d.entry_call start after_output_factories z ->reached after_output_factories z message_wrapper en ->
funded_block_frame z bo low frame ->exists t,reached Qz1d.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
funded_block_frame t bo low frame.
Proof.
intros Owned M Root Path Ready;destruct receipt_builder_checks as(Syntax & Ex & No).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Mark).
pose proof(path_mapped _ _ _ _ M Root)as Mz.
rewrite Syntax in Root,Path.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 Mz) No Tail);congruence. }
match goal with W:evaluate(setup_builder_call,_)=(None,?st) |- _=>pose proof(mapped_preserved _ _ _ _ W Mz)as Mt;
assert(Rt:funded_block_frame st bo low frame)end.
{ match goal with W:evaluate(setup_builder_call,_)=(None,_)|-_=>destruct(ordinary_call_exit _ _ _ _ _ W Logic.I)
as(vs & pc & ls & rt & rv & mid & _ & L & Run & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mz),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(builder_framed_prior F (set_locals ls(dec_clock z)) mid bo low frame rv Owned Mz Ready Run). }
assert(RootT:reached Qz1d.entry_call start (Seq Skip first_system_site)t)by(eapply reached_child;[exact Root|exact Edge]).
destruct(reach_first _ _ _ _ Tail)as[(E & _)|(q & u & Step & Last)].
{ pose proof(f_equal message_alloc_head E)as Bad;change(false=true)in Bad;discriminate Bad. }
inversion Step;subst.
{ pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 Mt)(eq_refl:excludes_site message_alloc_head builder_family Skip=true) Last);congruence. }
match goal with W:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in W;injection W as <- end.
exists t;split;[eapply reached_child;[exact RootT|exact Step]|auto].
Qed.
Theorem receipt_field_at_first_system {F}(start z en:state 64 F) bo arr:
mapped start ->reached Qz1d.entry_call start after_output_factories z ->reached after_output_factories z message_wrapper en ->
receipt_field_ready z bo arr ->exists t,reached Qz1d.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
receipt_field_ready t bo arr.
Proof.
intros M R Path Ready;apply(prior_frame_at_first_system start z en bo (w2n bo+88)(word_points_to(bo+n2w 32)%w(panSem.Word arr)));try assumption.
intros x ->;destruct Ready as(_ & (h & _ & S) & _);rewrite frame_slot_offset;pose proof(w2n_lt h);lia.
Qed.
End Qz10dc.

Module Qz10dd.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4 Qz46c.
Section UniqueSite.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Definition children_safe(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>off a && off b
|While _ _=>false
|Dec _ _ _ b=>off b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f && off b
|Call _ f _=>outside f|_=>true end.
Definition single_choice(p:prog 64):bool:=match p with
|Seq a b=>off a ||off b
|While _ b=>off p
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f ||off b
|_=>true end.
Definition separated(p:prog 64):bool:=if mark p then children_safe p else single_choice p.
Hypothesis closed:forallb(excluded_entry mark outside)(functions guestAst)=true.
Local Opaque guestAst guest_table evaluate.
Lemma no_marked_child {F} p (s:state 64 F) q t:code s=guest_table ->children_safe p=true ->child_run p s q t ->off q=true.
Proof.
intros C Q H;destruct H;cbn[children_safe]in Q.
- exact Q.
- exact(proj1(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- apply andb_true_iff in Q as[A B];destruct(negb _);assumption.
- apply(excluded_body mark outside closed _ _ _ _ _ _ C H);destruct kind as[[dst [[tag [k h]]|]]|];cbn[children_safe]in Q;try exact Q;exact(proj1(proj1(andb_true_iff _ _)Q)).
- apply(excluded_body mark outside closed _ _ _ _ _ _ C H);exact(proj1(proj1(andb_true_iff _ _)Q)).
- discriminate Q.
- discriminate Q.
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
Qed.
Lemma call_child_deterministic {F}(s:state 64 F) f args a x rt b y sh:
Qz7e.entry_call s f args a x rt ->Qz7e.entry_call s f args b y sh ->a=b /\ x=y.
Proof. intros(v & V & L & _)(w & W & R & _);rewrite V in W;injection W as <-;rewrite L in R;now injection R. Qed.
Lemma live_child_unique {F} p(s:state 64 F)q t r u:
code s=guest_table ->single_choice p=true ->child_run p s q t ->child_run p s r u ->off q=false ->off r=false ->q=r /\t=u.
Proof.
intros C Safe A B;destruct A;inversion B;subst;cbn[single_choice]in Safe;intros Q R;
try solve[split;congruence|apply orb_true_iff in Safe;intuition congruence].
all:try match goal with E:Qz7e.entry_call ?st ?f ?args ?a ?ls ?rt,G:Qz7e.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
first [constr_eq E G;fail 1|destruct(call_child_deterministic _ _ _ _ _ _ _ _ _ E G)as[? ?];subst] end.
all:try solve[split;congruence].
all:try solve[apply orb_true_iff in Safe as[Name|Suffix];[match goal with E:Qz7e.entry_call _ _ _ ?b _ _,No:off ?b=false |- _=>pose proof(excluded_body mark outside closed _ _ _ _ _ _ C E Name);congruence end|congruence]].
1: rewrite H in H6;injection H6 as <-;split;reflexivity.
all:apply orb_true_iff in Safe as[Name|Suffix];try congruence.
all:match goal with E:Qz7e.entry_call _ _ _ ?b _ _,N:off ?b=false |- _=>assert(X:off b=true)by(eapply excluded_body;[exact closed|exact C|exact E|exact Name]);congruence end.
Qed.
End UniqueSite.
End Qz10dd.

Module Qz10de.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4 Qz46c.
Import Qz10dd Qz46b.
Import Qz1d Qzce4 Qzcdb Qz99b.
Definition beacon_site_mark(p:prog 64):=match p with
| Seq(Call _ f (Var Global k::_)) _=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Definition outside_beacon:=outside_names(List.map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block"]).
Example beacon_unique_check:
forallb(excluded_entry beacon_site_mark outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated beacon_site_mark outside_beacon p)) Qz1d.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
End Qz10de.

Module Qz10df.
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
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz865 Qz869 Qz1a2 Qz3ad.
Import Qz162 Qz29d Qzc7e Qz1c7 Qzc81 Qz2ff Qz4be Qz4bf Qzc7d Qz4c Qz4d Qz1 Qz7f Qz2a5 Qzdb Qz195 Qza6.
Import Qzc82.
Import Qz10dc Qz10db Qz10de Qzcd1 Qz39b Qz40a Qz70 Qz511 Qz248 Qz2f5 Qzfd7 Qz159 Qz1b Qz46 Qz4da.
Definition into_first_system(p:prog 64):=forall F(s first:state 64 F) bo frame,
mapped s ->(forall a,cells frame a ->w2n a+8<=w2n bo+32) ->funded_block_frame s bo (w2n bo+88) frame ->
caller_path beacon_site_mark first_system_site first p s ->funded_block_frame first bo (w2n bo+88) frame.
Lemma stopped_caller_state {F} mark target(t:state 64 F) p s:caller_path mark target t p s ->mark p=true ->s=t.
Proof. intro Path;destruct Path;congruence. Qed.
Lemma first_system_stops:into_first_system first_system_site.
Proof. intros F s first bo fr M Own Start Path;rewrite <-(stopped_caller_state _ _ _ _ _ Path eq_refl);exact Start. Qed.
Lemma first_system_seq a b:beacon_site_mark(Seq a b)=false ->
(forall F(s t:state 64 F) bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->
funded_block_frame s bo(w2n bo+88)frame ->evaluate(a,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)frame) ->
into_first_system b ->into_first_system(Seq a b).
Proof.
intros Off Safe Rest F s first bo fr M Own Live Path;inversion Path;subst;try congruence.
eapply Rest;[eapply mapped_preserved;eassumption|exact Own|eapply Safe;eassumption|eassumption].
Qed.
Lemma factory_prior_store off e:32<=off<88 ->forall F(s t:state 64 F) bo frame,
mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->funded_block_frame s bo(w2n bo+88)frame ->
evaluate(panLang.Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)frame.
Proof.
intros Offset F s t bo fr M Own (Bo & Floor & Held) Run;pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]].
assert(Room:w2n bo+88<dimword 64)by(destruct Floor as(h & _ & Gap);pose proof(w2n_lt h);lia).
apply(holds_local fr (memory s) (memory t));[|exact Held].
intros x X;apply(store_above s t (gas_addr(strlit "bo")off) e (bo+n2w off)%w (w2n bo+32) M (gas_address_eval s _ _ _ Bo));[rewrite frame_slot_offset by lia;lia|exact Run|pose proof(Own x X);lia].
Qed.
Lemma first_system_factory k n sh args b:into_first_system b ->into_first_system(DecCall n sh(block_factory_name k)args b).
Proof.
intros Next F s first bo fr M Own (Bo & Floor & Held) Way;inversion Way;subst;try discriminate.
lazymatch goal with Call:Qz7e.entry_call s _ _ ?pc ?ls ?rt,E:evaluate(?p,?en)=(Some(panSem.Return ?rv),?mid),W:caller_path _ _ _ b ?bound |- _=>
destruct(block_factory_frame k s mid _ _ _ _ _ _ fr M Call Floor ltac:(intros x X;pose proof(Own x X);lia) Held E)as(Floor' & Held');
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) Call ltac:(destruct k;reflexivity))as Allowed;
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (p,en) (proj1 M) Allowed _ _ E)as G;
apply(Next F bound first bo fr (mapped_preserved _ en _ _ E M) Own);[split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));now rewrite G|exact(conj Floor' Held')]|exact W]end.
Qed.
Lemma builder_keeps_prior:forall F(s t:state 64 F) bo fr,mapped s ->(forall a,cells fr a ->w2n a+8<=w2n bo+32) ->
funded_block_frame s bo(w2n bo+88)fr -> evaluate(setup_builder_call,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)fr.
Proof.
intros F s t bo fr M Own Live Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & _ & L & E & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(builder_framed_prior F (set_locals ls(dec_clock s)) mid bo (w2n bo+88) fr rv ltac:(intros x X;pose proof(Own x X);lia) M Live E).
Qed.
Theorem transaction_array_to_first:into_first_system receipt_alloc.
Proof.
repeat first[apply first_system_stops|apply(first_system_factory BlockAllocate)|apply(first_system_factory BlockList)|
apply first_system_seq;[reflexivity|first[apply factory_prior_store;cbn;lia|exact builder_keeps_prior|intros F s t bo fr M Own Live Run;rewrite evaluate_eqn in Run;injection Run as <-;exact Live]|]].
Qed.
Import Qz10d9 Qz516.
Definition array_to_beacon:=spine_route beacon_site_mark receipt_alloc.
Example array_to_beacon_checked:unique_route array_to_beacon beacon_site_mark receipt_alloc first_system_site /\
spine_check array_to_beacon beacon_site_mark beacon_site_mark receipt_alloc=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem first_system_transaction_array {F}(start first:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start first_system_site first ->lower<=clock first ->
exists bo array,FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\memaddrs first(bo+n2w 24)%w /\
gas_cell first bo 24=panSem.Word array /\w2n bo+88<=w2n array<=w2n heap_limit /\array=heap_next bo(n2w 88).
Proof.
intros M B U P At Cut;destruct array_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start first Route (proj1 M) At)as(pub & Pub & Path).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(route_reaches _ _ _ _ _ Path)as R.
pose proof(path_clock_bound _ _ _ _ R)as Time.
destruct(timed_transaction_array_publication start pub lower M B U P Pub ltac:(lia))
as(bo & arr & n & hp & _ & G & D & Slot & Gap & Fit & H & Hi & Exact).
set(fr:=word_points_to(bo+n2w 24)%w(panSem.Word arr)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n bo+32)by(intros a ->;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
assert(Ready:funded_block_frame pub bo(w2n bo+88)fr).
{ split;[exact G|split;[exists hp;split;[exact H|lia]|exact Slot]]. }
destruct(transaction_array_to_first F pub first bo fr Mp Own Ready (lexical_prefix _ _ _ _ _ pub first Route Scan (proj1 Mp) Path))as(Bo & Floor & Cell).
exists bo,arr;split;[exact Bo|split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mp);exact D|split;[exact Cell|split;[lia|exact Exact]]]].
Qed.
End Qz10df.

Module Qz10e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz2ff Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz3ad Qz39b.
Local Definition pending_publication(p:prog 64):=match p with
|Seq (Store _ (Var Local k)) _=>bool_decide(k=strlit "rcs")|_=>false end.
Local Example unique_publication_parent:sole_parent pending_publication receipt_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem pending_descriptor_publication input ctxt s0 k rows tx rc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start receipt_tail rows ->
has_word rows(strlit "txs")tx ->has_word rows(strlit "rcs")rc ->
exists bo,FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\memaddrs rows(bo+n2w 24)%w /\
gas_cell rows bo 24=Word tx /\w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_sole_parent _ _ _ _ _ unique_publication_parent (proj1 M) At eq_refl)as(u & Pub & Edge).
destruct(reached_array_publication_locals start u M Base Sites Pub)
as(bo & arr & w & top & (init & Seen & Heap) & A & _ & Bo & Dom & Slot & Gap & _).
destruct(output_record_permanent_floor start init output_init M Base eq_refl Seen)as(ptr & Hp & Low & _).
unfold heap_ptr_at in Heap;rewrite Heap in Hp;injection Hp as <-.
assert(C:code u=guest_table)by exact(path_code _ _ (proj1 M) _ _ Pub).
inversion Edge;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;discriminate Look.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
destruct(count_bytes_read u vs Args)as(n & N & ->).
destruct(entry_locals u _ _ _ _ _ _ _ _ _ C alloc_lookup_fields (ex_intro _ _ (conj Args(conj Look Tick))) Args)as(Sh & Ls).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return en z (array_bytes n) rv C ltac:(subst;reflexivity) E)
as(old & Hp & Space & Cap & -> & Mem & G)end.
unfold has_word in Tx;cbn[set_var set_locals locals]in Tx;rewrite FLOOKUP_UPDATE,A in Tx;injection Tx as <-.
exists bo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;split;[exact Bo|].
split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2(path_mapped _ _ _ _ M Pub));exact Dom|].
unfold gas_cell in *;cbn[set_var set_locals memory];rewrite Mem;auto.
Qed.
End Qz10e0.

Module Qz10e1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Qzdb Qz1c1 Qz65 Qz7f Qz2a6 Qz4c Qz4d Qz1 Qz195 Qzbe8 Qz1094 Qz1098 Qz3d Qz3b1 Qz63 Qz46.
Open Scope N_scope.
Local Opaque evaluate.
Definition output_descriptor_address off high:exp 64:=Op asm.Add
([gas_load(strlit "bo")off;Panop Mul[loc "index";panLang.Const(n2w 16)]]++(if high:bool then [panLang.Const(n2w 8)]else [])).
Definition output_descriptor_store off key high:prog 64:=Store(output_descriptor_address off high)
(RField(if high:bool then 1 else 0)(Var Local key)).





Lemma output_descriptor_address_eval {F}(s:state 64 F) bo arr idx off high:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=panSem.Word arr ->has_word s(strlit "index")idx ->
eval s(output_descriptor_address off high)=Some(ValWord(if high then (slice_address arr idx+n2w 8)%w else slice_address arr idx)).
Proof.
intros B D W I;pose proof(read_stored_scalar s (gas_addr(strlit "bo")off) _ _ (gas_address_eval _ _ _ _ B) D W)as R.
change(eval s(gas_load(strlit "bo")off)=Some(ValWord arr))in R.
unfold output_descriptor_address;remember(gas_load(strlit "bo")off)as e in *.
destruct high;cbn[List.app eval OPT_MMAP loc];rewrite R,I.
- change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(arr+(idx*n2w 16+n2w 0))%w)=Some(ValWord(arr+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Theorem execution_descriptor_stores {F}(s u t:state 64 F) bo arr idx off key ptr len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=panSem.Word arr ->has_word s(strlit "index")idx ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr idx ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
let dst:=slice_address arr idx in memory t dst=Word ptr /\memory t(dst+n2w 8)%w=Word len /\
forall a,a<>dst ->a<>(dst+n2w 8)%w ->memory t a=memory s a.
Proof.
intros B D W I Pair Sep First Second;cbn zeta.
assert(V:eval s(RField 0(Var Local key))=Some(ValWord ptr))by(cbn[eval];rewrite Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (output_descriptor_address_eval s bo arr idx off false B D W I) V First)as(_ & Ptr & Kept).
destruct(store_keeps_bindings _ _ _ _ First)as[L G].
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(now rewrite G).
assert(Du:memaddrs u(bo+n2w off)%w)by(now rewrite(proj1(evaluate_invariants _ _ _ _ First))).
assert(Wu:gas_cell u bo off=Word arr)by(unfold gas_cell;rewrite Kept by exact Sep;exact W).
assert(Iu:has_word u(strlit "index")idx)by(unfold has_word;rewrite L;exact I).
assert(Vu:eval u(RField 1(Var Local key))=Some(ValWord len))by(cbn[eval];rewrite L,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (output_descriptor_address_eval u bo arr idx off true Bu Du Wu Iu) Vu Second)as(_ & Len & Kept2).
assert(Ne:forall a:word 64,a<>(a+n2w 8)%w).
{ intros a E;apply(f_equal(fun x=>(x-a)%w))in E;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in E;discriminate. }
split;[rewrite Kept2 by apply Ne;exact Ptr|split;[exact Len|intros a X Y;exact(eq_trans(Kept2 a Y)(Kept a X))]].
Qed.
End Qz10e1.

Module Qz10e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz10e1 Qz106f Qzb33 Qzb8f Qz7fa Qz65 Qz1 Qz1c1 Qzdb Qz39b.
Open Scope N_scope.
Local Opaque evaluate.
Theorem append_execution_descriptor {F}(s u t:state 64 F) bo arr h i off key ptr len frame:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=Word arr ->has_word s(strlit "index")(n2w i) ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr(n2w i) ->
w2n arr+16*(i+1)<=w2n h ->indexed_value_range h ptr len ->len<>n2w 0 ->
indexed_descriptor_values s arr h i ->holds frame(memory s) ->
disjoint_cells(cells frame)(fun a=>a=(arr+n2w(16*i))%w \/a=tx_length_cell arr i) ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
indexed_descriptor_values t arr h(i+1) /\holds frame(memory t).
Proof.
intros Bo D W Ix Value Away Room Range Nonzero Prefix Frame Sep First Second.
destruct(execution_descriptor_stores s u t bo arr (n2w i) off key ptr len Bo D W Ix Value Away First Second)
as(Ptr & Len & Other).
destruct(descriptor_offset arr i 8)as[Low High];rewrite N.mul_comm in Low,High.
rewrite Low in Ptr;rewrite High in Len;rewrite High,Low in Other.
split.
- exact(descriptor_prefix_append s t arr h i ptr len Room Prefix Range Nonzero Ptr Len Other).
- eapply(heap_frame frame _ (memory s)(memory t));[|exact Sep|exact Frame].
intros a Out;apply Other;tauto.
Qed.
End Qz10e2.

Module Qz10e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz10e1 Qz106f Qzb33 Qzb8f Qz7fa Qz65 Qz1 Qz1c1 Qzdb Qz39b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz10e2 Qz46.
Lemma prefix_cell_range arr h n a:cells(descriptor_prefix_assertion arr h n)a ->
w2n arr+16*n<=w2n h ->w2n arr<=w2n a /\w2n a+8<=w2n arr+16*n.
Proof.
intros (j & J & [->| ->]) Fit.
- rewrite(frame_slot_offset arr (16*j))by(pose proof(w2n_lt h);lia);lia.
- unfold tx_length_cell;rewrite(frame_slot_offset arr (16*j+8))by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma store_disjoint_prefix src other h i k:
w2n src+16*(i+1)<=w2n h ->w2n other+16*k<=w2n h ->
(w2n src+16*(i+1)<=w2n other \/w2n other+16*k<=w2n src) ->
disjoint_cells(cells(descriptor_prefix_assertion other h k))(fun a=>a=(src+n2w(16*i))%w \/a=tx_length_cell src i).
Proof.
intros Fit Other Order a Cell Write;pose proof(prefix_cell_range _ _ _ _ Cell Other)as Old.
assert(New:cells(descriptor_prefix_assertion src h(i+1))a)by(exists i;split;[lia|exact Write]).
pose proof(prefix_cell_range _ _ _ _ New Fit);lia.
Qed.
Theorem append_with_companion_array {F}(s u t:state 64 F) bo arr other mark i k off key ptr len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=Word arr ->has_word s(strlit "index")(n2w i) ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr(n2w i) ->
w2n arr+16*(i+1)<=w2n mark ->w2n other+16*k<=w2n mark ->
(w2n arr+16*(i+1)<=w2n other \/w2n other+16*k<=w2n arr) ->
indexed_value_range mark ptr len ->len<>n2w 0 ->
indexed_descriptor_values s arr mark i ->indexed_descriptor_values s other mark k ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
indexed_descriptor_values t arr mark(i+1) /\indexed_descriptor_values t other mark k.
Proof.
intros Bo Slot Array Ix Value Away Fit Room Order Range Nz Prefix Other First Second.
exact(append_execution_descriptor s u t bo arr mark i off key ptr len (descriptor_prefix_assertion other mark k)
Bo Slot Array Ix Value Away Fit Range Nz Prefix Other (store_disjoint_prefix arr other mark i k Fit Room Order) First Second).
Qed.
End Qz10e3.

Module Qz10e4.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import Qz5fb Qz10ac Qz10b2 Qzbe7 Qzb33 Qzb8a Qz17 Qz162 Qz72 Qz436 Qz400 Qz46 Qz4b Qz5f Qz3.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Lemma descriptor_length (n:N):1<=n<=heapEnd ->
w2n(n2w n:word 64)=n /\(n2w n:word 64)<>n2w 0.
Proof.
intros Range;assert(Hi:heapEnd<dimword 64)by(vm_compute;reflexivity).
assert(E:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;lia).
split;[exact E|intro Z;apply(f_equal w2n)in Z;rewrite E in Z;change(n=0)in Z;lia].
Qed.
Theorem returned_transaction_descriptor {F}(s t:state 64 F) hp fp sp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sponge_frontier<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n heap_limit ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\indexed_value_range mark ptr len /\len<>n2w 0.
Proof.
intros M A O Low Room Cap Run;destruct(wrapper_encoding_result s t hp fp sp ret M A O Run)as[Result _].
assert(Floor:256<=w2n hp)by(change(w2n sponge_frontier)with 2701132496 in Low;lia).
destruct(Result Floor)as(ptr & n & Bound & Size & ->);destruct(descriptor_length n Size)as[E Nz].
exists ptr,(n2w n);split;[reflexivity|split;[apply heap_buffer_indexed_value;lia|exact Nz]].
Qed.
Theorem returned_receipt_descriptor {F}(s t:state 64 F) hp st pad front mark ret:
mapped s ->heap_ptr_at s hp ->keccak_scratch_layout s st pad front ->
w2n sponge_frontier<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n heap_limit ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\indexed_value_range mark ptr len /\len<>n2w 0.
Proof.
intros M H S Low Room Cap Run;destruct(encoded_receipt_result s t hp st pad front ret M H ltac:(lia) S Run)as[Result _].
assert(Floor:64<=w2n hp)by(change(w2n sponge_frontier)with 2701132496 in Low;lia).
destruct(Result eq_refl eq_refl Floor)as(ptr & n & Dest & Size & ->);destruct(descriptor_length n Size)as[E Nz].
assert(P:w2n hp<=w2n ptr<=w2n hp+1).
{ destruct Dest as[->| ->];[lia|rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia]. }
exists ptr,(n2w n);split;[reflexivity|split;[apply heap_buffer_indexed_value;lia|exact Nz]].
Qed.
End Qz10e4.

Module Qz10e5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz7e Qze6 Qz3e.
Import extra.
Import Qz191 Qz7e.
Local Opaque evaluate.
Lemma returning_pair_store_site {F} k sh f args p q tail (s t:state 64 F)ret vs pc ls rt val z mid after:
let binding:=DecCall k sh f args (Seq p(Seq q tail)) in let bound:=set_var k val(set_locals(locals s)z)in
evaluate(binding,s)=(Some(panSem.Return ret),t) ->OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
evaluate(p,bound)=(None,mid) ->evaluate(q,mid)=(None,after) ->reached binding s tail after.
Proof.
intros binding bound Run A L Body First Second.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root binding s) Run)
as(vals & pc' & ls' & rt' & val' & z' & last & A' & L' & _ & Body' & At & _).
rewrite A in A';injection A' as <-;rewrite L in L';injection L' as <- <- <-;rewrite Body in Body';injection Body' as <- <-.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
Qed.
End Qz10e5.

Module Qz10e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz10e1 Qz106f Qzb33 Qzb8f Qz7fa Qz65 Qz1 Qz1c1 Qzdb Qz39b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz10e3 Qz10e2 Qz10e4 Qzbe7 Qz3ad Qzbe8 Qz7e Qz17 Qz5 Qz1a2 Qz2a0 Qz63 Qz10d6 Qz46 Qz5f Qz4b Qz162 Qz436 Qz22 Qz3.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import Qz10e5.
Import Qz4d.
Theorem transaction_encoding_appends_at_site {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
gas_cell s bo 24=Word tx ->has_word s(strlit "index")(n2w i) ->
w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n heap_limit ->
output_descriptor_prefixes s tx rc mark i ->evaluate(from_encoding,s)=(Some(panSem.Return ret),t) ->
exists (v finish:state 64 F),reached from_encoding s descriptor_tail v /\has_word v(strlit "index")(n2w i) /\evaluate(descriptor_tail,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish /\
indexed_descriptor_values v tx mark(i+1) /\indexed_descriptor_values v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Room Cap [Tx Rc] Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & finish & Args & Look & Wrap & End & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_transaction")=Some([(strlit "tx",One)],(function_body guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(returned_transaction_descriptor en z hp fp sp mark val M A O Front Room Cap Wrap)as(ptr & len & -> & Range & Nz).
set(u:=set_var(strlit "enc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in *.
destruct(proj2(wrapper_encoding_result en z hp fp sp _ M A O Wrap))as(next & P & Ord & Grow & Keep).
assert(Old:forall arr,w2n arr+16*i<=w2n hp ->indexed_descriptor_values s arr mark i ->indexed_descriptor_values u arr mark i).
{ intros arr Bound H;apply(holds_local(descriptor_prefix_assertion arr mark i)(memory s)(memory u));[|exact H].
intros a Cell;apply Keep;pose proof(prefix_cell_range arr mark i a Cell ltac:(lia));lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(encoding_keeps_block_pointer en z _ (proj1 M) Wrap);exact Bo).
assert(SlotU:gas_cell u bo 24=Word tx).
{ unfold gas_cell;change(memory z(bo+n2w 24)%w=Word tx);rewrite Keep;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Du:memaddrs u(bo+n2w 24)%w)by(change(memaddrs z(bo+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (descriptor_write false) _ u finish ret eq_refl End)as(mid & First & Rest).
destruct(returning_sequence (descriptor_write true) _ mid finish ret eq_refl Rest)as(v & Second & Tail).
assert(Away:(bo+n2w 24)%w<>slice_address tx(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(descriptor_offset tx i 8)),!frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply returning_pair_store_site;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Second)),(proj1(store_keeps_bindings _ _ _ _ First));exact Iu|].
split;[exact Tail|split;[reflexivity|]].
exact(append_with_companion_array u mid v bo tx rc mark i i 24 (strlit "enc") ptr len BoU Du SlotU Iu Enc Away ltac:(lia) ltac:(lia) (or_introl Order) Range Nz (Old tx ltac:(lia) Tx) (Old rc Fit Rc) First Second).
Qed.
End Qz10e6.

Module Qz10e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz10e1 Qz106f Qzb33 Qzb8f Qz7fa Qz65 Qz1 Qz1c1 Qzdb Qz39b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz10e3 Qz10e2 Qz10e4 Qzbe7 Qz3ad Qzbe8 Qz7e Qz17 Qz5 Qz1a2 Qz2a0 Qz63 Qz10d6 Qz46 Qz5f Qz4b Qz162 Qz436 Qz22 Qz3.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import Qz10e5.
Import Qz10e6 Qz399 Qz2ff Qz1a3 Qz19d.
Theorem process_transaction_first_append {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
gas_cell s bo 24=Word tx ->has_word s(strlit "index")(n2w i) ->
w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n mark<=w2n heap_limit ->
(forall enc next,reached tx_body s from_encoding enc ->heap_ptr_at enc next ->w2n next+17<=w2n mark) ->
output_descriptor_prefixes s tx rc mark i ->evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists (v finish:state 64 F),reached tx_body s descriptor_tail v /\has_word v(strlit "index")(n2w i) /\evaluate(descriptor_tail,v)=(Some(panSem.Return ret),finish) /\
memory t=memory finish /\indexed_descriptor_values v tx mark(i+1) /\indexed_descriptor_values v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Cap Room [T R] Run.
destruct(transaction_encoding_frame s t ret M Run)as(enc & Site & Whole & Loc & Gb & Old).
assert(Cell:w2n(bo+n2w 24)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
destruct(Old _ hp fp sp A O Cell)as(next & P & Ord & Grow & Same).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(DomE:memaddrs enc(bo+n2w 24)%w)by(rewrite(proj2 Me),<-(proj2 M);exact Dom).
assert(SlotE:gas_cell enc bo 24=Word tx)by(unfold gas_cell;rewrite Same;exact Slot).
assert(IndexE:has_word enc(strlit "index")(n2w i))by(unfold has_word;rewrite Loc;exact Index).
assert(Keep:forall arr,w2n arr+16*i<=w2n hp -> indexed_descriptor_values s arr mark i ->indexed_descriptor_values enc arr mark i).
{ intros arr Span Init;apply(holds_local(descriptor_prefix_assertion arr mark i)(memory s)(memory enc));[|exact Init].
intros a Owned;pose proof(prefix_cell_range arr mark i a Owned ltac:(specialize(Room enc next Site (proj1 P));lia)).
destruct(Old a hp fp sp A O ltac:(lia))as(_ & _ & _ & _ & Ecell);exact Ecell. }
destruct(transaction_encoding_appends_at_site enc t ret bo tx rc mark next fp sp i Me P Ord (eq_trans Gb Bo) DomE SlotE IndexE BoLow Order ltac:(lia) ltac:(lia) (Room enc next Site (proj1 P)) Cap (conj(Keep tx ltac:(lia) T)(Keep rc Fit R)) Whole)
as(v & finish & At & IndexV & Tail & End & Pair).
exists v,finish;exact(conj(reached_trans _ _ _ _ _ _ Site At)(conj IndexV(conj Tail(conj End Pair)))).
Qed.
End Qz10e7.

Module Qz10e8.
Import Qz194.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz10e1 Qz106f Qzb33 Qzb8f Qz7fa Qz65 Qz1 Qz1c1 Qzdb Qz39b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz10e3 Qz10e2 Qz10e4 Qzbe7 Qz3ad Qzbe8 Qz7e Qz17 Qz5 Qz1a2 Qz2a0 Qz63 Qz10d6 Qz46 Qz5f Qz4b Qz162 Qz436 Qz22 Qz3.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import Qz10b2 Qz400 ProtectedGlobal Qz2a5 Qz19b Qz191.
Definition receipt_encoding_binding:=match find_binding(strlit "rc")message_continuation with Some p=>p|_=>Skip end.
Definition receipt_encoding_suffix:=match receipt_encoding_binding with DecCall _ _ _ _ (Seq _ (Seq _ tl))=>tl|_=>Skip end.
Local Lemma receipt_keeps_bo {F}:@global_frame (strlit "bo") F (function_body guestFn_encode_receipt).
Proof. apply(full_globals_sound _ _ (preserves_key_sound _ 16));vm_compute;reflexivity. Qed.
Import Qz10e5.
Theorem receipt_encoding_appends_at_site {F}(s t:state 64 F)ret bo tx rc mark hp st pad front i:
mapped s ->heap_ptr_at s hp ->keccak_scratch_layout s st pad front ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 32)%w ->
gas_cell s bo 32=Word rc ->has_word s(strlit "index")(n2w i) ->
w2n front<=w2n bo ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*(i+1)<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n heap_limit ->
indexed_descriptor_values s tx mark(i+1) ->indexed_descriptor_values s rc mark i ->
evaluate(receipt_encoding_binding,s)=(Some(panSem.Return ret),t) ->
exists(v finish:state 64 F),reached receipt_encoding_binding s receipt_encoding_suffix v /\evaluate(receipt_encoding_suffix,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish /\
output_descriptor_prefixes v tx rc mark(i+1).
Proof.
intros M A O Bo Dom Slot Index Floor BoLow Order Fit Front Room Cap Tx Rc Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & finish & Args & Look & Wrap & End & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(returned_receipt_descriptor en z hp st pad front mark val M A O Front Room Cap Wrap)as(ptr & len & -> & Range & Nz).
set(u:=set_var(strlit "rc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in *.
pose proof(encoded_receipt_frame en z hp st pad front _ M A ltac:(lia) O Wrap)as Keep.
assert(Old:forall arr k,w2n front<=w2n arr ->w2n arr+16*k<=w2n hp ->indexed_descriptor_values s arr mark k ->indexed_descriptor_values u arr mark k).
{ intros arr k Low Bound H;apply(holds_local(descriptor_prefix_assertion arr mark k)(memory s)(memory u));[|exact H].
intros a Cell;pose proof(prefix_cell_range arr mark k a Cell ltac:(lia));apply Keep;lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(receipt_keeps_bo en z _ (proj1 M) Wrap);exact Bo).
assert(SlotU:gas_cell u bo 32=Word rc).
{ unfold gas_cell;change(memory z(bo+n2w 32)%w=Word rc);rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Du:memaddrs u(bo+n2w 32)%w)by(change(memaddrs z(bo+n2w 32)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "rc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (output_descriptor_store 32(strlit "rc")false) _ u finish ret eq_refl End)as(mid & First & Rest).
destruct(returning_sequence (output_descriptor_store 32(strlit "rc")true) _ mid finish ret eq_refl Rest)as(v & Second & Tail).
assert(Away:(bo+n2w 32)%w<>slice_address rc(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(descriptor_offset rc i 8)),!frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply returning_pair_store_site;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[exact Tail|split;[reflexivity|]].
destruct(append_with_companion_array u mid v bo rc tx mark i (i+1) 32 (strlit "rc") ptr len BoU Du SlotU Iu Enc Away ltac:(lia) ltac:(lia) (or_intror Order) Range Nz (Old rc i ltac:(lia) ltac:(lia) Rc) (Old tx (i+1) ltac:(lia) ltac:(lia) Tx) First Second)as(R & T);exact(conj T R).
Qed.
End Qz10e8.

Module Qz10e9.
Import Qz194.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz10e1 Qz106f Qzb33 Qzb8f Qz7fa Qz65 Qz1 Qz1c1 Qzdb Qz39b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz10e3 Qz10e2 Qz10e4 Qzbe7 Qz3ad Qzbe8 Qz7e Qz17 Qz5 Qz1a2 Qz2a0 Qz63 Qz10d6 Qz46 Qz5f Qz4b Qz162 Qz436 Qz22 Qz3.
Import panLang.
Import panProps.
Import Ast.
Import Qz10e8 Qz191 Qzc7e Qz321 Qz51.
Example receipt_after_transaction_stores:
prefix_target(bind_key(strlit "rc"))[strlit "index"]descriptor_tail=Some receipt_encoding_binding.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_receipt_after_transaction {F}(s t:state 64 F)ret:
evaluate(descriptor_tail,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path(bind_key(strlit "rc"))receipt_encoding_binding u descriptor_tail s /\
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index") /\
evaluate(receipt_encoding_binding,u)=(Some(panSem.Return ret),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros Run;destruct(checked_prefix_path _ _ _ _ receipt_after_transaction_stores descriptor_tail s s t ret (reached_root _ _) Run)
as(u & last & Cut & At & Slots & End).
destruct(caller_path_exit_memory _ _ _ _ _ Cut _ _ End)as(finish & Body & Mg);rewrite Run in Body;injection Body as <-.
exists u,last;split;[exact Cut|split;[apply Slots;auto with datatypes|split;[exact End|]]].
split;[exact(eq_sym(f_equal fst Mg))|exact(eq_sym(f_equal snd Mg))].
Qed.
End Qz10e9.

Module Qz10ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz10e1 Qz106f Qzb33 Qzb8f Qz7fa Qz65 Qz1 Qz1c1 Qzdb Qz39b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz10e3 Qz10e2 Qz10e4 Qzbe7 Qz3ad Qzbe8 Qz7e Qz17 Qz5 Qz1a2 Qz2a0 Qz63 Qz10d6 Qz46 Qz5f Qz4b Qz162 Qz436 Qz22 Qz3.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import Qz10e5.
Import Qz10e6 Qz399 Qz2ff Qz1a3 Qz19d.
Import Qz10e7 Qz10e9 Qz10e8 Qz191 Qzc7e Qz10c6 Qz31f Qz100d Qz400.
Definition process_output_layout {F}(s:state 64 F) tx rc (mark:word 64) i:=exists bo hp fp sp,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\
memaddrs s(bo+n2w 24)%w /\gas_cell s bo 24=Word tx /\w2n bo+88<=w2n tx /\
w2n tx+16*(i+1)<=w2n rc /\w2n rc+16*i<=w2n hp /\w2n sponge_frontier<=w2n hp /\w2n mark<=w2n heap_limit /\
(forall enc next,reached tx_body s from_encoding enc ->heap_ptr_at enc next ->w2n next+17<=w2n mark) /\
(forall u,reached tx_body s receipt_encoding_binding u ->exists heap st pad front,
heap_ptr_at u heap /\keccak_scratch_layout u st pad front /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 32)%w /\gas_cell u bo 32=Word rc /\w2n front<=w2n bo /\w2n rc+16*(i+1)<=w2n heap /\
w2n sponge_frontier<=w2n heap /\w2n heap+9<=w2n mark).
Definition process_output_preservation {F}(s:state 64 F) tx rc mark i:=
(forall v u,reached tx_body s descriptor_tail v ->caller_path(bind_key(strlit "rc"))receipt_encoding_binding u descriptor_tail v ->
indexed_descriptor_values v tx mark(i+1) ->indexed_descriptor_values v rc mark i ->
indexed_descriptor_values u tx mark(i+1) /\indexed_descriptor_values u rc mark i) /\
(forall v finish ret,reached tx_body s receipt_encoding_suffix v ->
evaluate(receipt_encoding_suffix,v)=(Some(panSem.Return ret),finish) ->
output_descriptor_prefixes v tx rc mark(i+1) ->output_descriptor_prefixes finish tx rc mark(i+1)).
Theorem process_transaction_appends_outputs {F}(s t:state 64 F)ret tx rc mark i:
mapped s ->has_word s(strlit "index")(n2w i) ->process_output_layout s tx rc mark i ->
process_output_preservation s tx rc mark i ->output_descriptor_prefixes s tx rc mark i ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->output_descriptor_prefixes t tx rc mark(i+1).
Proof.
intros M Index (bo & hp & fp & sp & A & O & Bo & Dom & Slot & BL & Order & Fit & Front & Cap & Room & Layout) [Middle Suffix] Initial Run.
destruct(process_transaction_first_append s t ret bo tx rc mark hp fp sp i M A O Bo Dom Slot Index BL Order Fit Front Cap Room Initial Run)
as(v & end1 & At & Iv & Tail & Mt & Tx & Rc).
destruct(returning_receipt_after_transaction v end1 ret Tail)as(u & last & Cut & Lu & Receipt & Ml & _).
assert(AtU:reached tx_body s receipt_encoding_binding u)by(eapply reached_trans;[exact At|apply lreach_reached;exact(caller_path_lexical _ _ _ _ _ Cut)]).
destruct(Layout u AtU)as(heap & st & pad & front & H & Scr & Bu & Du & SlotU & Floor & FitU & FrontU & RoomU).
destruct(Middle v u At Cut Tx Rc)as(Tu & Ru).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold has_word;rewrite Lu;exact Iv).
destruct(receipt_encoding_appends_at_site u last ret bo tx rc mark heap st pad front i (path_mapped _ _ _ _ M AtU) H Scr Bu Du SlotU Iu Floor BL Order FitU FrontU RoomU Cap Tu Ru Receipt)
as(w & finish & Step & End & Mw & Pair).
pose proof(Suffix w finish ret (reached_trans _ _ _ _ _ _ AtU Step) End Pair)as Kept.
unfold output_descriptor_prefixes,indexed_descriptor_values in *;rewrite Mt,<-Ml,Mw;exact Kept.
Qed.
End Qz10ea.

Module Qz10eb.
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
Import Qz74c Qz1a2 Qz400 Qz5dc.
Import Qz78e Qz9cc.
Import Qz9cd Qz29d Qzfd7 Qz99b Qz46b Qz634 Qz5f9 Qz5da Qz40a Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz2f5 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431.
Local Opaque guestAst guest_table message_wrapper.
(* The block output record is allocated above the permanent sponge, so every observer of the
   block record sees sponge_frontier<=bo as well as bo+88<=heap_ptr. *)

Import Qzfdc Qz436 Qz435 Qz400 Qz1a3.
Theorem output_descendant_sponge {F}(s u v:state 64 F) p q:mapped s ->base_addr s=n2w sourceBase ->
alloc_output_mark p=true ->reached Qz1d.entry_call s p u ->reached p u q v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path Child;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(first & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_output_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_output_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_output_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge q v (Qz1a3.reached_trans _ _ _ _ _ _ T3 Child)).
Qed.
End Qz10eb.

Module Qz10ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz3ad Qz39b.
Import Qz1c7 Qz1a2 Qzc7d.
Import Qzc7c Qz5f Qzc7b Qz10ea Qz10e8 Qz34b Qz5da Qz5db Qz5f9 Qz10eb Qz634 Qz40a Qz99b Qz400 Qz2ff.
Local Definition processor_heap_site(p:prog 64):=process_body_mark p || match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rc" /\f=strlit "encode_receipt")|_=>false end.
Local Example outside_heap_writers:forallb(excluded_entry processor_heap_site Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_after_output:
forallb(cut_entry alloc_output_mark process_body_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark process_body_mark before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark process_body_mark before_block_output tx_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_processor_geometry input ctxt s0 k rows en top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
(exists hp fp sp,arena_pointers en hp fp sp /\ordered_arenas hp fp sp /\w2n top<=w2n hp) /\
forall u,reached tx_body en receipt_encoding_binding u ->exists hp,heap_ptr_at u hp /\w2n top<=w2n hp<=w2n heap_limit /\
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros D start Sites Rows Within Top Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Rows Within)as At.
assert(Floor:allocated_through(w2n top)(globals rows))by(exists top;split;[exact Top|lia]).
assert(Heap:forall p u,reached receipt_tail rows p u ->processor_heap_site p=true ->
exists hp,heap_ptr_at u hp /\w2n top<=w2n hp<=w2n heap_limit).
{ intros p u Site Mark;exact(observed_output_floor processor_heap_site receipt_tail rows u p (w2n top) outside_heap_writers
(path_code _ _ (proj1 M) _ _ Rows) ltac:(pose proof receipt_array_cuts;tauto) Floor Site Mark). }
split.
- destruct(transaction_entry_arenas start en M Base Sites At)as(hp & fp & sp & Ptr & Ord).
destruct(Heap _ _ Within eq_refl)as(h & H & Low & _).
pose proof(proj1 Ptr)as P;change(heap_ptr_at en hp)in P;unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
exists hp,fp,sp;auto.
- intros u Visit;destruct(Heap _ _(reached_trans _ _ _ _ _ _ Within Visit)eq_refl)as(hp & H & B).
exists hp;split;[exact H|split;[exact B|]].
destruct body_after_output as(Closed & Root & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & s & Mark & Seen & Path).
exact(output_descendant_sponge start s u p receipt_encoding_binding M Base Mark Seen (reached_trans _ _ _ _ _ _ Path Visit)).
Qed.
End Qz10ec.

Module Qz10ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz3ad Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Theorem descriptor_publication_before_processor input ctxt s0 k rows en tx rc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start receipt_tail rows ->
has_word rows(strlit "txs")tx ->has_word rows(strlit "rcs")rc ->reached receipt_tail rows tx_body en ->
exists bo published,reached receipt_tail rows after_receipt_array published /\reached after_receipt_array published tx_body en /\
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) /\memaddrs published(bo+n2w 24)%w /\
memaddrs published(bo+n2w 32)%w /\gas_cell published bo 24=Word tx /\gas_cell published bo 32=Word rc /\
w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc To.
destruct(pending_descriptor_publication input ctxt s0 k rows tx rc D Sites At Tx Rc)as(bo & Bo & Dom & Slot & Front & Gap).
pose proof receipt_array_cuts as(_ & _ & _ & _ & _ & _ & _ & Shape).
rewrite Shape in To.
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(q & t & Edge & Way)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Put)].
{ destruct(reach_first _ _ _ _ Way)as[(Bad & _)|(p & u & E & _)];[discriminate Bad|inversion E]. }
destruct(stored_word rows t _ (Var Local(strlit "rcs")) _ rc (gas_address_eval rows _ _ 32 Bo) Rc Put)as(Address & Written & Other).
assert(Diff:(bo+n2w 24)%w<>(bo+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt tx);lia);lia).
destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
exists bo,t;split;[rewrite Shape;eapply reached_child;[apply reached_root|exact Edge]|].
split;[exact Way|rewrite G;split;[exact Bo|]].
rewrite(proj1(evaluate_invariants _ _ _ _ Put));split;[exact Dom|split;[exact Address|]].
unfold gas_cell in *;rewrite Other by exact Diff;auto.
Qed.
End Qz10ed.

Module Qz10ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz10ea Qz10e8 Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Definition published_slots_survive {F}(rows en:state 64 F) tx rc :=
forall bo published,reached receipt_tail rows after_receipt_array published ->reached after_receipt_array published tx_body en ->
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) ->
gas_cell published bo 24=Word tx ->gas_cell published bo 32=Word rc ->
gas_cell en bo 24=Word tx /\forall u,reached tx_body en receipt_encoding_binding u ->gas_cell u bo 32=Word rc.
Definition reached_encoder_room {F}(en:state 64 F)(mark:word 64):=
(forall u hp,reached tx_body en from_encoding u ->heap_ptr_at u hp ->w2n hp+17<=w2n mark) /\
(forall u hp,reached tx_body en receipt_encoding_binding u ->heap_ptr_at u hp ->w2n hp+9<=w2n mark).
Theorem process_layout_from_slot_frames input ctxt s0 k rows en caller site tx rc mark top n i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->lreach receipt_tail rows site caller ->
has_word caller(strlit "txs")tx ->has_word caller(strlit "rcs")rc ->i<n ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->heap_ptr_at rows top ->
w2n top<=w2n mark<=w2n heap_limit ->published_slots_survive rows en tx rc ->reached_encoder_room en mark ->
process_output_layout en tx rc mark i.
Proof.
intros D start Sites Rows Within Path Tx Rc I Gap End Top Cap Survive [TxRoom RcRoom].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Loc:forall k,In k[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)k=FLOOKUP(locals rows)k).
{ intros k0 A;apply(lreach_lkeep k0 receipt_tail rows site caller);[|exact Path].
exact(proj1(forallb_forall _ _)Qz10bd.receipt_tail_slots k0 A). }
unfold has_word in Tx,Rc;rewrite Loc in Tx,Rc by(cbn;auto).
destruct(descriptor_publication_before_processor input ctxt s0 k rows en tx rc D Sites Rows Tx Rc Within)
as(bo & pub & Edge & To & Bo & D24 & D32 & T24 & T32 & Front & Left).
destruct(initialized_processor_geometry input ctxt s0 k rows en top D Sites Rows Within Top ltac:(lia))
as((hp & fp & sp & P & O & High) & Geom).
specialize(Survive bo pub Edge To Bo T24 T32)as(T & R).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Rows Edge))as C.
assert(Globals:forall p z,reached after_receipt_array pub p z ->FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo)).
{ intros p z At;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers after_receipt_array=true)At));exact Bo. }
assert(Domain:forall p z,reached after_receipt_array pub p z ->memaddrs z=memaddrs pub).
{ intros p z At;pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rows Edge))as Mp.
rewrite(proj2(path_mapped _ _ _ _ Mp At));exact(eq_sym(proj2 Mp)). }
exists bo,hp,fp,sp;split;[exact P|split;[exact O|split;[exact(Globals _ _ To)|]]].
rewrite(Domain _ _ To);split;[exact D24|split;[exact T|split;[exact Left|]]].
split;[lia|split;[lia|split;[lia|split;[lia|split;[exact TxRoom|]]]]].
intros u Visit;destruct(Geom u Visit)as(h & H & B & Layout).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as A.
exists h,sponge_state_address,sponge_pad_address,sponge_frontier.
rewrite(Domain _ _ A);split;[exact H|split;[exact Layout|split;[exact(Globals _ _ A)|split;[exact D32|]]]].
split;[exact(R _ Visit)|split;[exact Front|split;[lia|split;[lia|exact(RcRoom _ _ Visit H)]]]].
Qed.
End Qz10ee.

Module Qz10ef.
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
Import Qz437 Qzdb Qz1 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz2ff Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz2c8 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd27.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5d Qz50.
Import Qz9ec.
Import Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.

Import Qzd63 Qzd5e Qzd5c Qzc2f Qzd6c Qzc30 Qz9cc Qz6b1 Qzd62 Qzce4 Qzce6 Qzce5 Qz865 Qz869 Qz60f Qze49 Qzefd Qz67b Qz9f7.
Import Qzd24 Qzcd3 Qzd25 Qzd26 Qzd28 Qz10d9 Qz10df Qzcd1 Qz196 Qz10c0 Qz10dc Qz10de Qzc7e Qzc82 Qz46 Qz39b Qz40a Qzc7d Qz1a2 Qz19d Qz191 Qz7f Qz4be Qz4bf Qz511 Qz248 Qz63 Qz162.
Import Qz159.

Import Qz10ee Qz10e8 Qz3ad Qzc77 Qz31b Qz317 Qz431.
Definition encoder_suffix (p:prog 64):=p=from_encoding \/ p=receipt_encoding_binding.
Theorem encoder_return_heap_floor {F}(s t:state 64 F)p hp ret:
encoder_suffix p ->code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n hp)(globals t).
Proof.
intros [->| ->] C H Cap Run;
lazymatch type of Run with evaluate(?q,_)=_=>refine(returning_marked_heap_floor q s t (w2n hp) ret C eq_refl eq_refl eq_refl _ Run)end.
all:exists hp;split;[exact H|lia].
Qed.
End Qz10ef.

Module Qz10f0.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7e Qz191 Qz4bf Qz46c Qz2f4 Qz5 Qz3 Qz391 Qz431.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem binding_spine_unique {F} p (s u v:state 64 F) goal:checked_binding_spine p=true ->code s=guest_table ->mark goal=true ->
reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply caller_mark_unique;[exact(binding_spine_path p Q s u goal C A Mark)|exact(binding_spine_path p Q s v goal C B Mark)].
Qed.
End Spine.
End Qz10f0.

Module Qz10f1.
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
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz46c.
Import Qz4be Qz1a3.
Fixpoint route_root_checks (ds:list lexical_edge)(mark:prog 64->bool)(root:prog 64):bool:=match ds with
|[]=>true
|_::rest=>let tag:=path_mark rest mark in
negb(tag root) && excludes_site(disallowed_parent tag(immediate_mark tag))(fun _=>true)root && route_root_checks rest mark root end.
Theorem recover_relative_route {F} ds mark body goal root(start entry last:state 64 F):
unique_route ds mark body goal ->route_root_checks ds mark root=true ->code start=guest_table ->
reached Qz1d.entry_call start root entry ->reached root entry goal last ->
exists s,reached root entry body s /\follows_route ds body s goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p U Checks C Base Reach.
- destruct U as[-> _];exists last;split;[exact Reach|split;reflexivity].
- cbn[unique_route]in U;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct U as[((Decl & Parents) & Only & _ & _) Tail].
cbn[route_root_checks]in Checks;apply andb_true_iff in Checks as[Q More];apply andb_true_iff in Q as[Off OK];apply Bool.negb_true_iff in Off.
destruct(IH b Tail More C Base Reach)as(u & At & Steps).
destruct(reached_incoming _ _ _ Decl Parents root entry u b (path_code _ _ C _ _ Base) OK Off At (unique_mark _ _ _ _ Tail))
as(a & s & V & Step & [Marked|(f & args & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected (immediate_mark(path_mark rest mark)) _ _ _ _ C (reached_trans _ _ _ _ _ _ Base V) Marked)as In;rewrite Only in In;destruct In as[<-|[]].
exists s;split;[exact V|exists b,u;auto].
Qed.
End Qz10f1.

Module Qz10f2.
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
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ad Qzbe7.
Definition transaction_encoding_mark(p:prog 64):=match p with DecCall k _ f _ (Seq(Store _ (RField 0(Var Local n))) _)=>bool_decide(k=strlit "enc") && bool_decide(f=strlit "encode_transaction") && bool_decide(n=strlit "enc")|_=>false end.
End Qz10f2.

Module Qz10f3.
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
Import Qz437 Qzdb Qz1 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz2ff Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz2c8 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd27.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5d Qz50.
Import Qz9ec.
Import Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.

Import Qzd63 Qzd5e Qzd5c Qzc2f Qzd6c Qzc30 Qz9cc Qz6b1 Qzd62 Qzce4 Qzce6 Qzce5 Qz865 Qz869 Qz60f Qze49 Qzefd Qz67b Qz9f7.
Import Qzd24 Qzcd3 Qzd25 Qzd26 Qzd28 Qz10d9 Qz10df Qzcd1 Qz196 Qz10c0 Qz10dc Qz10de Qzc7e Qzc82 Qz46 Qz39b Qz40a Qzc7d Qz1a2 Qz19d Qz191 Qz7f Qz4be Qz4bf Qz511 Qz248 Qz63 Qz162.
Import Qz159.

Import Qz10ee Qz10e8 Qz3ad Qzc77 Qz31b Qz317 Qz431.

Import Qz10ef Qz10f0 Qzfe2 Qze68 Qz4da Qz10f1 Qz10f2 Qz321.
Definition receipt_call_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rc") &&bool_decide(f=strlit "encode_receipt")
|_=>false end.
Definition encoder_mark(tx:bool):prog 64->bool:=if tx then transaction_encoding_mark else receipt_call_mark.
Definition encoder_site(tx:bool):=if tx then from_encoding else receipt_encoding_binding.
Example encoder_spines:forall tx,let mark:=encoder_mark tx in let site:=encoder_site tx in
forallb(excluded_entry mark outside_transaction_entry)(functions guestAst)=true /\
checked_binding_spine mark outside_transaction_entry tx_body=true /\mark site=true /\
prefix_target mark [] tx_body=Some site.
Proof. intros [];vm_compute;repeat split;reflexivity. Qed.
Theorem reached_encoder_exit {F}tx(s t u:state 64 F)ret:
code s=guest_table ->reached tx_body s (encoder_site tx) u ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists last,evaluate(encoder_site tx,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
intros C At Run;destruct(encoder_spines tx)as(Closed & Scan & Name & Route).
destruct(checked_prefix_path _ _ _ _ Route tx_body s s t ret (reached_root _ _) Run)as(enc & last & Way & Visit & Slots & Eval).
destruct(caller_path_exit_memory _ _ _ _ _ Way _ _ Eval)as(finish & Body & Mg);rewrite Run in Body;injection Body as <-.
pose proof(binding_spine_unique (encoder_mark tx)outside_transaction_entry Closed tx_body s u enc (encoder_site tx) Scan C Name At Visit)as ->.
exists last;exact(conj Eval(f_equal snd Mg)).
Qed.



Import Qz10ec.
Definition processor_return_room {F}(last:state 64 F)(mark:word 64):=
forall endp,heap_ptr_at last endp ->w2n endp<=w2n heap_limit ->w2n endp+17<=w2n mark.
Theorem encoder_room_from_return input ctxt s0 k rows en last top mark ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->processor_return_room last mark ->reached_encoder_room en mark.
Proof.
intros D start Sites Rows En H Cap Run Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rows En))as Me.
destruct(initialized_processor_geometry input ctxt s0 k rows en top D Sites Rows En H Cap)as((hp & fp & sp & P & O & _) & Receipt).
assert(Bound:forall tx u next,reached tx_body en(encoder_site tx)u ->heap_ptr_at u next ->w2n next<=w2n heap_limit ->w2n next+17<=w2n mark).
{ intros tx u next Visit Heap Limit;destruct(reached_encoder_exit tx en last u ret (proj1 Me) Visit Run)as(z & Tail & Frame).
destruct(encoder_return_heap_floor u z (encoder_site tx)next ret ltac:(destruct tx;[left|right];reflexivity) (path_code _ _ (proj1 Me) _ _ Visit) Heap Limit Tail)
as(endp & Ptr & Grow & LimitEnd);rewrite <-Frame in Ptr;specialize(Room endp Ptr LimitEnd);lia. }
split;intros u next Visit Heap.
- destruct(transaction_encoding_frame en last ret Me Run)as(enc & Site & _ & _ & _ & Old).
destruct(encoder_spines true)as(Closed & Scan & Name & _).
pose proof(binding_spine_unique (encoder_mark true)outside_transaction_entry Closed tx_body en u enc from_encoding Scan (proj1 Me) Name Visit Site)as <-.
destruct(Old(n2w 0) hp fp sp P O ltac:(change(0+8<=w2n hp);destruct O as(Low & _);unfold sourceBase in Low;lia))as(h & Q & Ord & _).
pose proof(proj1 Q)as Same;rewrite Heap in Same;injection Same as <-.
exact(Bound true u next Visit Heap (proj1(proj2 Ord))).
- destruct(Receipt u Visit)as(h & P0 & (_ & Hi) & _);unfold heap_ptr_at in P0;rewrite Heap in P0;injection P0 as <-.
pose proof(Bound false u next Visit Heap Hi);lia.
Qed.
End Qz10f3.

Module Qz10f4.
Import Qz60.
Import Qz19d.
Import Qz195.
Import extra.
Import Qz9b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qzc87 Qzc88 Qzc91 Qzc90 Qz39f Qz399 Qz97 ProtectedGlobal Qz2a5 Qz3e Qz17.
Import Qz3c Qz1c7 Qzc Qz10 Qz1a3.
Import Qz107c Qz105 Qz103d.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Qz7e.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
Theorem indexed_iteration_states {F}(s t:state 64 F)i:
code s=guest_table ->has_word s(strlit "i")(n2w i) ->evaluate(tx_iteration,s)=(None,t) ->
exists d z en last val ret,reached tx_iteration s tx_decoder_body d /\
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) /\memory d=memory s /\
reached tx_iteration s tx_body en /\has_word en(strlit "index")(n2w i) /\memory en=memory z /\
evaluate(tx_body,en)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last /\globals d=globals s.
Proof.
intros C Ix Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & D & Cont & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(d:=set_locals ls(dec_clock s))in *;set(c:=set_var(strlit "tx")val(set_locals(locals s)z))in *.
destruct(normal_entry_checks _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look D)as(Enter & Sh & Rt).
assert(Rd:reached tx_iteration s tx_decoder_body d)by(eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Rc:reached tx_iteration s tx_cont c)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact D|exact Sh|exact Rt]]).
destruct(sequence_normal _ _ _ _ Cont)as(c0 & Sk & Tail);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(sequence_normal _ _ _ _ Tail)as(mid & RunCall & End).
assert(Site:reached tx_iteration s tx_call c)by(eapply reached_child;[eapply reached_child;[exact Rc|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
destruct(ordinary_call_exit _ _ _ _ _ RunCall Logic.I)as(vals & p & binds & sh & ret & last & A & L & Body & _ & ->).
change(OPT_MMAP(eval c)[loc "tx";loc "i"]=Some vals)in A.
assert(A0:OPT_MMAP(eval c)[loc "tx";loc "i"]=Some[val;ValWord(n2w i)]).
{ unfold c,loc;cbn[OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn.
unfold has_word in Ix;rewrite Ix;reflexivity. }
rewrite A0 in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature c _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Rc) Decl L)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tick:clock c<>0)by(exact(returned_discard_has_clock _ _ _ _ RunCall)).
lazymatch type of L with lookup_code _ _ _=Some(_, (?ls0,_))=>assert(E:Qz7e.entry_call c(strlit "process_transaction")[loc "tx";loc "i"] tx_body ls0 One)by(exists[val;ValWord(n2w i)];exact(conj A0(conj L Tick))) end.
assert(At:reached tx_iteration s tx_body en)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(Index:has_word en(strlit "index")(n2w i))by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(sequence_normal _ _ _ _ End)as(tmp & Sk & Inc);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(assignment_state _ _ _ _ Inc)as(advance & _ & ->).
exists d,z,en,last,val,ret;repeat first[assumption|split|reflexivity].
Qed.

Theorem descriptor_iteration_return_globals {F}(s t:state 64 F)i:
code s=guest_table ->has_word s(strlit "i")(n2w i) ->evaluate(tx_iteration,s)=(None,t) ->
exists d z en last val ret,reached tx_iteration s tx_decoder_body d /\
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) /\memory d=memory s /\
reached tx_iteration s tx_body en /\has_word en(strlit "index")(n2w i) /\memory en=memory z /\
evaluate(tx_body,en)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last.
Proof.
intros C Index Run.
destruct(indexed_iteration_states s t i C Index Run)as(d & z & en & last & val & ret & Fields).
exists d,z,en,last,val,ret;tauto.
Qed.
End Qz10f4.

Module Qz10f5.
Import Qz162.
Import Qz10 Qzc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz1c7 Qz1c8 Qz31 Qz2 Qz1 Qzf Qz5 Qz3 Qz4b Qz195.
Open Scope N_scope.
Import Qz6e2 Qzc7d Qz7e Qzb8f.
Import Qz10d6 Qz10d8 Qz10f3 Qz40a Qz19d Qz10f4 Qz3a6 Qz1a3 Qz1a2.
Theorem prefixes_with_return_room {F} root(start s t:state 64 F) ds js tx rc mark limit:
block_transactions s t ds js ->code start=guest_table ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,next) ->has_word head(strlit "i")(n2w i) ->
i<limit ->processor_return_room next mark ->output_descriptor_prefixes head tx rc mark i ->output_descriptor_prefixes next tx rc mark(i+1)) ->
forall i,i+N.of_nat(List.length ds)<=limit ->reached root start tx_loop s ->has_word s(strlit "i")(n2w i) ->
output_descriptor_prefixes s tx rc mark i ->output_descriptor_prefixes t tx rc mark(i+N.of_nat(List.length ds)).
Proof.
intros Trace C End Step;revert End;induction Trace;intros End i Cap At Ix P.
- now rewrite N.add_0_r.
- pose proof(proj2(loop_enters_children root start s u At H H0))as Next.
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock s)(n2w i) Ix)as Stride.
rewrite H0 in Stride;rewrite word_add_n2w in Stride.
cbn[List.length]in Cap;rewrite Nat2N.inj_succ in Cap.
assert(Room:processor_return_room u mark).
{ intros hp P0 Cap0.
assert(Floor:allocated_through (w2n hp)(globals u))by(exists hp;repeat split;auto;lia).
pose proof(End _ (trace_heap_floor _ _ _ _ _ Trace (path_code _ _ C _ _ Next) Floor));lia. }
specialize(IHTrace End (i+1) ltac:(lia) Next Stride (Step _ _ _ At H H0 Ix ltac:(lia) Room P)).
cbn[List.length];rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat(List.length decoded)))with(i+1+N.of_nat(List.length decoded))by lia;exact IHTrace.
Qed.
Theorem arrays_with_return_room {F} root(start s t:state 64 F) tx rc mark n:
code start=guest_table ->reached root start tx_loop s ->evaluate(tx_loop,s)=(None,t) ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,next) ->has_word head(strlit "i")(n2w i) ->
i<n ->processor_return_room next mark ->output_descriptor_prefixes head tx rc mark i ->output_descriptor_prefixes next tx rc mark(i+1)) ->
output_descriptor_prefixes t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Step.
destruct(source_work_total statement_steps tx_loop s)as(k & Work).
destruct(tx_loop_run s t _ k (path_code _ _ C _ _ At) Run Work)as(_ & Full);destruct(Full eq_refl)as(ds & js & Trace & _).
assert(Count:N.of_nat(List.length ds)=n).
{ pose proof(trace_count_exact _ _ _ _ _ _ Trace Ix Num)as H.
change(signed_index(n2w 0))with 9223372036854775808 in H.
unfold signed_index in H;rewrite w2n_n2w in H.
change (dimword 64) with 18446744073709551616 in H;change(INT_MIN 64)with 9223372036854775808 in H.
rewrite (N.mod_small n) in H by lia;rewrite N.mod_small in H by lia;lia. }
pose proof(prefixes_with_return_room root start s t ds js tx rc mark n Trace C End Step 0 ltac:(lia) At Ix)as FullPrefix.
rewrite <-Count;apply FullPrefix;split;intros j J;lia.
Qed.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F) tx rc h i:
memory t=memory s ->output_descriptor_prefixes s tx rc h i ->output_descriptor_prefixes t tx rc h i.
Proof. unfold output_descriptor_prefixes,indexed_descriptor_values;intros E;rewrite E;trivial. Qed.
Theorem bounded_arrays_with_return_room {F} root(start s t:state 64 F) tx rc mark n:
code start=guest_table ->reached root start tx_loop s ->evaluate(tx_loop,s)=(None,t) ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head d z v i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_decoder_body d ->
evaluate(tx_decoder_body,d)=(Some(panSem.Return v),z) ->output_descriptor_prefixes d tx rc mark i ->output_descriptor_prefixes z tx rc mark i) ->
(forall head en last ret i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_body en ->
has_word en(strlit "index")(n2w i) ->evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->
processor_return_room last mark ->output_descriptor_prefixes en tx rc mark i ->output_descriptor_prefixes last tx rc mark(i+1)) ->
output_descriptor_prefixes t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Decode Process.
apply(arrays_with_return_room root start s t tx rc mark n C At Run Ix Num Bound End).
intros head next i Site Active Iter Index Small Room P.
destruct(descriptor_iteration_return_globals (dec_clock head) next i (path_code _ _ C _ _ Site) Index Iter)
as(d & z & en & last & val & ret & Rd & D & Md & Rp & Id & Me & Body & Mt & G).
assert(R:processor_return_room last mark)by(unfold processor_return_room,heap_ptr_at in *;rewrite <-G;exact Room).
pose proof(Decode head d z val i Site Active Index Small Rd D (descriptor_memory_equal head d _ _ _ _ Md P))as After.
exact(descriptor_memory_equal last next _ _ _ _ Mt
(Process head en last ret i Site Active Index Small Rp Id Body R (descriptor_memory_equal z en _ _ _ _ Me After))).
Qed.
End Qz10f5.

Module Qz10f6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1073 Qzc7e Qzcdb Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz7e Qz162 Qz4b Qz5 Qz40a.
Open Scope N_scope.

Import Qz10c6 Qz191 Qz1c7 Qz100d Qz31f Qz10c1 Qz10c0 Qz63 Qz7f Qz4bf.
Import Qz19d.
Local Definition output_builder (p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(excluded_entry output_builder writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example root_writers:forallb(excluded_entry(bind_key(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_after_loop_room {F}(last caller:state 64 F)site args mark low:
code last=guest_table ->allocated_through low(globals last) ->lreach tx_loop_tail last site caller ->
calls_here site(strlit "build_mpt_indexed")args ->heap_ptr_at caller mark ->low+32<=w2n mark.
Proof.
intros C Floor P Here Mark.
destruct(first_mark_run (bind_key(strlit "txroot"))(strlit "build_mpt_indexed")tx_loop_tail Qz1073.tx_root_allocation last caller site args eq_refl P Here)
as(mid & Pre & Path).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Pre))as Visit.
destruct(observed_output_floor (bind_key(strlit "txroot")) tx_loop_tail last mid Qz1073.tx_root_allocation low root_writers C eq_refl Floor Visit eq_refl)
as(hp & H & Bound & Cap).
pose proof(path_code _ _ C _ _ Visit)as Cm;rewrite(proj1 final_execution_builder_shapes)in Path.
destruct(execution_output_binding mid caller "txroot" 32 _ site args hp Cm H Cap Path Here)as(u & Enter & Rest & _ & _ & Heap & Grow & Hi).
pose proof(lreach_code _ _ _ _ Cm Enter)as Cu.
assert(Seen:output_builder site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
lazymatch type of Rest with lreach ?q _ _ _=>
destruct(observed_output_floor output_builder q u caller site (w2n(heap_next hp(n2w 32))) outside_writers Cu eq_refl ltac:(exists(heap_next hp(n2w 32));split;[exact Heap|lia]) (lreach_reached _ _ _ _ Rest) Seen)as(actual & A & Fit & _)end.
unfold heap_ptr_at in A;rewrite Mark in A;injection A as <-;change(w2n(n2w 32:word 64))with 32 in Grow;lia.
Qed.
End Qz10f6.

Module Qz10f7.
Import Qz10 Qzc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz1c7 Qz1c8 Qz31 Qz2 Qz1 Qzf Qz5 Qz3 Qz4b Qz195.
Open Scope N_scope.
Import Qz6e2 Qzc7d Qz7e Qzb8f.
Import Qz10d6 Qz10d7 Qz3a6 Qz19d Qz1a3 Qz1a2.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F) tx rc h i:
memory t=memory s ->output_descriptor_prefixes s tx rc h i ->output_descriptor_prefixes t tx rc h i.
Proof. unfold output_descriptor_prefixes,indexed_descriptor_values;intros E;rewrite E;trivial. Qed.
End Qz10f7.

Module Qz10f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz106b Qz106d Qz106e Qzcdb Qz106f Qz39b Qzb52 Qz162 Qz46 Qz7fa Qzb8f Qzcd3 Qz1056 Qzb1c Qz436 Qz891 Qz1a3 Qz7e Qz31f Qz100d Qz1c7 Qz869 Qz17 Qz1d Qz40a Qz22 Qz437 Qz1a2 Qz1 Qz4b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz29e Qz103e Qzb90 Qzb33 Qz19d Qz1a3 Qz100e Qz19b Qz3 Qz437 Qz1a2.
Import Qz1070 Qz1071 Qz103d Qzdb Qz7f Qz29f Qz384 Qz39b.
Import Qz10c3 Qz10c4 Qz10c5 Qz10c6 Qz191 Qzc7e Qz1073 Qz10c7 Qz10c8 Qz10c2 Qz1050.
Import Qz10d4 Qz10c0 Qz10d6 Qz10f7 Qz3a6 Qz6e2 Qz10 Qzc Qzf.
Lemma active_transaction_iteration {F}(s:state 64 F):
enters_loop tx_guard s=true ->reached tx_loop s tx_iteration(dec_clock s).
Proof.
intros Active;unfold enters_loop in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Lemma descriptor_cells_before_top arr mark (top:word 64) i:
w2n arr+16*i<=w2n top ->owned_below(descriptor_prefix_assertion arr mark i)top.
Proof.
intros Fit a(j & J & [->| ->]).
- rewrite(frame_slot_offset arr (16*j))by(pose proof(w2n_lt top);lia);lia.
- unfold tx_length_cell;rewrite(frame_slot_offset arr (16*j+8))by(pose proof(w2n_lt top);lia);lia.
Qed.
Theorem decoder_keeps_output_prefixes input ctxt s0 k rows d z tx rc mark top i val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start receipt_tail rows ->
heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows tx_decoder_body d ->
w2n tx+16*i<=w2n top ->w2n rc+16*i<=w2n top ->
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) ->output_descriptor_prefixes d tx rc mark i ->
output_descriptor_prefixes z tx rc mark i.
Proof.
intros D start Sites At Hp Cap Site Tx Rc Run [A B].
assert(Floor:allocated_through(w2n top)(globals rows))by(exists top;split;[exact Hp|lia]).
assert(Keep:forall arr,w2n arr+16*i<=w2n top ->indexed_descriptor_values d arr mark i ->indexed_descriptor_values z arr mark i).
{ intros arr Room Before;apply(reached_decode_transaction_frame input ctxt s0 k receipt_tail rows d z (w2n top)(descriptor_prefix_assertion arr mark i) val D
ltac:(pose proof receipt_array_cuts;tauto) Sites At Floor Site (descriptor_cells_before_top arr mark top i Room) Before Run). }
split;[exact(Keep tx Tx A)|exact(Keep rc Rc B)].
Qed.
End Qz10f8.

Module Qz10f9.
Import Qz10f5 Qz10f6.
Import Qz10f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz106b Qz106d Qz106e Qzcdb Qz106f Qz39b Qzb52 Qz162 Qz46 Qz7fa Qzb8f Qzcd3 Qz1056 Qzb1c Qz436 Qz891 Qz1a3 Qz7e Qz31f Qz100d Qz1c7 Qz869 Qz17 Qz1d Qz40a Qz22 Qz437 Qz1a2 Qz1 Qz4b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz29e Qz103e Qzb90 Qzb33 Qz19d Qz1a3 Qz100e Qz19b Qz3 Qz437 Qz1a2.
Import Qz1070 Qz1071 Qz103d Qzdb Qz7f Qz29f Qz384 Qz39b.
Import Qz10c3 Qz10c4 Qz10c5 Qz10c6 Qz191 Qzc7e Qz1073 Qz10c7 Qz10c8 Qz10c2 Qz1050.
Import Qz10d4 Qz10c0 Qz10d6 Qz10f7 Qz3a6 Qz6e2 Qz10 Qzc Qzf.
Import Qz10f8 Qz10be Qz10c1 Qz101c Qzc7f.
Definition array_updates_for {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,
reached Qz1d.entry_call start block_body block ->lreach block_body block site caller ->
calls_here site(strlit "build_mpt_indexed")args ->select_args args ->reached Qz1d.entry_call start receipt_tail rows ->
lreach receipt_tail rows site caller ->has_word caller(strlit "txs")tx ->has_word caller(strlit "rcs")rc ->
has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->heap_ptr_at rows top ->
heap_ptr_at caller mark ->w2n top<=w2n mark<=w2n heap_limit ->
(forall head en last ret i,reached receipt_tail rows tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_body en ->
has_word en(strlit "index")(n2w i) ->evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->
processor_return_room last mark ->output_descriptor_prefixes en tx rc mark i ->output_descriptor_prefixes last tx rc mark(i+1)) /\
(forall head last,reached receipt_tail rows tx_loop head ->has_word head(strlit "i")(n2w 0) ->
evaluate(tx_loop,head)=(None,last) ->reached receipt_tail rows tx_loop_tail last ->lreach tx_loop_tail last site caller ->
output_descriptor_prefixes last tx rc mark n ->output_descriptor_prefixes caller tx rc mark n).


Definition execution_output_args(args:list(exp 64)):=Some args=List.nth_error execute_builder_args 0 \/Some args=List.nth_error execute_builder_args 1.
Definition selected_array_values {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall en site caller key root arr n mark,
reached Qz1d.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->
select_args [Var Local key;Var Local(strlit "ntx");Var Local root] ->
calls_here site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->
has_word caller key arr ->has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
heap_ptr_at caller mark ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values caller arr mark n.
Theorem selected_values_from_array_updates select_args input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->array_updates_for select_args start ->selected_array_values select_args start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices Selected Here Arr Count Small Hp Fit.
set(args:=[Var Local key;Var Local(strlit "ntx");Var Local root])in *.
destruct(initialized_execution_array_rows input ctxt s0 k block site caller args D Sites At Path Here)
as(source & rows & tx & rc & n & top & Pub & Rows & Trail & Tx & Rc & N & _ & _ & Size & Left & Right & Cap & Heap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ Rows)as C.
assert(C0:code caller=guest_table)by exact(lreach_code _ _ _ _ C Trail).
destruct(execution_descriptor_frontier rows caller site args top C0 Trail Here Heap Cap)as(mark' & H & Bounds).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Same:n=count).
{ unfold has_word in N,Count;rewrite Count in N;injection N as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
subst count.
destruct(Updates block rows site caller args tx rc mark top n At Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bounds)as(Process & Post).
destruct(first_mark_run tx_loop_mark(strlit "build_mpt_indexed")receipt_tail(Seq tx_loop tx_loop_tail)rows caller site args eq_refl Trail Here)as(head & Prefix & Rest).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Prefix))as Initial.
pose proof(reached_child _ _ _ _ _ _ Initial (seq_left_run tx_loop tx_loop_tail head))as Loop.
destruct(final_call_before_withdrawals head caller tx_loop tx_loop_tail site args ltac:(change(~In args []);auto) Rest Here)as(last & Run & _ & Tail).
pose proof(reached_first_ordinal start head M (reached_trans _ _ _ _ _ _ Rows Initial))as Ix.
assert(Num:has_word head(strlit "ntx")(n2w n)).
{ unfold has_word in *;rewrite <-(lreach_lkeep (strlit "ntx") (Seq tx_loop tx_loop_tail) head site caller eq_refl Rest);exact N. }
assert(Final:output_descriptor_prefixes last tx rc mark n).
{ apply(bounded_arrays_with_return_room receipt_tail rows head last tx rc mark n C Loop Run Ix Num Size);[| |exact Process].
{ intros low Floor;apply(builder_after_loop_room last caller site args mark low);try assumption.
rewrite(evaluate_code_invariant _ _ _ _ Run);exact(path_code _ _ C _ _ Loop). }
intros u d z val i Site Active Index Bound Body Eval Pair.
pose proof(reached_trans _ _ _ _ _ _ Site (active_transaction_iteration u Active))as R.
apply(decoder_keeps_output_prefixes input ctxt s0 k rows d z tx rc mark top i val D Sites Rows Heap Cap
(reached_trans _ _ _ _ _ _ R Body));try assumption;lia. }
pose proof(reached_child _ _ _ _ _ _ Initial(seq_right_run _ _ _ _ Run))as After.
destruct(Post head last Loop Ix Run After Tail Final)as(A & B).
destruct Choices as[(-> & _)|(-> & _)];unfold has_word in *;[rewrite Tx in Arr|rewrite Rc in Arr];injection Arr as <-;assumption.
Qed.
Theorem execution_array_values_from_selected_updates input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->array_updates_for execution_output_args start ->execution_array_values start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices.
apply(selected_values_from_array_updates execution_output_args input ctxt s0 k D Sites Updates
block site caller key root arr count mark At Path Choices).
destruct Choices as[(-> & ->)|(-> & ->)];[left|right];reflexivity.
Qed.
End Qz10f9.

Module Qz10fa.
Import Qz10f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz106b Qz106d Qz106e Qzcdb Qz106f Qz39b Qzb52 Qz162 Qz46 Qz7fa Qzb8f Qzcd3 Qz1056 Qzb1c Qz436 Qz891 Qz1a3 Qz7e Qz31f Qz100d Qz1c7 Qz869 Qz17 Qz1d Qz40a Qz22 Qz437 Qz1a2 Qz1 Qz4b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz29e Qz103e Qzb90 Qzb33 Qz19d Qz1a3 Qz100e Qz19b Qz3 Qz437 Qz1a2.
Import Qz1070 Qz1071 Qz103d Qzdb Qz7f Qz29f Qz384 Qz39b.
Import Qz10c3 Qz10c4 Qz10c5 Qz10c6 Qz191 Qzc7e Qz1073 Qz10c7 Qz10c8 Qz10c2 Qz1050.
Import Qz10d4 Qz10c0 Qz10d6 Qz10f7 Qz3a6 Qz6e2 Qz10 Qzc Qzf.
Import Qz10f8 Qz10be Qz10c1 Qz101c Qzc7f.
Import Qz10f9 Qz10ea Qz2ff.
Definition selected_update_frames {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,
reached Qz1d.entry_call start block_body block ->lreach block_body block site caller ->
calls_here site(strlit "build_mpt_indexed")args ->select_args args ->reached Qz1d.entry_call start receipt_tail rows ->
lreach receipt_tail rows site caller ->has_word caller(strlit "txs")tx ->has_word caller(strlit "rcs")rc ->
has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->heap_ptr_at rows top ->
heap_ptr_at caller mark ->w2n top<=w2n mark<=w2n heap_limit ->
(forall head en last ret i,reached receipt_tail rows tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_body en ->
has_word en(strlit "index")(n2w i) ->evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->
processor_return_room last mark ->process_output_layout en tx rc mark i /\process_output_preservation en tx rc mark i) /\
(forall head last,reached receipt_tail rows tx_loop head ->has_word head(strlit "i")(n2w 0) ->
evaluate(tx_loop,head)=(None,last) ->reached receipt_tail rows tx_loop_tail last ->lreach tx_loop_tail last site caller ->
output_descriptor_prefixes last tx rc mark n ->output_descriptor_prefixes caller tx rc mark n).
Definition array_update_frames {F}(start:state 64 F):=selected_update_frames execution_output_args start.
Theorem selected_updates_from_frames {F} select_args(start:state 64 F):
mapped start ->selected_update_frames select_args start ->array_updates_for select_args start.
Proof.
intros M Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound.
destruct(Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound)as(Step & Post).
split;[|exact Post];intros head en last ret i H Active Index Small Body Ix Run Room Pair.
destruct(Step head en last ret i H Active Index Small Body Ix Run Room)as(Layout & Frame).
pose proof(reached_trans _ _ _ _ _ _ Rows H)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ AtHead (active_transaction_iteration head Active))as AtIter.
exact(process_transaction_appends_outputs en last ret tx rc mark i
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ AtIter Body)) Ix Layout Frame Pair Run).
Qed.

Theorem initialized_array_updates_from_frames {F}(start:state 64 F):
mapped start ->array_update_frames start ->array_updates_for execution_output_args start.
Proof. exact(selected_updates_from_frames execution_output_args start). Qed.
End Qz10fa.

Module Qz10fb.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8bd.
Import Qz8ca Qz60.
Import Qz8cc Qz8cb Qz88b Qz8c7.
Import Qz8cd.
Theorem classify_published_inputs {F}(start:state 64 F):
mapped start ->
(forall st ls rt,reached Qz1d.entry_call start indexed_set_call st ->
Qz7e.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt ->setter_published_tree(set_locals ls(dec_clock st))) ->
witness_setters_owned start ->forall st,reached Qz1d.entry_call start setter_body st ->setter_published_tree st.
Proof.
intros M Indexed Witness st Site.
destruct setter_call_origins as(Decl & Parents).
destruct(reached_incoming _ _ _ Decl Parents Qz1d.entry_call start st setter_body (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach _ _ setters_are_statements Qz1d.entry_call start p u (proj1 M) eq_refl Seen) as No.
destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> ->];[|discriminate No].
lazymatch type of Seen with reached _ _ ?stmt _=>
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen (eq_refl:calls_named(strlit "mpt_set")stmt=true)) as Member;
pose proof(proj1(List.forallb_forall _ _) (proj1 all_setter_call_classes) stmt Member) as Class;
apply Bool.orb_true_iff in Class as[Idx|Other] end.
- pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Idx) as In;rewrite(proj2 all_setter_call_classes) in In.
destruct In as[Eq|[]];injection Eq as K Args;subst.
exact(Indexed u ls rt Seen Enter).
- lazymatch type of Seen with reached _ _ (panLang.Call ?kind _ ?args) _=>
destruct args as[|x [|a [|b [|c [|d rest]]]]];try discriminate Other;
destruct x;try discriminate Other;destruct v;try discriminate Other;destruct rest;try discriminate Other;
cbn [witness_set_call] in Other;apply Bool.orb_true_iff in Other as[Oh|Oh];apply bool_decide_spec in Oh;
destruct(Witness kind m a b c d u ltac:(auto) Seen) as(h & H & Own);
exact(caller_publishes_setter u h _ a b c d ls rt (path_code _ _ (proj1 M) _ _ Seen) H Own Enter) end.
Qed.
End Qz10fb.

Module Qz10fc.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca Qz60.
Import Qza3d Qz8cb Qz9ed.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz465.
Import Qza4b Qza4a Qz911.
Import Qza4c Qza67 Qza65 Qz60f.

Import Qzb52 Qz437 Qz22 Qz162 Qz191 Qzb88 Qzb90 Qzb92 Qzb89 Qzb33 Qzb58 Qzb15 Qz8d4 Qz2.
Import Qzb87 Qz8c4 Qz17.
Import Qz8cc Qz1055 Qz103d Qz103c Qzbb9 Qz8d6 Qz90e Qz8ca Qz8c8 Qzb95 Qz8c9 Qz8c5 Qzb8f.
Definition live_indexed_descriptors {F}(start s:state 64 F):Prop:=exists h arr n,
has_word s(strlit "m")h /\typed_root_handle s h /\has_word s(strlit "slice_arr")arr /\has_word s(strlit "n")(n2w n) /\
n<=2^32 /\w2n arr+16*n<=w2n h /\indexed_descriptor_values s arr h n /\(0<n ->start_key_before start arr).

Theorem reached_indexed_descriptors input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall init,reached Qz1d.entry_call start initialized_index init ->live_indexed_descriptors start init) ->
forall s,reached Qz1d.entry_call start index_loop s ->live_indexed_descriptors start s.
Proof.
intros D start Init s Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
remember(clock start-clock s)as fuel eqn:T;revert s Site T.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct indexed_loop_sites as((Dispatch & Parents) & Sites & Route).
destruct(reached_incoming _ _ _ Dispatch Parents Qz1d.entry_call start s index_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked)as In;rewrite Sites in In;destruct In as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(recover_route _ _ _ _ _ _ Route(proj1 M)At)as(init & Hit & q & en & [= <-] & Decl & _ & <-).
destruct(Init init Hit)as(h & arr & count & H & Tree & A & N & Cap & Room & Values & Key).
inversion Decl;subst;exists h,arr,count;split;[|split;[exact Tree|split;[|split;[|exact(conj Cap(conj Room(conj Values Key)))]]]];
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
- inversion Edge;subst.
assert(Run:evaluate(trie_row,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked trie_row eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(path_clock_bound _ _ _ _ At)as C.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl)as(h & arr & count & H & Tree & A & N & Cap & Room & Values & Key).
assert(Row:reached Qz1d.entry_call start trie_row(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
match goal with G:eval before _=Some(ValWord w), NZ:w<>n2w 0 |- _=>destruct(lower_true before _ _ _ G NZ)as(ix & up & Ix & U & Lt)end.
change(FLOOKUP(locals before)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:has_word before(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(installed_index_workspace start(dec_clock before)trie_row M B eq_refl Row)as(key & K & Kr & _).
destruct(initialized_execution_index_rows input ctxt s0 k D (dec_clock before)s h arr count(w2n ix) Row H Tree A N Iw Lt Cap Room Values
(ex_intro _ key(conj Kr(Key ltac:(lia)key K)))Run)as(Tu & Vu).
exists h,arr,count;split;[|split;[exact Tu|split;[|split;[|exact(conj Cap(conj Room(conj Vu Key)))]]]];
unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key trie_row eq_refl _ _ _ Run Logic.I);assumption end.
Qed.
Theorem indexed_publications_from_descriptors input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall init,reached Qz1d.entry_call start initialized_index init ->live_indexed_descriptors start init) ->
forall st ls rt,reached Qz1d.entry_call start indexed_set_call st ->
Qz7e.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt ->setter_published_tree(set_locals ls(dec_clock st)).
Proof.
intros D start Init st ls rt Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ index_encoder_path(proj1 M)Site)as(row & Row & Path).
destruct(recover_sole_parent _ _ _ _ _ index_loop_parents(proj1 M) Row eq_refl)as(head & At & Edge).
destruct(reached_indexed_descriptors input ctxt s0 k D Init head At)as(h & arr & n & H & Tree & _).
exact(indexed_iteration_setter start head row st h ls rt M (declaration_base _ _ _ D) At H
(indexed_graph_owns_forest head h(indexed_path_graph_valid head h(structural_typed_handle head h Tree)))Edge Path Enter).
Qed.
End Qz10fc.

Module Qz10fd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz102d Qz102e Qz1030 Qzb87 Qzb85 Qzb90 Qzb52 Qz162 Qz4b Qz9ed Qz1d Qz100d Qz7e Qz31f Qz19d Qz3 Qz5 Qz1 Qz437 Qz22 Qz60f Qz50 Qz102a Qz100e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F) key dst ls h:
code s=guest_table ->
Qz7e.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](function_body guestFn_mpt_root)ls One ->
has_word(set_locals ls(dec_clock s))(strlit "m")h ->has_word s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(entry_locals s _ _ _ _ _ _ _ _ [v;out] C (proj2(proj2 wrapper_decls)) Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold has_word in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Import Qz103d Qz103c Qz103e Qz104f Qz1049 Qz104a Qz1031 Qz384 Qz865 Qz869 Qz17.
Import Qz1050 Qza22 Qza21 Qz99b Qza20 Qz891 Qz22 Qz9ed Qzb52.
Import Qz46b.
Local Abbreviation builder:=(function_body guestFn_build_mpt_indexed).
Theorem all_indexed_descriptor_inputs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_index_entries start ->
forall entry,reached Qz1d.entry_call start builder entry ->execution_index_inputs start entry.
Proof.
intros D start Sites Exec entry At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_builder_owner start entry (proj1 M) At)as(body0 & u & q & c & xs & ls & To & Lex & Here & Enter & Eq & Cases).
destruct Cases as[(-> & Args)|(-> & A)].
- assert(Facts:builder_argument_bounds start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(initialized_header_transaction_inputs input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(initialized_header_withdrawal_inputs input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(builder_input_from_arguments start c xs ls (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Lex) Enter Facts)as F.
rewrite <-Eq in F;destruct F as(hdr & mark & arr & n & Fields & Order & Low & Cap & Table).
exists mark,arr,n;split;[exact Fields|split;[|exact Cap]].
intros Pos key K;destruct(Order Pos)as[Before|Bound];[|exact(Bound key K)].
destruct index_row_after_init_checks as(Closed & Init & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init (eq_refl:before_cut tail_marker index_key_writer_site outside_header_index builder=false) At)
as(p & st & Mark & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st builder entry D Reach Sub)as(actual & bs & Key & Bs & Earlier).
change(FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord actual))in Key.
rewrite K in Key;injection Key as <-. destruct Table as(record & tab & B & _ & _ & First & Last & _).
rewrite Bs in B;injection B as <-;lia.
- rewrite Eq;exact(Exec u q c xs ls To Lex Here Enter A).
Qed.
End Qz10fd.

Module Qz10fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz102f Qzb15 Qzbcf Qzb90 Qzb52 Qz162 Qzb88 Qzb87 Qza4c Qz90e Qz9ed Qz8c6 Qz8c5 Qz1ad Qz89c Qz3ac Qz1a2 Qz1d Qz7e Qz100e Qz19d Qz1a3 Qz31f Qz100d Qz1 Qz3 Qz5 Qz22 Qz869 Qz437 Qz60f Qz436 Qz17 Qz3e Qz8c8 Qz23b Qz4b Qz8c1 Qzbce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz10fc Qz10fd Qz103d Qz1050 Qz4be Qz4bf Qz891 Qzb95 Qzb8f Qz88b.
Local Abbreviation builder:=(function_body guestFn_build_mpt_indexed).
Local Example index_prefix:unique_route[binding_tail;binding_tail]index_init_marker builder initialized_index.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem descriptor_seed_at_index input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_index_entries start ->
forall init,reached Qz1d.entry_call start initialized_index init ->live_indexed_descriptors start init.
Proof.
intros D start Sites Exec init At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ index_prefix(proj1 M)At)
as(entry & Visit & q & en & [= <-] & Mark & p & u & [= <-] & New & _ & <-).
destruct(all_indexed_descriptor_inputs input ctxt s0 k D Sites Exec entry Visit)as(mark & arr & n & Fields & Order & Fit).
pose proof Fields as(Hp & _);pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
pose proof(child_code _ _ _ _ C Mark)as Code.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_prefix C Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock entry)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ installed_index_init Code New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with Qz7e.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(entry_locals st name xs body ls rt _ _ _ [ValWord(n2w 0);ValWord(n2w 0)] C Fn Enter eq_refl)as(-> & ->) end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of At with reached _ _ _ ?st=>set(u:=st)in * end.
destruct(reached_indexed_empty_layout start u M (declaration_base _ _ _ D)At)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals u)key=FLOOKUP(locals entry)key).
{ intros key [<-|[<-|[]]];unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory u a=memory entry a)by(intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia).
destruct(matched_descriptor_entry entry u mark arr n Fields Keys Old)as(Arr & N & V).
destruct Fields as(_ & _ & _ & Small & Space & _).
exists mark,arr,n;split;[exact H|split;[|exact(conj Arr(conj N(conj Small(conj Space(conj V Order)))))]].
apply(join_indexed_root_fields u mark(empty_index_path_graph u mark Owned));exact(empty_index_root_fields u mark Owned).
Qed.
End Qz10fe.

Module Qz10ff.
Import Base.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz10fb Qz10fc Qz10fe Qz1050 Qz869 Qz1d Qz1a3 Qz7e Qz88b Qz8cd Qz8c7 Qz17 Qz437 Qz22 Qz5 Qz3 Qz886.
Import Qz8a1.
Local Opaque guestAst evaluate guest_table.
Theorem initialized_setter_publication input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_index_entries start ->witness_setters_owned start ->
forall st,reached Qz1d.entry_call start setter_body st ->setter_published_tree st.
Proof.
intros D start Sites Exec Witness st Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
exact(classify_published_inputs start M
(indexed_publications_from_descriptors input ctxt s0 k D(descriptor_seed_at_index input ctxt s0 k D Sites Exec)) Witness st Site).
Qed.
End Qz10ff.
