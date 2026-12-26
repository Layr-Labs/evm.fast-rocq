From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0013 ProofBatch0035 ProofBatch0038 ProofBatch0040 ProofBatch0023 ProofBatch0024 ProofBatch0033 ProofBatch0011 ProofBatch0012 ProofBatch0021 ProofBatch0045 ProofBatch0039 ProofBatch0036 ProofBatch0004 ProofBatch0005 ProofBatch0001 ProofBatch0028 ProofBatch0022 ProofBatch0009 ProofBatch0006 ProofBatch0014 ProofBatch0018 ProofBatch0010 ProofBatch0026 ProofBatch0025 ProofBatch0034 ProofBatch0007 ProofBatch0043 ProofBatch0008 ProofBatch0037 ProofBatch0029 ProofBatch0032 ProofBatch0027 ProofBatch0020 ProofBatch0030 ProofBatch0031 ProofBatch0044 ProofBatch0041 ProofBatch0017 ProofBatch0042.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src Require option.

Module Qz980.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4b Qz63 Qz17 Qz7e Qz1d Qz1a3 Qz46b Qz5e2 Qz6c5 Qz46a Qz2f4 Qz31e Qz5e3 Qz31f Qz316 Qz43d Qz162 Qz19d Qz2b7 Qz31a.
Import Qz3 Qz46c Qz1 Qz43b Qz43c.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz975 Qz976 Qz65c Qz1b1 Qz4c1 Qz431 Qz8c Qz49 Qza1 Qza8 Qz2b8 Qz1a2 Qz4d Qz3e Qz39b.
Import asm.
Import lemmas.
Import panLang.
Import Qz46 Qz976 Qz5e4.
Import Qz977 Qz97b Qz97f Qz65c Qz4c1 Qz4bf Qz2c9.
Import asm.
Import panLang.
Definition lane_store(p:prog 64):=match p with Store(Var Local k)_=>bool_decide(k=strlit "lp")|_=>false end.
Example no_nested_lane:forallb(excluded_entry lane_store decode_child)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint decoder_suffix n (p:prog 64):option(prog 64):=match n with
|O=>Some p|S k=>match p with Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>decoder_suffix k q|_=>None end end.
Fixpoint only_suffix n (p:prog 64):bool:=match n with
|O=>true|S k=>match p with Seq a q=>excludes_site lane_store decode_child a &&only_suffix k q
|Dec _ _ _ q=>only_suffix k q|DecCall _ _ f _ q=>decode_child f &&only_suffix k q|_=>false end end.
Lemma reached_decoder_suffix {F} n:forall p cut(s u:state 64 F) q,
decoder_suffix n p=Some cut ->only_suffix n p=true ->code s=guest_table ->
reached p s q u ->lane_store q=true ->exists z,reached p s cut z /\reached cut z q u.
Proof.
induction n;intros p cut s u q Cut Check C At Mark.
- injection Cut as <-;exists s;split;[constructor|exact At].
- destruct p;try discriminate Cut;cbn[decoder_suffix]in Cut;cbn[only_suffix]in Check;
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)];try discriminate Mark.
all:assert(Ce:code en=guest_table) by exact(child_code _ _ _ _ C Edge).
all:assert(First:reached _ s a en) by exact(reached_child _ _ _ _ _ _ (reached_root _ _) Edge).
all:inversion Edge;subst.
all:try apply andb_true_iff in Check as[L R].
all:try solve[pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ C L More);congruence].
all:try solve[match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ no_nested_lane _ _ _ _ _ _ C E L)as Off end;
pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ Ce Off More);congruence].
all:destruct(IHn _ _ _ _ _ Cut ltac:(assumption) Ce More Mark)as(z & Path & Last);
exists z;split;[exact(reached_trans _ _ _ _ _ _ First Path)|exact Last].
Qed.
Definition balance_length:exp 64:=RField 2(Var Local(strlit "f1")).
Definition balance_guard:prog 64:=If(Cmp Lower(Const(n2w 32))balance_length)
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 22)])Skip.
Definition guard_header(p:prog 64):=match p with
|Seq (If(Cmp Lower(Const n)(RField _ (Var Local k))) _ _) _=>bool_decide(n=n2w 32)&&bool_decide(k=strlit "f1")
|_=>false end.
Definition guard_depth:=Eval vm_compute in List.find(fun n=>match decoder_suffix n decoder_body with
|Some p=>guard_header p|None=>false end)(List.seq 0 42).
Definition balance_prefix:=match guard_depth with Some n=>n|None=>O end.
Definition balance_region:=match decoder_suffix balance_prefix decoder_body with Some p=>p|_=>Skip end.
Definition after_balance_guard:=match balance_region with Seq _ tail=>tail|_=>Skip end.
Example guard_shape:decoder_suffix balance_prefix decoder_body=Some balance_region /\
only_suffix balance_prefix decoder_body=true /\balance_region=Seq balance_guard after_balance_guard /\
excludes_site lane_store decode_child balance_guard=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque balance_region after_balance_guard balance_guard.
Theorem lane_passed_guard {F}(en u:state 64 F) q:
code en=guest_table ->reached decoder_body en q u ->lane_store q=true ->
exists st z,reached decoder_body en balance_region st /\evaluate(balance_guard,st)=(None,z) /\
reached after_balance_guard z q u.
Proof.
intros C At Mark;destruct guard_shape as(Cut & Check & Shape & Outside).
destruct(reached_decoder_suffix balance_prefix _ _ _ _ _ Cut Check C At Mark)as(st & Region & Within).
pose proof(path_code _ _ C _ _ Region)as Cs.
rewrite Shape in Within.
destruct(reach_first (Seq balance_guard after_balance_guard) st q u Within)as[(Eq & _)|(a & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ Cs Outside More);congruence.
- eexists; eexists;split;[exact Region|split;eassumption].
Qed.

Local Transparent balance_guard.
Local Opaque balance_length.
Lemma normal_balance_guard {F}(s z:state 64 F):code s=guest_table ->
evaluate(balance_guard,s)=(None,z) -> z=s /\ exists len,eval s balance_length=Some(ValWord len) /\w2n len<=32.
Proof.
intros C E;unfold balance_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(eval s balance_length)as[[[len]| | ]|]eqn:Len;try discriminate E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 32:word 64))with 32 in E.
destruct(N.ltb_spec 32(w2n len))as[Big|Fit].
- exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C E Logic.I).
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|exists len;auto].
Qed.
End Qz980.

Module Qz981.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4b Qz63 Qz17 Qz7e Qz1d Qz1a3 Qz46b Qz5e2 Qz6c5 Qz46a Qz2f4 Qz31e Qz5e3 Qz31f Qz316 Qz43d Qz162 Qz19d Qz2b7 Qz31a.
Import Qz3 Qz46c Qz1 Qz43b Qz43c.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz975 Qz976 Qz65c Qz1b1 Qz4c1 Qz431 Qz8c Qz49 Qza1 Qza8 Qz2b8 Qz1a2 Qz4d Qz3e Qz39b.
Import asm.
Import lemmas.
Import panLang.
Import Qz46 Qz976 Qz5e4.
Import Qz977 Qz97b Qz97f Qz65c Qz4c1 Qz4bf Qz2c9.
Import asm.
Import panLang.
Import Qz46.
Import Qz980 Qz2ff.
Definition balance_reset:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition balance_scan:=match after_balance_guard with Seq _ (Seq _ (Seq scan _))=>scan|_=>Skip end.
Definition balance_done:=match after_balance_guard with Seq _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.
Example scan_prefix_shape:after_balance_guard=Seq clear_balance (Seq balance_reset (Seq balance_scan balance_done)) /\
excludes_site lane_store decode_child clear_balance=true /\excludes_site lane_store decode_child balance_reset=true /\
excludes_site lane_store decode_child balance_done=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque balance_scan balance_done decoder_body after_balance_guard clear_balance.
Lemma lane_right {F}(s u:state 64 F)a b q:code s=guest_table ->excludes_site lane_store decode_child a=true ->
reached(Seq a b)s q u ->lane_store q=true ->exists z,evaluate(a,s)=(None,z) /\reached b z q u.
Proof.
intros C Left At Mark;destruct(reach_first _ _ _ _ At)as[(Eq & _)|(p & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ C Left More);congruence|eauto].
Qed.
Lemma read_balance_length {F}(s t:state 64 F):FLOOKUP(locals t)(strlit "f1")=FLOOKUP(locals s)(strlit "f1") ->
eval t balance_length=eval s balance_length.
Proof. intros H;cbn[balance_length eval];rewrite H;reflexivity. Qed.
Theorem reached_balance_scan {F}(start s u:state 64 F) p xs b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")xs ->Qz7e.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->lane_store q=true ->
exists x out len,code x=guest_table /\reached balance_scan x q u /\has_word x account_output_key out /\w2n out+56<=scratchStart /\
eval x balance_length=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(lane_passed_guard en u q C Visit Mark)as(st & z & Region & Guard & Tail).
pose proof(path_code _ en C _ _ Region)as Cs;destruct(normal_balance_guard st z Cs Guard)as(-> & len & Len & Fit).
destruct scan_prefix_shape as(Shape & Clear & Reset & End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en clear_balance st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(initialized_output_site start s st p xs decoder_body ls rt clear_balance M Base At Here Enter ClearAt eq_refl)as(out & Out & Ext).
destruct(lane_right _ _ _ _ _ Cs Clear Tail Mark)as(mid & Z & After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(lane_right _ _ _ _ _ Cm Reset After Mark)as(x & Init & Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached balance_scan x q u).
{ destruct(reach_first _ _ _ _ Last)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(balance_scan,_)=_ |- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(excluded_reach _ _ no_nested_lane balance_done y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=account_output_key \/k=strlit "f1" -> FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k balance_reset=true /\framed k clear_balance=true) by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(framed_sound k balance_reset (proj1 Bind) mid x None Init Logic.I);exact(framed_sound k clear_balance (proj2 Bind) st mid None Z Logic.I). }
exists x,out,len;split;[exact Cx|];split;[exact Scan|split;[unfold has_word;rewrite Keep by(left;reflexivity);exact Out|]].
split;[exact Ext|split;[rewrite(read_balance_length st x (Keep _ (or_intror eq_refl)));exact Len|exact Fit]].
Qed.
End Qz981.

Module Qz982.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4b Qz63 Qz17 Qz7e Qz1d Qz1a3 Qz46b Qz5e2 Qz6c5 Qz46a Qz2f4 Qz31e Qz5e3 Qz31f Qz316 Qz43d Qz162 Qz19d Qz2b7 Qz31a.
Import Qz3 Qz46c Qz1 Qz43b Qz43c.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz975 Qz976 Qz65c Qz1b1 Qz4c1 Qz431 Qz8c Qz49 Qza1 Qza8 Qz2b8 Qz1a2 Qz4d Qz3e Qz39b.
Import asm.
Import lemmas.
Import panLang.
Import Qz46 Qz976 Qz5e4.
Import Qz977 Qz97b Qz97f Qz65c Qz4c1 Qz4bf Qz2c9.
Import asm.
Import panLang.

Import Qz2ff.
Import Qz981 Qz980 Qz977 Qz5e5 Qz19 Qz1 Qz2ac Qz46.
Definition scan_test:=Cmp Lower(Var Local(strlit "i"))balance_length.
Definition scan_body:=match balance_scan with While _ body=>body|_=>Skip end.
Definition position_expr:=Op Sub [Op Sub [balance_length;Const(n2w 1)];Var Local(strlit "i")].
Definition lane_expr:exp 64:=Op Add [Var Local account_output_key;Const(n2w 8);
Panop Mul [panLang.Shift ast.Lsr(Var Local(strlit "pos"))(Const(n2w 3));Const(n2w 8)]].
Definition put_lane:=match scan_body with Dec _ _ _ (Dec _ _ _ (Seq a _))=>a|_=>Skip end.
Definition next_byte:=match scan_body with Dec _ _ _ (Dec _ _ _ (Seq _ b))=>b|_=>Skip end.
Example decoder_scan_shape:balance_scan=While scan_test scan_body /\
scan_body=Dec(strlit "pos")One position_expr(Dec(strlit "lp")One lane_expr(Seq put_lane next_byte)) /\
framed (strlit "f1") scan_body=true /\framed account_output_key scan_body=true /\
excludes_site lane_store decode_child next_byte=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque balance_length evaluate.
Lemma scan_live {F}(x:state 64 F) len flag:eval x balance_length=Some(ValWord len) ->
eval x scan_test=Some(ValWord flag) ->flag<>n2w 0 ->
exists i,has_word x(strlit "i")i /\w2n i<w2n len.
Proof.
intros L E NZ;cbn[scan_test eval]in E;rewrite L in E.
destruct(FLOOKUP(locals x)(strlit "i"))as[[[i]| | ]|]eqn:I;try discriminate E.
exists i;split;[exact I|].
change(Some(ValWord(if word_lo i len then n2w 1 else n2w 0))=Some(ValWord flag))in E.
rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n len));[assumption|injection E as <-;contradiction].
Qed.
Lemma scan_iteration_origin {F}(x u:state 64 F) q out len:
code x=guest_table ->has_word x account_output_key out ->eval x balance_length=Some(ValWord len) ->
reached balance_scan x q u ->lane_store q=true ->exists entry i,code entry=guest_table /\reached scan_body entry q u /\
has_word entry account_output_key out /\eval entry balance_length=Some(ValWord len) /\
has_word entry(strlit "i")i /\w2n i<w2n len.
Proof.
remember(clock x)as k;revert x Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros x -> C Out Len At Mark;rewrite(proj1 decoder_scan_shape)in At.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- match goal with G:eval _ scan_test=_,NZ:_<>n2w 0 |- _=>
destruct(scan_live _ _ _ Len G NZ)as(i & I & Small) end.
exists (dec_clock x),i;split;[exact C|];split;[exact More|split;[exact Out|split;[exact Len|split;[exact I|exact Small]]]].
- lazymatch goal with E:evaluate(scan_body,dec_clock ?st)=(?r,?z),Good:?r=None \/?r=Some panSem.Continue |- _=>
assert(Sm:clock z<clock st) by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in *;lia);
assert(Flow:resumes r) by(destruct Good as[->| ->];exact Logic.I);
destruct decoder_scan_shape as(Shape & _ & F1 & Fo & _);
rewrite <-Shape in More;
refine(IH (clock z) Sm z eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ E) C) _ _ More Mark);
[unfold has_word;rewrite(framed_sound _ _ Fo _ _ _ E Flow);exact Out|
rewrite(read_balance_length (dec_clock st) z (framed_sound _ _ F1 _ _ _ E Flow));exact Len] end.
Qed.
Lemma position_value {F}(s:state 64 F) len i:
eval s balance_length=Some(ValWord len) ->has_word s(strlit "i")i ->
eval s position_expr=Some(ValWord((len-n2w 1)-i)%w).
Proof. intros L I;cbn[position_expr eval extra.OPT_MMAP];rewrite L,I;reflexivity. Qed.
Lemma position_fits len i: w2n i<w2n len -> w2n len<=32 ->w2n(((len-n2w 1)-i):word 64)%w<32.
Proof.
intros LT B;assert(P:w2n(len-n2w 1)%w=w2n len-1) by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
Lemma lane_value {F}(s:state 64 F) out pos:
has_word s account_output_key out ->has_word s(strlit "pos")pos ->
eval s lane_expr=Some(ValWord(out+n2w(8+(w2n pos/8)*8))%w).
Proof.
intros D P;cbn[lane_expr eval extra.OPT_MMAP];rewrite D,P.
change(Some(ValWord(out+(n2w 8+(word_lsr pos 3*n2w 8+n2w 0)))%w)=Some(ValWord(out+n2w(8+(w2n pos/8)*8))%w)).
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n(word_lsr pos 3))at 1;rewrite word_mul_n2w,word_add_n2w,w2n_lsr;reflexivity.
Qed.
End Qz982.

Module Qz983.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4b Qz63 Qz17 Qz7e Qz1d Qz1a3 Qz46b Qz5e2 Qz6c5 Qz46a Qz2f4 Qz31e Qz5e3 Qz31f Qz316 Qz43d Qz162 Qz19d Qz2b7 Qz31a.
Import Qz3 Qz46c Qz1 Qz43b Qz43c.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz975 Qz976 Qz65c Qz1b1 Qz4c1 Qz431 Qz8c Qz49 Qza1 Qza8 Qz2b8 Qz1a2 Qz4d Qz3e Qz39b.
Import asm.
Import lemmas.
Import panLang.
Import Qz46 Qz976 Qz5e4.
Import Qz977 Qz97b Qz97f Qz65c Qz4c1 Qz4bf Qz2c9.
Import asm.
Import panLang.

Import Qz2ff.
Import Qz982 Qz981 Qz980 Qz97f Qz46.
Lemma lane_decl_value {F} k sh e p(s t:state 64 F) q:
reached(Dec k sh e p)s q t ->lane_store q=true ->
exists v,eval s e=Some v /\reached p(set_var k v s)q t.
Proof.
intros At Mark;destruct(reach_first _ _ _ _ At)as[(Eq & _)|(a & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;eauto.
Qed.
Lemma lane_body_pointer {F}(s t:state 64 F) e out len i dst:
code s=guest_table ->has_word s account_output_key out ->w2n out+56<=scratchStart ->
eval s balance_length=Some(ValWord len) ->has_word s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->
reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->
w2n dst<scratchStart.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_ & Body & _ & _ & End).
rewrite Body in At.
destruct(lane_decl_value _ _ _ _ _ _ _ At eq_refl)as(pos & Pos & Mid).
rewrite(position_value s len i Len I)in Pos;injection Pos as <-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in *.
assert(O:has_word mid account_output_key out) by(unfold mid,account_output_key,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:has_word mid(strlit "pos")pos) by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(lane_decl_value _ _ _ _ _ _ _ Mid eq_refl)as(lp & Lp & Seq).
change(eval mid lane_expr=Some lp)in Lp;rewrite(lane_value mid out pos O P)in Lp;injection Lp as <-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in *.
assert(Ptr:has_word entry(strlit "lp")ptr) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,put_lane=Store(Var Local(strlit "lp"))rhs) by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(reach_first _ _ _ _ Seq)as[(Bad & _)|(a & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ More)as[(_ & Eq)|(a & z & Bad & _)];[symmetry;exact Eq|].
destruct Put as(rhs & Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(put_lane,_)=_ |- _=>
assert(Cz:code z=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C) end.
pose proof(excluded_reach _ _ no_nested_lane next_byte z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as <-.
assert(Small:w2n pos<32) by exact(position_fits len i Active Bound).
unfold ptr;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.
Theorem initialized_lane_room {F}(start s:state 64 F)p args b ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->Qz7e.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
decoder_lane_room(set_locals ls(dec_clock s)).
Proof.
intros M Base At Here Enter e u dst Visit Read.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
destruct(reached_balance_scan _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)
as(x & out & len & Cx & Scan & Out & Ext & Len & Bound).
destruct(scan_iteration_origin x u _ out len Cx Out Len Scan eq_refl)as(entry & i & Ce & In & O & L & I & Active).
exact(lane_body_pointer entry u e out len i dst Ce O Ext L I Active Bound In Read).
Qed.
End Qz983.

Module Qz984.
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
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd Qz973 Qz972 Qz974 Qz97f Qz19b Qz1c8 Qz97b Qz97e Qz983 Qz6de Qz97c.
Definition semantic_with_setter f:=semantic_query f ||bool_decide(f=strlit "htab_set").
Definition spatial_without_setter f:=account_writer f &&negb(semantic_with_setter f).
Example setter_account_frames:forallb(call_frame_check semantic_with_setter spatial_without_setter 12 10)account_queries=true.
Proof. vm_compute;reflexivity. Qed.
Theorem query_frame_with_setter input ctxt s0 k en addr initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 -> let start:=set_clock k s0 in
reached Qz1d.entry_call start dispatch_body en ->scratchStart<=w2n addr ->
(forall p args,calls_here p(strlit "htab_set")args ->preserves_invocation dispatch_body en (tracked_word addr initial)p(strlit "htab_set")args) ->
(forall p args,calls_here p(strlit "decode_account_from_leaf")args ->
preserves_invocation dispatch_body en (tracked_word addr initial)p(strlit "decode_account_from_leaf")args) ->
forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr initial) p f args.
Proof.
intros D start Root Floor Data Decode p f args Query Here.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
refine(checked_call_frame semantic_with_setter spatial_without_setter 12 dispatch_body en addr C initial _ _ 10 p f args
((proj1(forallb_forall _ _))setter_account_frames f Query) Here).
- intros q g xs Hash Call u b ls rt r t Visit Val Enter E Flow;unfold semantic_with_setter in Hash;apply orb_true_iff in Hash as[Hash|Setter].
2:{ apply bool_decide_spec in Setter;subst g;exact(Data q xs Call u b ls rt r t Visit Val Enter E Flow). }
unfold semantic_query in Hash;apply orb_true_iff in Hash as[Hash|Dec].
2:{ apply bool_decide_spec in Dec;subst g;exact(Decode q xs Call u b ls rt r t Visit Val Enter E Flow). }
apply bool_decide_spec in Hash;subst g.
exact(dispatch_hash_invocation_frame start en u t q xs b ls rt r M Base Root Visit Call Enter E Flow
(word_points_to addr initial) ltac:(intros a Eq;change(a=addr)in Eq;subst;exact Floor) Val).
- intros q u g xs b ls rt Visit Call Class Enter;pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
unfold spatial_without_setter in Class;apply andb_true_iff in Class as[Class NoHash].
destruct(account_data_split _ Class)as[Eq|[Eq|Other]].
+ subst g;assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u q xs b ls rt addr M Base G All Call Enter Floor).
+ subst g;destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) q u All)as(buf & Buf & End).
destruct Enter as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals ls(dec_clock u))buf addr Cu Buf ltac:(lia)).
+ unfold account_remaining in Other;apply existsb_exists in Other as(z & In & Eq);apply bool_decide_spec in Eq;subst z.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
* discriminate NoHash.
* discriminate NoHash.
* discriminate NoHash.
* exact(initialized_nibble_writes input ctxt s0 k _ _ _ _ _ _ _ addr D Root Visit Call Enter Floor).
Qed.
End Qz984.

Module Qz985.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz46b Qz153 Qzd9 Qz1d Qz1 Qz196 Qz50 Qz843.
Open Scope N_scope.

Local Abbreviation root := Qz1d.entry_call.
Local Abbreviation truncate := (function_body guestFn_htab_truncate).
Local Abbreviation rollback := (function_body guestFn_rollback_child_access).
Definition storage_tail := Seq (trunc_call 176 272) (panLang.Return (panLang.Const (n2w 0))).
Definition named_truncate (f:funname) := bool_decide (f=strlit "htab_truncate").
Definition truncate_site (p:prog 64) := match p with
| Call _ f _ | DecCall _ _ f _ _ => named_truncate f
| _ => false end.
Definition truncate_header (p:prog 64) := match p with
| Dec a One _ (Seq (While (Cmp Lower (Var Local b) _) _) (panLang.Return _)) =>
bool_decide (a=strlit "stride" /\ b=strlit "n")
| _ => false end.
Definition rollback_part (p:prog 64) := match p with
| Seq (Call _ f _) (panLang.Return _) => named_truncate f
| _ => truncate_site p end.

Example truncate_call_catalogue :
guest_sites truncate_site root = [trunc_call 168 264; trunc_call 176 272].
Proof. vm_compute;reflexivity. Qed.
Example truncate_entry_checks :
forallb (declaration_origin truncate_header named_truncate) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent truncate_header (fun _=>false)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example rollback_parent_catalogue :
guest_sites (immediate_mark rollback_part) root = [rollback;storage_tail].
Proof. vm_compute;reflexivity. Qed.
Example rollback_part_checks :
forallb (declaration_origin rollback_part (fun _=>false)) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent rollback_part (immediate_mark rollback_part)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque guest_table evaluate.
Lemma rollback_part_parent {F} (start s:state 64 F) p :
code start=guest_table -> reached root start p s -> rollback_part p=true ->
exists q u, reached root start q u /\ child_run q u p s /\ (q=rollback \/ q=storage_tail).
Proof.
intros Code At Part. destruct rollback_part_checks as [Decl Parents].
destruct (reached_incoming rollback_part (immediate_mark rollback_part) (fun _=>false)
Decl Parents root start s p Code eq_refl eq_refl At Part)
as (q & u & R & Edge & [Mark|(f & args & ls & rt & Bad & _)]).
2: discriminate Bad.
pose proof (reached_selected _ _ _ _ _ Code R Mark) as Found.
rewrite rollback_parent_catalogue in Found. exists q,u;split;[exact R|split;[exact Edge|]]. destruct Found as [<-|[<-|[]]];auto.
Qed.

Lemma reached_storage_tail {F} (start s:state 64 F) :
code start=guest_table -> reached root start storage_tail s ->
exists u, reached root start rollback u /\ evaluate (trunc_call 168 264,u)=(None,s).
Proof.
intros Code At. destruct (rollback_part_parent start s storage_tail Code At eq_refl)
as (q & u & Parent & Edge & [->| ->]); inversion Edge;subst; eauto.
Qed.

Definition rollback_prefix {F} (start caller:state 64 F) (table_slot saved_slot:N) :=
(table_slot=168 /\ saved_slot=264 /\ reached root start rollback caller) \/
(table_slot=176 /\ saved_slot=272 /\
exists before, reached root start rollback before /\ evaluate (trunc_call 168 264,before)=(None,caller)).

Lemma reached_truncate_call {F} (start caller:state 64 F) site :
code start=guest_table -> reached root start site caller -> truncate_site site=true ->
exists ti ni, site=trunc_call ti ni /\ rollback_prefix start caller ti ni.
Proof.
intros Code R Mark. pose proof (reached_selected _ _ _ _ _ Code R Mark) as Found.
rewrite truncate_call_catalogue in Found.
destruct Found as [<-|[<-|[]]].
- exists 168,264;split;[reflexivity|left;repeat split].
destruct (rollback_part_parent start caller _ Code R eq_refl)
as (q & u & At & Edge & [->| ->]); inversion Edge;subst;assumption.
- exists 176,272;split;[reflexivity|right;repeat split].
destruct (rollback_part_parent start caller _ Code R eq_refl)
as (q & u & At & Edge & [->| ->]); inversion Edge;subst.
eapply reached_storage_tail;eassumption.
Qed.

Example truncate_decl : FLOOKUP guest_table (strlit "htab_truncate") =
Some ([(strlit "t",One);(strlit "n",One)],(truncate,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma child_load_binding {F} (s:state 64 F) off v :
eval s (child_gas_load off)=Some v -> exists child,has_word s (strlit "child") child.
Proof.
unfold child_gas_load;cbn [eval extra.OPT_MMAP].
destruct (FLOOKUP (locals s) (strlit "child")) as [[[child]| | ]|] eqn:C;try discriminate.
intro;exists child;exact C.
Qed.

Lemma child_load_contents {F} (s:state 64 F) child off value :
has_word s (strlit "child") child -> eval s (child_gas_load off)=Some value ->
memaddrs s (child+n2w off)%w /\ value=ValWord (load_table (memory s) child off).
Proof.
intros C E. change (eval s (panLang.Load One (increment (strlit "child") (n2w off)))=Some value) in E.
cbn [eval] in E;rewrite (increment_eval s _ _ _ C) in E.
cbn [mem_load mem_load_f ValWord is_wf_shape] in E.
destruct (classical_dec _) as [Dom|];[|discriminate E].
rewrite (loaded_word (memory s) (child+n2w off)%w) in E. injection E as <-;auto.
Qed.

Theorem reached_truncate_operands {F} (start entry:state 64 F) :
code start=guest_table -> reached root start truncate entry ->
exists caller child ti ni,
rollback_prefix start caller ti ni /\ reached root start (trunc_call ti ni) caller /\
has_word caller (strlit "child") child /\
memaddrs caller (child+n2w ti)%w /\ memaddrs caller (child+n2w ni)%w /\
memory entry=memory caller /\
has_word entry (strlit "t") (load_table (memory caller) child ti) /\
has_word entry (strlit "n") (load_table (memory caller) child ni).
Proof.
intros Code R. destruct truncate_entry_checks as [Decl Parents].
destruct (reached_incoming truncate_header (fun _=>false) named_truncate Decl Parents
root start entry truncate Code eq_refl eq_refl R eq_refl)
as (site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold named_truncate in Name;apply bool_decide_spec in Name;subst f.
assert (Mark:truncate_site site=true).
{ destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct (reached_truncate_call start caller site Code At Mark) as(ti & ni & -> & Prefix).
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn [extra.OPT_MMAP] in Args.
destruct (eval caller (child_gas_load ti)) as [tab|] eqn:T;[|discriminate].
destruct (eval caller (child_gas_load ni)) as [saved|] eqn:N;[|discriminate].
injection Args as <-. destruct (child_load_binding caller ti tab T) as(child & C).
destruct (child_load_contents caller child ti tab C T) as(Dt & ->).
destruct (child_load_contents caller child ni saved C N) as(Dn & ->).
unfold lookup_code in Lookup;rewrite (path_code _ _ Code _ _ At),truncate_decl in Lookup.
destruct (_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists caller,child,ti,ni;repeat split;assumption.
Qed.
End Qz985.

Module Qz986.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz1 Qz985 Qz1d Qz7e Qz17 Qz84f Qz84c Qz843 Qz837 Qz16a.
Open Scope N_scope.

Definition active_rollback_calls {F}(start:state 64 F):=forall caller child ti ni entry,
rollback_prefix start caller ti ni ->has_word caller(strlit "child")child ->
reached Qz1d.entry_call start(function_body guestFn_htab_truncate)entry ->
memory entry=memory caller ->
let m:=memory caller in let tab:=load_table m child ti in let saved:=load_table m child ni in
has_word entry(strlit "t")tab ->has_word entry(strlit "n")saved ->
w2n saved<w2n(load_table m tab 24) ->load_table m tab 56<>n2w 0 ->
(exists fuel depth n,rollback_pass_bound fuel depth m tab saved=Some n /\ N.of_nat n<=2^64) \/
nonroot_repairs (function_body guestFn_htab_truncate) entry.

Theorem active_rollback_budget {F}(start:state 64 F):
code start=guest_table ->active_rollback_calls start ->
reached_budget Qz1d.entry_call start(function_body guestFn_htab_truncate)(8+truncate_cost(2^64)).
Proof.
intros Code Active s r t k At Map Run Done Work.
destruct(reached_truncate_operands start s Code At) as(c & child & i & j & Prefix & Call & Ch & _ & _ & Mem & T & N).
set(tab:=load_table(memory c)child i) in *;set(saved:=load_table(memory c)child j) in *.
assert(Replay:forall fuel depth n,rollback_pass_bound fuel depth(memory c)tab saved=Some n ->
N.of_nat n<=2^64 ->k<=8+truncate_cost(2^64)).
{ intros fuel depth n Calc Cap;rewrite <-Mem in Calc.
pose proof(computed_rollback_function s t tab saved fuel depth r k n Map T N Calc Run Done Work)as B.
unfold rollback_function_quote,truncate_cost in *;lia. }
destruct(w2n(load_table(memory c)tab 24)<=?w2n saved) eqn:Paid.
- apply(Replay O O O);[cbn [rollback_pass_bound];rewrite Paid;reflexivity|cbn;lia].
- destruct(classical_dec(load_table(memory c)tab 56=n2w 0))as[Empty|Live].
+ apply(Replay 1%nat O 1%nat);[cbn [rollback_pass_bound];rewrite Paid,Empty;reflexivity|cbn;lia].
+ apply N.leb_gt in Paid.
destruct(Active c child i j s Prefix Ch At Mem T N Paid Live)as[(fuel & depth & n & Calc & Cap)|Repairs].
* exact(Replay fuel depth n Calc Cap).
* exact(rooted_function_budget _ _ Repairs s r t k (reached_root _ _) Map Run Done Work).
Qed.
End Qz986.

Module Qz987.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz521.
Import alignment.
Lemma relocation_memory_outside_heap {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ aligned 3 next /\ (forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_exact_next key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
as (u & fin & next & Exact & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert (U:has_word u (strlit "t") tab /\ growth_locals u cap stride /\ has_word u (strlit "ncap") (n2w(2*cap)) /\ has_word u key heap).
{ destruct Loc as (Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct (decide P) end;congruence. }
destruct U as (Tu & Locu & Nu & Dest).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert (Room:w2n heap+(cap+1)*d<=dimword 64) by (pose proof(w2n_lt next);nia).
destruct (copy_call_range u v (Var Local key) (table_arg off) _ heap ((cap+1)*d) Cu Dest (grow_amount_eval _ _ _ _ (proj1 Locu) (Width _ Locu)) Small Room Copy) as (Lv & Outside).
assert (Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tu).
assert (Dv:has_word v key heap) by (unfold has_word;rewrite Lv;exact Dest).
destruct (return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct (stored_word _ _ _ (Var Local key) _ _ (increment_eval v _ _ (n2w off) Tv) Dv Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert (Tw:has_word w (strlit "t") tab) by (unfold has_word;rewrite Lw;exact Tv).
assert (Locw:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert (Nw:has_word w (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lw,Lv;exact Nu).
assert (Hw:heap_ptr_at w next) by (unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert (Cw:code w=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold growth_stage_entry;repeat first [assumption|solve [lia]|split]|].
split;[exact Space|split;[exact Slot|split;[rewrite Exact;apply aligned_align|split;[|auto]]]].
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(destruct Low;[left;lia|right;nia]);rewrite Mu;reflexivity.
Qed.
End Qz987.

Module Qz988.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Import Qz57a Qz57c.
Import Qz39b.
Import Qz645 Qz987.
Theorem grow_arrays_external {F}(s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold grow_arrays in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_outside_heap (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as(nodes & w & fin & Ew & KRoom & _ & _ & KeepK & R1 & F1).
destruct(relocation_memory_outside_heap (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as(order & x & z & Ex & NRoom & _ & _ & KeepN & R2 & F2).
destruct(relocation_memory_outside_heap (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as(stop & y & last & Ey & ORoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as End.
rewrite <-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try (apply Apart;unfold growth_header_offset;tauto);lia.
Qed.
Theorem grow_preserves_external {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grow_arrays_external st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz988.

Module Qz989.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Import Qz580 Qz15c.
Import Qz640.
Import Parameters SourceSemantics.
Import Qz328 Qz558 Qz553 Qz594 Qz595 Qz54c Qz560 Qz641.
Import Qz183 Qz642 Qz57d Qz599 Qz59c Qz186 Qz53e.
Import Qz643 Qz5c5 Qz5bb Qz17c.

Import Qz54d Qz181 Qz598 Qz4c.
Import Qz15e Qz180.
Import Qz645 Qz644 Qz17f Qz5d2 Qz64.
Import Qz988.
Lemma grow_call_external {F}(s t:state 64 F) tab heap cap stride idx:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 64 idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
leaf_table_slot t tab 64 idx /\(forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim (Dc & Cap) (Ds & Str) (Dn & Idx) Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
split.
- split;[change(memaddrs mid (tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn|].
pose proof(grow_header_result en mid tab heap cap stride 64 ret ltac:(auto) Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body) as Keep.
change(gas_cell mid tab 64=panSem.Word idx);change(gas_cell mid tab 64=gas_cell en tab 64) in Keep;exact(eq_trans Keep Idx).
- exact(grow_preserves_external en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem node_allocation_external {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n heap_limit<=w2n cell) ->
(forall off,(growth_header_offset off \/ off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w) by(apply Apart;right;reflexivity).
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord next) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (Test:eval two grow_node_test=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next)) as [Grow|No].
- change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_external two u tab heap cap stride next Code T2 Hp Low Lim (conj Dc C) (conj Ds S) (conj Dn Nv) Fit Large Guard) as(Slot & Frame).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
exact(eq_trans(finish_node_footprint u finish tab next ret Tu Slot End cell Dist)(Frame cell Below (fun off H=>Apart off (or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u)) in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(finish_node_footprint two finish tab next ret T2 (conj Dn Nv) End cell Dist).
Qed.
End Qz989.

Module Qz98a.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz556.
Import Qz646 Qz547 Qz5c7 Qz5c8 Qz5bb.
Import Qz544 Qz5ab Qz519 Qz5ca Qz563.
Import Qz647 Qz649 Qz638 Qz39b.
Import Qz645 Qz989.
Theorem growing_internal_high {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (exists ns ord,array_ranges tab ns ord (2*cap) /\w2n heap<=w2n ns /\leaf_table_slot t tab 40 ns) /\
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.


assert (Fit:growth_fits cap stride /\ allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros d [->|[->| ->]];change (dimword 64) with 18446744073709551616;nia. }
destruct Fit as [Fit Large].
assert(Slots:growth_leaf_slots entry tab size pos) by (split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(grown_node_table_layout entry z tab heap idx size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n idx));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
pose proof Lz as (Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_effect pre fin tab ns idx bit ret Tp (bind_same _ _ _) Bp Ns Tail) as(Id & Domains & Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_ & _ & Space & _);lia|split].
+ change(memaddrs fin (tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ pose proof(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(_ & _ & Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros cell High;transitivity(memory pre cell).
+ change(memory fin cell=memory pre cell);rewrite Writes,initialized_word_elsewhere;[reflexivity|].
apply(outside_array_excludes_node tab ns ord (2*cap) idx cell Range ltac:(lia));right;destruct Range as(_ & NR & OR);lia.
+ apply(node_allocation_external entry z tab heap cap stride idx _ (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node cell (or_intror High)).
intros off A E;apply(f_equal w2n)in E;unfold growth_header_offset in A;rewrite frame_slot_offset in E by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qz98a.

Module Qz98b.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.
Import Qz5b9 Qz5a9 Qz598 Qz560 Qz561 Qz599.
Import Qz59a Qz189 Qz5bb Qz5bc.
Import Qz5ca Qz5c7.
Import Qz649 Qz64a Qz638 Qz39b Qz648.
Import Qz64b Qz557 Qz64c Qz5d2.
Import Qz98a Qz5c8.
Theorem internal_resize_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_high entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & (ns & ord & Range & After & Ns) & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
intros cell High;transitivity(memory pre cell).
- assert(NodeOut:outside_array cell ns ((2*cap+1)*32)) by(right;destruct Range as(_ & NR & OR);lia).
eapply(relink_outside_regions pre fin tab ns ord (2*cap) ni nl n p ret cell Range ltac:(intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia) NodeOut ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].

- exact(Frame cell High).
Qed.
Theorem edge_pair_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros cell High;transitivity(memory pre cell).
- assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_high pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell High).
- apply(unused_leaf_outside_table entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia) Pos Lay Call);right;change(w2n heap_limit)with 2952790016 in High;lia.
Qed.
End Qz98b.

Module Qz98c.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba Qz5a9 Qz599 Qz58e Qz598 Qz561.
Import Qz5bb Qz5bd.
Import Qz5cb Qz5c7.
Import Qz64d Qz64b Qz39b Qz638.
Import Qz98b.
Theorem searched_pair_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell High;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite <-Final,<-Fr.
assert(Hpu:heap_ptr_at u heap) by(change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u) by(change(mapped(state_frame u));rewrite Fr;exact M).
destruct(N.lt_ge_cases(w2n next)cap)as[Free|Edge].
- apply(allocated_pair_outside u fin tab keys nodes order pos size stride cap next i p d value ret LayU ltac:(lia) Pos BN BP Mu Tu Du Vu I P Tail);right;change(w2n heap_limit)with 2952790016 in High;lia.
- exact(edge_pair_high u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min ltac:(lia) Pos BN BP Mu Tu Du Vu I P Tail cell High).
Qed.
End Qz98c.

Module Qz98d.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5cc Qz5c7 Qz5ca.
Import Qz64e Qz64b Qz649 Qz64f Qz5c4 Qz39b Qz638.
Import Qz98c.
Theorem comparison_high_cell {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
intros cell High;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(existing_value_keeps_cell pre fin nodes leaf value (Some(panSem.Return ret)) cell).
+ apply(header_read_at pre tab 40 nodes);[unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ intro Eq;apply(outside_array_excludes_node tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia) ltac:(right;destruct Range as(_ & NR & OR);lia));exists 8;split;[cbn;tauto|exact Eq].
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros cell High;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
exact(searched_pair_high pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) Side Opp Path New cell High).
Qed.
Theorem public_set_high_cell {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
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
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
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
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros cell High;change(memory last cell=memory(state_frame s)cell);rewrite <-F0.
apply(comparison_high_cell st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact High.
Qed.
End Qz98d.

Module Qz98e.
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
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd Qz973 Qz972 Qz974 Qz97f Qz19b Qz1c8 Qz97b Qz97e Qz983 Qz6de Qz97c.
Import Qz162 Qz4b Qz98d Qz681 Qz67a Qz5c9 Qz6af Qz5c4 Qz5c5.
Definition bounded_setter_table {F}(s:state 64 F)(tab:word 64):=exists hp limit size stride,
heap_ptr_at s hp /\w2n tab+88<=w2n limit /\w2n limit<=w2n hp /\w2n hp<=w2n heap_limit /\table_key_width size /\
(empty_owned_table s limit tab size stride no_segments \/live_heap_table s limit tab size stride).
Lemma bounded_setter_high {F}(s t:state 64 F)field holder tab key addr r:
mapped s ->field_table_entry s field holder tab key ->bounded_setter_table s tab ->w2n heap_limit<=w2n addr ->
evaluate(function_body guestFn_htab_set,s)=(r,t) ->finish_or_error r ->memory t addr=memory s addr.
Proof.
intros M Fields (hp & limit & size & stride & H & Fit & Floor & Hi & W & Shape) High E Done.
destruct(setter_completed_return s t r (proj1 M) E Done)as(rv & ->).
unfold field_table_entry in Fields;destruct(table_source field)as[[g off]name];destruct Fields as(_ & _ & _ & T & K & V).
destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _)|(ks & ns & ord & half & pos & next & R & Range & Count & Min & _)].
- apply(empty_setter_outside s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay E);right;lia.
- exact(public_set_high_cell s t tab hp ks ns ord pos size stride (2*half) next _ key rv R (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) H ltac:(lia) Hi M T V K W E addr High).
Qed.
End Qz98e.

Module Qz98f.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a Qz66d.
Import Qz67e Qz681 Qz660.
Import Qz69b.
Section UnionFootprint.
Context {F:Type}(initial start:state 64 F)(src dst:word 64)(size stride lanes:N)(segments:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz1d.entry_call initial union_body start.
Hypothesis S:has_word start(strlit "src")src.
Hypothesis D:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End UnionFootprint.
End Qz98f.

Module Qz990.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Definition segment_coverage (small large:word 64->N->Prop):=
forall b len a,small b len ->contained_word b len a ->exists c n,large c n /\contained_word c n a.
Lemma source_cover {F}(s:state 64 F) src size small large:
source_view src size small s ->segment_coverage small large ->source_view src size large s.
Proof.
intros View Cover t Dom Same.
destruct(View t Dom ltac:(intros b n a H A;destruct(Cover b n a H A) as(c & len & C & W);exact(Same c len a C W))) as(cnt & Count & Rows).
exists cnt;split;[exact Count|];intros i I.
destruct(Rows i I) as(ks & stride & ord & leaf & K & S & O & V & Fits & Words).
exists ks,stride,ord,leaf;repeat first[split;[assumption|]|exact Fits].
intros a W;destruct(Words a W) as(b & n & B & A);exact(Cover b n a B A).
Qed.
Theorem empty_source_view {F}(s:state 64 F) src size (segments:word 64->N->Prop):
w2n src+88<=dimword 64 ->leaf_table_slot s src 24 (n2w 0) ->
(exists b n,segments b n /\contained_word b n (src+n2w 24)%w) ->source_view src size segments s.
Proof.
intros Fit [D V] (b & n & B & A) t Dom Same;exists(n2w 0);split.
- split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite(Same b n _ B A);exact V].
- intros i I;change(w2n i<0) in I;lia.
Qed.
Theorem allocated_source_view {F}(s:state 64 F) src ks ns ord size stride lanes cap pos next segments:
ready_routed_table s src ks ns ord size stride cap pos next ->w2n next<=cap ->aligned 3 ks ->stride=8*lanes ->
segment_coverage(table_segment src ks ns ord cap stride)segments ->source_view src size segments s.
Proof.
intros R Nx Al St Cov;eapply source_cover;[|exact Cov].
apply(routed_source_view s src ks ns ord size stride lanes cap pos next _ R Nx Al St);unfold table_segment;auto.
Qed.
End Qz990.

Module Qz991.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Definition table_cell tab ks ns ord cap stride (a:word 64):=
exists b len,table_segment tab ks ns ord cap stride b len /\contained_word b len a.
Definition routed_table_assertion {F}(st:state 64 F) (tab ks ns ord:word 64) (size stride lanes cap:N) (pos next:word 64)
(Nx:w2n next<=cap)(Al:aligned 3 ks)(Step:stride=8*lanes)(Width:table_key_width size):heap_assertion.
Proof.
refine {|cells:=table_cell tab ks ns ord cap stride;
holds:=fun mem=>ready_routed_table (set_memory mem st) tab ks ns ord size stride cap pos next|}.
intros m m' Same R;apply(frame_routed_table (set_memory m st)(set_memory m' st) tab ks ns ord size stride lanes cap pos next R Nx Al Step Width eq_refl eq_refl).
intros b len a Reg Word;apply Same;exists b,len;auto.
Defined.
End Qz991.

Module Qz992.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Local Abbreviation new_body := (function_body guestFn_htab_new).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Definition record_table_load name off:exp 64:=panLang.Load One(global_field name(n2w off)).
Definition direct_union off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[record_table_load(strlit "bs")off;record_table_load(strlit "ts")off].
Definition direct_union_order:list N:=[24;8;40;16;48].
Definition after_direct_unions:=match function_body guestFn_merge_tx_into_block with
Seq _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))=>tail|_=>panLang.Skip end.
Example installed_union_order:function_body guestFn_merge_tx_into_block=
fold_right(fun off tail=>Seq(direct_union off)tail)after_direct_unions direct_union_order.
Proof. reflexivity. Qed.
Lemma record_table_loaded {F}(s:state 64 F) name base off tab:
FLOOKUP(globals s)name=Some(ValWord base) ->leaf_table_slot s base off tab ->
eval s(record_table_load name off)=Some(ValWord tab).
Proof.
intros G (D & H);change(eval s(gas_load name off)=Some(ValWord tab)).
apply(read_stored_scalar s (gas_addr name off) _ tab (gas_address_eval s _ base off G) D H).
Qed.
Lemma direct_union_return {F}(s t:state 64 F) off bs ts src dst:
code s=guest_table ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
leaf_table_slot s bs off dst ->leaf_table_slot s ts off src ->evaluate(direct_union off,s)=(None,t) ->
exists en finish ret,child_run(direct_union off)s union_body en /\
has_word en(strlit "dst")dst /\has_word en(strlit "src")src /\state_frame en=state_frame s /\
evaluate(union_body,en)=(Some(panSem.Return ret),finish) /\state_frame t=state_frame finish.
Proof.
intros Code B T Dest Source Run;destruct(returning_local_call s t None _ _ Run) as(p & ls & sh & ret & fin & Enter & E & Frame & _).
pose proof Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP] in Args;rewrite(record_table_loaded s _ bs off dst B Dest),(record_table_loaded s _ ts off src T Source) in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,union_decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?x)=_=>exists x,fin,ret end;split;[eapply called_run;exact Enter|].
repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End Qz992.

Module Qz993.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Definition mark_read_call off key:prog 64:=Call(Some(None,None))(strlit "htab_set")
[record_table_load(strlit "ts")off;Var Local(strlit key);panLang.Const(n2w 1)].
Definition after_account_mark body:=match body:prog 64 with Seq _ tail=>tail|_=>Skip end.
Example installed_account_marks:
function_body guestFn_get_account_optional=Seq(mark_read_call 8 "addr")(after_account_mark(function_body guestFn_get_account_optional)) /\
function_body guestFn_get_pre_state_account_optional=Seq(mark_read_call 8 "addr")(after_account_mark(function_body guestFn_get_pre_state_account_optional)).
Proof. split;reflexivity. Qed.
Lemma returning_mark_read {F}(s t:state 64 F) off name base src key:
code s=guest_table ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) ->
leaf_table_slot s base off src ->has_word s(strlit name)key ->evaluate(mark_read_call off name,s)=(None,t) ->
exists en fin ret,has_word en(strlit "t")src /\has_word en(strlit "key")key /\has_word en(strlit "value")(n2w 1) /\
state_frame en=state_frame s /\evaluate(setter,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros C G Cell Key Run;destruct(returning_local_call s t None _ _ Run) as(p & ls & sh & ret & fin & (vs & Args & Lookup & Tick) & E & Frame & _).
cbn [extra.OPT_MMAP] in Args;rewrite(record_table_loaded s _ base off src G Cell) in Args.
change(eval s(Var Local(strlit name))) with (FLOOKUP(locals s)(strlit name)) in Args.
unfold has_word in Key;rewrite Key in Args;cbn [eval] in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>exists st,fin,ret end;repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End Qz993.

Module Qz994.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Definition block_mark_call:=Call(Some(None,None))(strlit "htab_set")(table_arguments block_reads).

Lemma returning_block_mark {F}(s t:state 64 F) owner tab ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists en fin v key,state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word s(strlit "addr")key /\has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return v),fin).
Proof.
intros C Bs Slot Run.
change(evaluate(Seq block_mark_call (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence block_mark_call _ _ _ _ eq_refl Run)as(u & Mark & Done).
rewrite evaluate_eqn in Done;injection Done as _ <-.
destruct(returning_local_call s u None _ _ Mark)as(p & ls & sh & v & fin & Enter & Body & Exit & _).
destruct(account_setter_entry s block_reads p ls sh C Enter)as(-> & h & actual & key & Fields & Addr).
set(en:=set_locals ls(dec_clock s))in *.
change(field_table_entry en block_reads h actual key)in Fields;pose proof Fields as(G & Dom & Cell & T & K & V).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord h))in G;rewrite Bs in G;injection G as <-.
change(gas_cell s owner 72=panSem.Word actual)in Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
exists en,fin,v,key;exact(conj eq_refl(conj Exit(conj Addr(conj T(conj K(conj V Body)))))).
Qed.
Theorem empty_block_read_frame {F}(s t:state 64 F) owner tab frontier size stride ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->
empty_owned_table s frontier tab size stride no_segments ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\live_heap_table t frontier tab size stride /\
forall a,w2n frontier<=w2n a ->memory t a=memory s a.
Proof.
intros M Bs Slot Empty Run.
destruct(returning_block_mark s t owner tab ret (proj1 M) Bs Slot Run)as(en & fin & v & key & Entry & Exit & _ & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(empty_owned_table(state_frame s)frontier tab size stride no_segments)in Empty;rewrite <-Entry in Empty.
destruct Empty as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *.
destruct(empty_table_set_ready en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word(n2w 1))v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Body)as(Gl & Ready).
split;[change(globals(state_frame t)=globals s);rewrite Exit,<- (f_equal (@globals _ _) Entry:globals en=globals s);exact Gl|split].
- change(live_heap_table(state_frame t)frontier tab size stride);rewrite Exit.
exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact(singleton_ready_routed fin tab ks ns ord size stride cap ltac:(unfold cap;lia) Ready)|].
change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in *;repeat split;assumption||lia.
- intros a Bound;change(memory(state_frame t)a=memory s a);rewrite Exit,<- (f_equal (@memory _ _) Entry:memory en=memory s).
exact(empty_setter_outside en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap _ v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Body a (or_intror (N.le_trans _ _ _ End Bound))).
Qed.
End Qz994.

Module Qz995.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz993 Qz2a0.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition system_after_new:=match function_body guestFn_process_unchecked_system_transaction with Seq _ q=>q|_=>Skip end.
Definition fresh_tx_call:prog 64:=Call(Some(None,None))(strlit "state_fresh_tx")[].
Lemma unary_return_entry {F}(s t:state 64 F) bind sh fn key tail callee psh val ret:
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->has_word s key val ->
evaluate(DecCall bind sh fn [Var Local key]tail,s)=(Some(panSem.Return ret),t) ->
exists en fin v,has_word en(strlit "addr")val /\state_frame en=state_frame s /\evaluate(callee,en)=(Some(panSem.Return v),fin).
Proof.
intros Decl K Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & p & ls & rt & v & z & u & Args & Lookup & Entry & _).
cbn [extra.OPT_MMAP eval] in Args;unfold has_word in K;rewrite K in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Entry with evaluate(_,?st)=_=>exists st,z,v end;split;[reflexivity|split;[reflexivity|exact Entry]].
Qed.
End Qz995.

Module Qz996.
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
Import Qz2ff Qz88a Qz6b0 Qz889 Qz6b1 Qz6b3 Qz8c.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f []=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(excluded_entry fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(excluded_entry fresh_tx_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach fresh_tx_site init_only fresh_tx_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Theorem reached_fresh_tx_records {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.
End Qz996.

Module Qz997.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d Qz535.
Definition low_five (w:word 64):=w2n w mod 32.
Lemma low_five_nat n:low_five(n2w n)=n mod 32.
Proof.
unfold low_five;rewrite w2n_n2w;set(d:=dimword 64).
pose proof(N.div_mod n d ltac:(unfold d;discriminate)) as D.
replace n with (n mod d + ((n/d)*576460752303423488)*32) at 2 by(unfold d in *;change(dimword 64) with 18446744073709551616 in *;lia).
rewrite N.mod_add by lia;reflexivity.
Qed.
Lemma low_five_add (a b:word 64):low_five(a+b)%w=(low_five a+low_five b) mod 32.
Proof. unfold word_add;rewrite low_five_nat;unfold low_five;apply N.add_mod;lia. Qed.
Lemma low_five_stride (i:word 64):low_five(i*n2w 32)%w=0.
Proof. unfold word_mul;rewrite low_five_nat;change((w2n i*32)mod 32=0);apply N.mod_mul;lia. Qed.
End Qz997.

Module Qz998.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Import Qz163 Qza5 Qz49.
Import Qz522 Qz521.
Import Qz523 Qz997.
Import alignment.
Lemma aligned_heap_next_words p chunks:w2n p mod 8=0 ->w2n p+8*chunks+7<dimword 64 ->
w2n(heap_next p(n2w(8*chunks)))=w2n p+8*chunks.
Proof.
intros A Room;unfold heap_next;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64)) with 7.
change(dimword 64) with 18446744073709551616 in *;change(2^3) with 8;rewrite !N.mod_small by lia.
pose proof(N.div_mod(w2n p)8 ltac:(lia));pose proof(N.div_mod(w2n p+(8*chunks+7))8 ltac:(lia));pose proof(N.mod_lt(w2n p+(8*chunks+7))8 ltac:(lia));lia.
Qed.
End Qz998.

Module Qz999.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem first_mark_keeps_later_row {F}(s t:state 64 F) owner hp src frontier dst stop first later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
88<=w2n owner -> w2n owner+72<=w2n src -> w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n heap_limit ->record_offset later+8<=72 ->
stored_record_table s owner src frontier first ->stored_record_table s owner dst stop later ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset first)name,s)=(None,t) ->
globals t=globals s /\stored_record_table t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff (Slot & Sh & First) (Field & Dh & Later) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)frontier src (record_key_size first)(record_stride first) no_segments)in First;rewrite <-Entry in First.
destruct First as(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(empty_table_set_ready en fin src (n2w 1) (record_key_size first)(record_stride first) ks ns ord
(n2w 0) cap (Word(n2w 1)) rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Lay Call)as(Gl & _).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord (n2w 0) (record_key_size first)(record_stride first) cap (n2w 1) hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) (proj2 Bound) ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-Entry;exact Gl|].
destruct Field as(D & WordAt);split.
- split;[rewrite Dom;exact D|]. unfold gas_cell;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+ exact WordAt.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(empty_header_transport s t stop stop dst _ _ _ Later (N.le_refl _) Dom).
intros off Small;unfold gas_cell;apply(Frame dst 88);try lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz999.

Module Qz99a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Definition init_then_block (p:prog 64):=match p with Seq (Call _ f _) _=>bool_decide(f=strlit "state_init")|_=>false end.
Definition init_and_tail:=match prefix_target init_then_block [] (function_body guestFn_run_attempt)with Some q=>q|_=>Skip end.
Definition initialized_attempt_tail:=match init_and_tail with Seq _ q=>q|_=>Skip end.
Definition after_init_name f:=negb(existsb(fun n=>bool_decide(f=strlit n))["state_init";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example initialized_tail_checked:
init_then_block init_and_tail=true /\ output_tail_floor_check initialized_attempt_tail=true /\
output_flow false initialized_attempt_tail=true /\checked_output_tails initialized_attempt_tail=true /\
keeps_key sk_key after_init_name initialized_attempt_tail=true /\
forallb(entry_ok sk_key after_init_name)(functions guestAst)=true /\
forallb(excluded_entry message_entry_observer Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz99a.

Module Qz99b.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Section Dominance.
Variables cut target:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint before_cut (p:prog 64):bool := cut p || (negb(target p) &&
match p with
|Seq a b|If _ a b=>before_cut a && before_cut b
|While _ b|Dec _ _ _ b=>before_cut b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>allowed f && before_cut b
|Call _ f _=>allowed f|_=>true end).
Definition cut_entry (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) ||before_cut(fst(snd(snd item))).
Hypothesis closed:forallb cut_entry(functions guestAst)=true.
Lemma cut_lookup fs f ps q sh:
forallb cut_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,sh)) ->
allowed f=true ->before_cut q=true.
Proof.
intros T D A.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E).
unfold cut_entry in T;cbn [fst snd]in T;rewrite A in T;exact T.
Qed.
Local Opaque guestAst.
Local Transparent guest_table.
Lemma called_before_cut {F}(s:state 64 F) f args b ls rt:
code s=guest_table -> Qz7e.entry_call s f args b ls rt ->allowed f=true ->before_cut b=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps [q sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold guest_table in D;exact(cut_lookup (functions guestAst) f ps q sh closed D A).
Qed.
Lemma before_cut_step {F} p (s:state 64 F) q t:code s=guest_table -> child_run p s q t ->
cut p=false ->before_cut p=true -> before_cut q=true.
Proof.
intros C Step Off H;destruct Step;try exact H;cbn [before_cut]in H;rewrite Off in H;
apply andb_true_iff in H as[_ H];try exact H.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;destruct(negb _);tauto.
- eapply called_before_cut;[exact C|eassumption|].
destruct kind as [[dst [[tag [k h]]|]]|];try exact H;apply andb_true_iff in H;tauto.
- eapply called_before_cut;[exact C|eassumption|];apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
Qed.
Theorem reached_cut {F} root(start:state 64 F)p s:
code start=guest_table ->before_cut root=true ->before_cut p=false ->reached root start p s ->
exists q u,cut q=true /\reached root start q u /\reached q u p s.
Proof.
intros C Init Bad At.
assert(All:forall q u,reached root start q u ->before_cut q=true \/
exists b v,cut b=true /\reached root start b v /\ reached b v q u).
{ intros q u Visit;induction Visit as[|a x b v Prefix IH Edge];[left;exact Init|].
destruct IH as[Safe|(cmd & en & K & From & Path)].
- destruct(cut a)eqn:K;[right;exists a,x;split;[exact K|split;[exact Prefix|eapply reached_child;[apply reached_root|exact Edge]]]|].
left;exact(before_cut_step _ _ _ _ (path_code _ _ C _ _ Prefix) Edge K Safe).
- right;exists cmd,en;split;[exact K|split;[exact From|eapply reached_child;eassumption]]. }
destruct(All _ _ At)as[Q|Passed];[congruence|exact Passed].
Qed.
End Dominance.

Definition tail_marker (p:prog 64):bool:=match p with
|Seq Skip (Dec k _ _ (Dec n _ _ _))=>bool_decide(k=strlit "txs") && bool_decide(n=strlit "ntx")
|_=>false end.
Definition system_packet_site (p:prog 64):bool:=match p with
|Seq (Call _ f _) _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Definition outside_names (bad:list mlstring) f:=negb(existsb(fun n=>bool_decide(f=n))bad).
Definition safe_before_init:=outside_names(map strlit
["execute_block";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example unique_initialized_tail:guest_sites tail_marker Qz1d.entry_call=[initialized_attempt_tail].
Proof. vm_compute;reflexivity. Qed.
Example system_tail_dominance_checked:
forallb(cut_entry tail_marker system_packet_site safe_before_init)(functions guestAst)=true /\
before_cut tail_marker system_packet_site safe_before_init Qz1d.entry_call=true /\
before_cut tail_marker system_packet_site safe_before_init system_incorporate_then_mark=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz99b.

Module Qz99c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz6b7 Qz6b6 Qz5da Qz191 Qz321 Qz6b5 Qz5d1 Qz4b Qz162 Qz40a Qz51 Qz2f5 Qz319 Qz19d Qz46a Qz2ff Qza8 Qz2a0 Qz5e3 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_key_alloc:=match Qz6b5.journal_tail with Seq _ q=>q|_=>Skip end.
Definition starts_key_alloc (p:prog 64):=match p with Seq a _=>sk_alloc_mark a|_=>false end.
Example initializer_to_key:
prefix_target starts_key_alloc [] (function_body guestFn_state_init)=Some Qz6b5.journal_tail.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_initializer_key_floor {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)(strlit "sk_buf")=Some(ValWord buf) /\
allocated_through(w2n buf+64)(globals t).
Proof.
intros M Base Site Run.
destruct(checked_prefix_path _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u & last & Path & At & _ & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(final & E & Eq).
rewrite Run in E;injection E as <-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached Qz1d.entry_call start sk_alloc u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(source_selected_heap sk_alloc_mark (proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u sk_alloc M Base (buffer_alloc_selected _ _) Here)
as(hp & H & _ & Lim & _).
change(evaluate(Seq sk_alloc after_key_alloc,u)=(Some(panSem.Return ret),last))in Body.
destruct(returning_sequence sk_alloc after_key_alloc u last ret eq_refl Body)as(mid & A & Tail).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M At).
pose proof(mapped_preserved _ _ _ _ A Mu)as Mm.
pose proof(proj1 Mu)as C.
unfold sk_alloc,buffer_alloc in A;rewrite evaluate_eqn in A;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in A.
destruct(lookup_code(code u)(strlit "alloc")[ValWord(n2w 64)]) as[[p [ls rt]]|] eqn:L;[|discriminate A].
destruct(clock u=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock u))) as[[r|]fin] eqn:Allocate;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st fin (n2w 64) v C eq_refl Allocate)
as(buf & AtHeap & Room & Bound & -> & Mem & Globals)end.
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord buf))in AtHeap;rewrite H in AtHeap;injection AtHeap as <-.
exists hp;split.
- change(FLOOKUP(globals last)sk_key=Some(ValWord hp));rewrite(run_keeps_key _ _ sk_alloc_callees (after_key_alloc,set_global sk_key (ValWord hp)(set_locals(locals u)fin)) (proj1 Mm) (eq_refl:keeps_key sk_key Qz5da.writer_family after_key_alloc=true) _ _ Tail).
change(FLOOKUP(globals fin |+ (sk_key,ValWord hp))sk_key=Some(ValWord hp));rewrite FLOOKUP_UPDATE;reflexivity.
- refine(table_run_floor _ _ after_key_alloc _ _ eq_refl Mm _ Tail (or_intror(ex_intro _ ret eq_refl))).
exists(heap_next hp(n2w 64));split.
+ change(FLOOKUP(globals fin |+ (sk_key,ValWord hp))(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64))));rewrite FLOOKUP_UPDATE,Globals,FLOOKUP_UPDATE;reflexivity.
+ exact(conj(Room Lim)Bound).
Qed.
End Qz99c.

Module Qz99d.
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
Import Qz63 Qz191 Qz7e Qz49.
Definition witness_split:=function_body guestFn_ssz_split_var_list.
Definition nonempty_witness:=match witness_split with Seq _ q=>q|_=>panLang.Skip end.
Definition count_binding:=match nonempty_witness with Seq _ (Dec _ _ _ (Seq _ b))=>b|_=>panLang.Skip end.
Definition count_body:=match count_binding with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition count_read:=match count_binding with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition count_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "count")|_=>false end.
Definition split_return(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition result_pair:=panLang.RStruct[Var Local(strlit "arr");Var Local(strlit "count")]:exp 64.
Definition count_below bound (ret:panSem.v 64):=exists a c,ret=panSem.RStruct[a;ValWord c] /\w2n c<bound.
Definition offset_binding:=match nonempty_witness with Seq _ q=>q|_=>panLang.Skip end.
Definition offset_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "first")|_=>false end.
Definition offset_read:=match offset_binding with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition offset_tail:=match offset_binding with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition decoded_count_bound limit:=forall F(s:state 64 F) v,eval s offset_read=Some v ->
exists w,v=ValWord w /\w2n(word_lsr w 2)<limit.
Lemma nonempty_count_below {F}(s t:state 64 F) ret limit:decoded_count_bound limit ->
evaluate(nonempty_witness,s)=(Some(panSem.Return ret),t) -> count_below limit ret.
Proof.
intros Limit E;assert(P0:prefix_target offset_mark [] nonempty_witness=Some offset_binding) by reflexivity.
destruct(checked_prefix _ _ _ _ P0 _ _ _ _ _ (reached_root _ _) E) as(q & fin0 & _ & _ & Enter).
destruct(returned_decl (strlit "first") One offset_read offset_tail q fin0 ret Enter) as(raw & last0 & Raw & Tail & _).
destruct(Limit F q raw Raw) as(first & -> & Small).
assert(P:prefix_target count_mark [strlit "first"] offset_tail=Some count_binding) by reflexivity.
destruct(checked_prefix _ _ _ _ P _ _ _ _ _ (reached_root _ _) Tail) as(b & fin & _ & Kept & Dec).
assert(Fst:has_word b(strlit "first")first) by(unfold has_word;rewrite(Kept _ (or_introl eq_refl));apply bind_same).
destruct(returned_decl (strlit "count") One count_read count_body b fin ret Dec) as(value & z & Read & Body & _).
cbn [count_read count_binding nonempty_witness witness_split function_body guestFn_ssz_split_var_list body eval] in Read;rewrite Fst in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
assert(Q:prefix_target split_return [strlit "count"] count_body=Some(panLang.Return result_pair)) by reflexivity.
destruct(checked_prefix _ _ _ _ Q _ _ _ _ _ (reached_root _ _) Body) as(u & last & _ & Slots & Last).
assert(Count:FLOOKUP(locals u)(strlit "count")=Some(ValWord(word_lsr first 2))) by(rewrite(Slots _ (or_introl eq_refl));apply bind_same).
rewrite evaluate_eqn in Last;cbn [evaluate_body] in Last.
cbn [result_pair eval extra.OPT_MMAP option_map] in Last;destruct(FLOOKUP(locals u)(strlit "arr")) as[a|];[|discriminate Last].
rewrite Count in Last;cbn [option.OPTION_BIND] in Last;destruct(_<=?_) in Last;[injection Last as <- _|discriminate].
exists a,(word_lsr first 2);auto.
Qed.
Theorem witness_split_count_below {F}(s t:state 64 F) ret limit:0<limit ->decoded_count_bound limit ->
evaluate(witness_split,s)=(Some(panSem.Return ret),t) -> count_below limit ret.
Proof.
intros Pos Bound E;change(evaluate(Seq (If(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip) nonempty_witness,s)=(Some(panSem.Return ret),t)) in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))) as[[[w]| | ]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in E;apply(nonempty_count_below _ _ _ _ Bound E)].
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND] in E;destruct(_<=?_) in E;[injection E as <- _|discriminate].
exists(ValWord(n2w 0)),(n2w 0);split;[reflexivity|exact Pos].
Qed.
Import Qz757.
Lemma witness_offset_count_bound:decoded_count_bound (2^30).
Proof.
intros F s v E;destruct(installed_split_first F s v E) as(w & -> & Small).
exists w;split;[reflexivity|rewrite w2n_lsr;change(w2n w/4<1073741824);change(w2n w<4294967296) in Small;lia].
Qed.
End Qz99d.

Module Qz99e.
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
Import Qz63 Qz191 Qz7e Qz49.
Definition return_site (p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition bytes_validation:=match function_body guestFn_decode_bytes_list with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma bytes_validation_returns_split {F}(s t:state 64 F) value ret:
FLOOKUP(locals s)(strlit "r")=Some value ->
evaluate(bytes_validation,s)=(Some(panSem.Return ret),t) ->ret=value.
Proof.
intros R E.
assert(P:prefix_target return_site [strlit "r"] bytes_validation=Some(panLang.Return(Var Local(strlit "r")))) by reflexivity.
destruct(checked_prefix _ _ _ _ P bytes_validation s s t ret (reached_root _ _) E) as(b & last & _ & Slots & Run).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite(Slots _ (or_introl eq_refl)),R in Run;destruct(_<=?_) in Run;congruence.
Qed.
Lemma resolved_split_body f ps body sh (vs:list(panSem.v 64)) p ls rt :
FLOOKUP guest_table f=Some(ps,(body,sh)) ->lookup_code guest_table f vs=Some(p,(ls,rt)) ->p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence. Qed.
Lemma bytes_list_split_result {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists entry z:state 64 F,code entry=guest_table /\evaluate(function_body guestFn_ssz_split_var_list,entry)=(Some(panSem.Return ret),z).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(function_body guestFn_ssz_split_var_list,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(resolved_split_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst b.
lazymatch type of Tail with evaluate(_,?bound)=_=>assert(V:FLOOKUP(locals bound)(strlit "r")=Some val) by(cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(bytes_validation_returns_split bound last val ret V Tail) as -> end.
exists(set_locals ls(dec_clock s)),z;split;[exact C|exact Call].
Qed.
Import Qz99d.
Theorem decoded_witness_row_count {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists a n,ret=panSem.RStruct[a;ValWord(n2w n)] /\n<1073741824.
Proof.
intros C E;destruct(bytes_list_split_result s t ret C E) as(entry & z & _ & Split).
destruct(witness_split_count_below entry z ret (2^30) eq_refl witness_offset_count_bound Split) as(a & c & -> & Small).
exists a,(w2n c);rewrite n2w_w2n;auto.
Qed.
End Qz99e.

Module Qz99f.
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
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Definition witness_database_args off:=[header_load(strlit "si")off;header_load(strlit "si")(off+8)].


Import Qz194.
Definition database_call_site key:=match find_binding key(function_body guestFn_run_attempt) with Some b=>b|None=>panLang.Skip end.
End Qz99f.

Module Qz9a0.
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
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition database_fill:=Dec(strlit "i") One(panLang.Const(n2w 0))(Seq row_loop(panLang.Return(Var Local(strlit "t")))).
Lemma database_fill_shape:db_tail=DecCall(strlit "t")One(strlit "htab_new")[panLang.Const(n2w 32);Var Local(strlit "cap")] database_fill.
Proof. reflexivity. Qed.
Theorem returned_database_fill {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a ret:
mapped s ->node_database_index s tab keys nodes order cap 0 ->
has_word s(strlit "n")total ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
2*w2n total+2<=cap ->cap<dimword 64 ->
evaluate(database_fill,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\node_database_index t tab keys nodes order cap(w2n total).
Proof.
intros M Idx Nn T Base St Pad Out As Ap S P O Lo Room Cap Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & [= <-] & SeqRun & ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body] in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b)) as[[r|]u] eqn:Loop in SeqRun.
{ injection SeqRun as -> _;exact(False_rect _ (byte_flow_sound row_loop eq_refl _ _ _ Loop)). }
assert(Slot:forall k w,k<>strlit "i" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Tb:has_word b(strlit "t")tab) by(apply Slot;[discriminate|exact T]).
destruct(database_rows_frame b u tab keys nodes order cap total base st pad out a M Idx
ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot (strlit "n") total ltac:(discriminate) Nn) Tb (Slot (strlit "slice_arr") base ltac:(discriminate) Base) St Pad Out As Ap S P O Lo Room Cap Loop) as(Mem & Final).
pose proof(framed_sound(strlit "t") row_loop eq_refl b u None Loop Logic.I) as Fixed.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body eval] in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_) in SeqRun;[|discriminate];injection SeqRun as <- <-.
split;[reflexivity|];split;[exact Mem|].
apply(database_index_below_write u _ tab keys nodes order cap(w2n total) Final);reflexivity.
Qed.
End Qz9a0.

Module Qz9a1.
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
Lemma capacity_test_value {F}(s:state 64 F) n cap:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "cap")cap ->
2*n+2<dimword 64 ->
eval s db_test=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn [db_test db_capacity function_body guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64 (if word_cmp Lower cap ((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0))).
cbn [word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap <? 2*n+2);reflexivity.
Qed.
Theorem database_capacity_range {F}(s t:state 64 F)n cap ceiling:has_word s(strlit "n")(n2w n) ->
has_word s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->evaluate(db_capacity,s)=(None,t) ->
exists final,has_word t(strlit "cap")final /\2*n+2<=w2n final<=ceiling /\has_word t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max;remember(clock s) as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s cap -> Len Cap Hi Run;change(evaluate(While db_test(double_local(strlit "cap")),s)=(None,t)) in Run.
rewrite(evaluate_eqn(While _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit) in Run.
destruct(N.ltb_spec (w2n cap)(2*n+2)) as[Small|Room].
- cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(doubling_step (dec_clock s)(strlit "cap")cap Cap) in Run.
eapply(IH (clock s-1) ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1) eq_refl);[apply bind_other;[discriminate|exact Len]|apply bind_same| |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
- injection Run as <-;exists cap;auto.
Qed.
End Qz9a1.

Module Qz9a2.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5c4.
Import Qz562 Qz161 Qz5c7 Qz52c Qz5c9 Qz5c6 Qz5cd Qz5ce Qz46.
Import Qz162 Qz183 Qz4b Qzdb.
Import Qz7 Qz3fc Qz69f Qz6a0 Qza4 Qz6a3 Qz39b Qz3fe Qz3fa Qz400 Qz3af.
Import Qz6a4 Qz8c Qz2d.
Import Parameters.
Import Qz525 Qz524 Qz9a1 Qz29 Qz1f Qz6ac.
Lemma witness_capacity_falls_through {F}(s t:state 64 F)n:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "cap")(n2w 4) ->n<1073741824 ->
evaluate(db_capacity,s)=(None,t) ->
exists cap,has_word t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296 /\has_word t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(database_capacity_range s t n (n2w 4) 4294967296 N C
ltac:(change(2*n+2<18446744073709551616);lia) ltac:(change(4<=4294967296);lia) ltac:(lia) E) as(w & Out & Bounds & Len).
exists(w2n w);rewrite n2w_w2n;auto.
Qed.
Theorem new_witness_database {F}(s t:state 64 F)tab n cap ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "key_len")(n2w 32) ->has_word s(strlit "cap")(n2w cap) ->2*n+2<=cap<=4294967296 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\(exists keys nodes order,node_database_index t tab keys nodes order cap 0) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H (Low & High) Al Key Cap Bounds E.
destruct(constructor_insert_layout s t tab 32 32 cap ret M H Low High Al Key Cap ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia) eq_refl ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia) E) as(-> & keys & nodes & order & Lay & Header & Empty).
split;[reflexivity|];split;[exists keys,nodes,order;left;split;[reflexivity|exact(conj Empty(conj Lay Header))]|exact(constructor_heap_prefix s t tab _ M H High E)].
Qed.
End Qz9a2.

Module Qz9a3.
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
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz9a0 Qz9a2 Qz6a5 Qz63 Qz162 Qz4b Qz46 Qz2d Qz2a5 Qz93 Qz5 Qz1b Qz159.
Theorem returned_database_tail {F}(s t:state 64 F)tab cap total base st pad out a ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "cap")(n2w cap) ->has_word s(strlit "n")total ->has_word s(strlit "slice_arr")base ->
2*w2n total+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(db_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\ exists keys nodes order,node_database_index t tab keys nodes order cap(w2n total).
Proof.
intros M Hp Range Al Cp Nn Base Bounds St Pad Out As Ap S P O Lo Run.
rewrite database_fill_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & v & mid & z & Args & Look & Call & Fill & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Cp in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT. subst pc ls rt.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
destruct(new_witness_database en mid tab (w2n total) cap v M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys & nodes & order & Index) & Old).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid)) in *.
assert(Mid:mapped mid) by(exact(mapped_preserved _ _ _ _ Call M)).
assert(IndexB:node_database_index b tab keys nodes order cap 0) by(apply(database_index_below_write mid b tab keys nodes order cap 0 Index);reflexivity).
assert(Slot:forall k w,k<>strlit "t" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(G:forall k,call_global_check k (preserves_key k 6)(function_body guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 6) _ K en mid _ (proj1 M) Call). }
destruct(returned_database_fill b z tab keys nodes order cap total base st pad out a ret Mid IndexB
(Slot (strlit "n") total ltac:(discriminate) Nn) ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot (strlit "slice_arr") base ltac:(discriminate) Base)
ltac:(rewrite(G (strlit "keccak_st") eq_refl);exact St)
ltac:(rewrite(G (strlit "keccak_pad") eq_refl);exact Pad)
ltac:(rewrite(G (strlit "mpt_hash_scratch") eq_refl);exact Out) As Ap S P O Lo (proj1 Bounds)
ltac:(change(cap<18446744073709551616);lia) Fill) as(Value & Saved & Final).
split;[exact Value|];split;[exact(eq_trans Saved(Old a Lo))|].
exists keys,nodes,order;apply(database_index_below_write z _ tab keys nodes order cap(w2n total) Final);reflexivity.
Qed.
End Qz9a3.

Module Qz9a4.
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
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz9a0 Qz9a2 Qz6a5 Qz63 Qz162 Qz4b Qz46 Qz2d Qz2a5 Qz93 Qz5 Qz1b Qz159.
Import Qz9a3 Qz1f Qz2a0 Qz51.
Theorem returned_witness_database {F}(s t:state 64 F)tab n base st pad out a ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "n")(n2w n) ->n<1073741824 ->has_word s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\ exists cap keys nodes order,
2*n+2<=cap<=4294967296 /\ node_database_index t tab keys nodes order cap n.
Proof.
intros M Hp Range Al Nn Small Base St Pad Out As Ap S P O Lo Run.
change(evaluate(Dec(strlit "cap") One(panLang.Const(n2w 4))(Seq db_capacity db_tail),s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & [= <-] & Body & ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s) in *.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(db_capacity,b)) as[[r|]mid] eqn:Loop in Body.
{ injection Body as -> _;exact(False_rect _ (byte_flow_sound db_capacity eq_refl _ _ _ Loop)). }
rename Body into Tail.
assert(Slot:forall k w,k<>strlit "cap" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(witness_capacity_falls_through b mid n (Slot (strlit "n") _ ltac:(discriminate) Nn)
ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Small Loop) as(cap & Cp & Bounds & Count).
pose proof(read_only_sound(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H)) db_capacity eq_refl b mid None (proj1 M) Loop) as Data.
pose proof(f_equal fst Data) as Mem;change(memory mid=memory s) in Mem.
pose proof(f_equal snd Data) as G;change(globals mid=globals s) in G.
assert(Size:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);reflexivity).
destruct(returned_database_tail mid z tab cap (n2w n) base st pad out a ret (mapped_preserved _ _ _ _ Loop M)
ltac:(unfold heap_ptr_at;rewrite G;exact Hp) Range Al Cp Count
ltac:(unfold has_word;rewrite(framed_sound (strlit "slice_arr") db_capacity eq_refl b mid None Loop Logic.I);exact(Slot (strlit "slice_arr") _ ltac:(discriminate) Base))
ltac:(rewrite Size;exact Bounds) ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) ltac:(rewrite G;exact Out) As Ap S P O Lo Tail)
as(V & Kept & keys & nodes & order & Idx).
split;[exact V|];split;[change(memory z a=memory s a);rewrite Kept,Mem;reflexivity|].
exists cap,keys,nodes,order;split;[exact Bounds|];rewrite Size in Idx.
apply(database_index_below_write z _ tab keys nodes order cap n Idx);reflexivity.
Qed.
End Qz9a4.

Module Qz9a5.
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
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Import Qz99f.
Import alignment.
Import Qz9a4 Qz4b Qz162 Qz69f.
Theorem returned_stored_database {F}(s t:state 64 F)si off n tab st pad out a p ls rt ret:
mapped s ->has_word s(strlit "si")si ->gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
Qz7e.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\memory t a=memory s a /\exists cap keys nodes order,2*n+2<=cap<=4294967296 /\node_database_index t tab keys nodes order cap n.
Proof.
intros M Si Cell Small Hp Range Al St Pad Out As Ap S P O Lo (vs & Args & Look & Fuel) Run.
cbn [witness_database_args extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")off)) as[arr|] eqn:A;[|discriminate Args].
destruct(scalar_load_word _ _ _ A) as(base & ->).
destruct(eval s(header_load(strlit "si")(off+8))) as[v|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ B) as(cnt & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(off+8)) Si) B) as Match.
change(gas_cell s si(off+8)=panSem.Word cnt) in Match;rewrite Cell in Match;injection Match as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations)) in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst p ls rt.
lazymatch type of Run with evaluate(_,?entry)=_=>set(en:=entry) in * end.
exact(returned_witness_database en t tab n base st pad out a ret M Hp Range Al eq_refl Small eq_refl St Pad Out As Ap S P O Lo Run).
Qed.
End Qz9a5.

Module Qz9a6.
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
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Import Qz99f.
Import alignment.
Import Qz9a4 Qz4b Qz162 Qz69f.
Import Qz9a5.
Import Qz1b0 Qz72 Qz5f Qz357 Qz5d1 Qz40a Qz356 Qz2a5 Qzb.
Definition database_floor_table:=List.fold_left add_arena_routine (List.map strlit
["memzero";"keccak_f1600";"keccak_absorb_block";"keccak256"])table_floor_env.
Lemma database_return_floor {F}(s t:state 64 F)low ret:
mapped s ->allocated_through low(globals s) ->evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros M Floor Run;refine(credit_check_sound _ (unrelated_heap_floor low) database_floor_table _
(function_body guestFn_nodedb_build) _ s t _ M Floor Run Logic.I).
- exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (table_floor_env_sound low)).
- vm_compute;reflexivity.
Qed.
Definition database_workspace {F}(s:state 64 F)low st pad out:=
guest_arenas s /\allocated_through low(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out).
Theorem database_workspace_return {F}(s t:state 64 F)low st pad out args p ls rt ret key:
mapped s ->database_workspace s low st pad out ->
Qz7e.entry_call s(strlit "nodedb_build")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
database_workspace (set_var key ret(set_locals(locals s)t)) low st pad out.
Proof.
intros M (A & Floor & St & Pad & Out) (vs & Args & L & _) Run.
rewrite(proj1 M) in L;pose proof(database_preserves_arenas vs p ls rt L (dec_clock s) t ret M A Run) as At.
pose proof L as D;unfold lookup_code in D;rewrite(proj2(proj2 database_declarations)) in D;destruct(_ && _)%bool in D;[|discriminate D].
injection D as P _ _;subst p.
assert(G:forall k,call_global_check k(preserves_key k 6)(function_body guestFn_nodedb_build)=true ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 6) _ K (set_locals ls(dec_clock s)) t _ (proj1 M) Run). }
split;[exact At|];split;[exact(database_return_floor (set_locals ls(dec_clock s)) t low ret M Floor Run)|].
cbn [set_var set_locals globals].
rewrite(G (strlit "keccak_st") eq_refl),(G (strlit "keccak_pad") eq_refl),(G (strlit "mpt_hash_scratch") eq_refl);auto.
Qed.
End Qz9a6.

Module Qz9a7.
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
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Import Qz99f.
Import alignment.
Import Qz9a4 Qz4b Qz162 Qz69f.
Import Qz9a5.
Import Qz1b0 Qz72 Qz5f Qz357 Qz5d1 Qz40a Qz356 Qz2a5 Qzb.
Import Qz9a6.
Theorem database_record_frame {F}(s t:state 64 F)si off n low high st pad out key p ls rt ret:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->
Qz7e.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
let b:=set_var key ret(set_locals(locals s)t) in
mapped b /\database_workspace b high st pad out /\
(forall a,low<=w2n a ->w2n a+8<=high ->memory b a=memory s a) /\
(forall k,k<>key ->FLOOKUP(locals b)k=FLOOKUP(locals s)k).
Proof.
intros M W Si V Small As Ap S P O Site Run b.
split;[exact(mapped_preserved _ _ _ _ Run M)|].
split;[exact(database_workspace_return s t high st pad out _ p ls rt ret key M W Site Run)|].
split.
- intros a L H;destruct W as((tab & fp & sp & (Hp & _) & Base & Limit & A & B & C & Al & _) & (hp & Ptr & End & Cap) & St & Pad & Out).
rewrite Hp in Ptr;injection Ptr as <-;apply aligned_iff in Al.
exact(proj1(proj2(returned_stored_database s t si off n tab st pad out a p ls rt ret M Si V Small Hp
(conj Base Cap) Al St Pad Out As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Site Run))).
- intros k Ne;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz9a7.

Module Qz9a8.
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
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Import Qz99f.
Import alignment.
Import Qz9a4 Qz4b Qz162 Qz69f.
Import Qz9a5.
Import Qz1b0 Qz72 Qz5f Qz357 Qz5d1 Qz40a Qz356 Qz2a5 Qzb.
Import Qz9a6.
Import Qz9a7 Qz74c Qz792 Qz431 Qz2f4.
Definition code_database_tail:=match database_call_site(strlit "codedb") with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example database_bindings_shape:database_call_site(strlit "nodedb")=
DecCall(strlit "nodedb")One(strlit "nodedb_build")(witness_database_args 40)
(DecCall(strlit "codedb")One(strlit "nodedb_build")(witness_database_args 56)code_database_tail).
Proof. reflexivity. Qed.
End Qz9a8.

Module Qz9a9.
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
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz6ae Qz400 Qz7.
Definition old_cell_tail {F}(p:prog 64):=forall(s t:state 64 F)(a:word 64) ret,mapped s ->
allocated_through(w2n a+8)(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma allocate_field_tail {F} key size p:key<>strlit "heap_ptr" ->size<dimword 64 ->
@field_tail_safe F key p ->@old_cell_tail F(Seq(allocate_global_bytes key size)p).
Proof.
intros NotHeap Small Tail s t a ret M Floor E;destruct(returning_sequence (allocate_global_bytes key size) p s t ret eq_refl E) as(u & Do & End).
destruct Floor as(hp & Hp & Low & Hi).
destruct(allocate_global_layout s u key size hp (proj1 M) Hp Hi Small Do) as(Room & High & Al & G).
assert(New:allocated_through(w2n a+8)(globals u)).
{ exists(heap_next hp(n2w size));split;[rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence|lia]. }
rewrite(Tail u t a hp ret (mapped_preserved _ _ _ _ Do M) New
ltac:(rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence) Low Hi End).
exact(allocated_call_safe Global key (strlit "alloc") _ (or_intror eq_refl) s u a M (ex_intro _ hp(conj Hp(conj Low Hi))) Do).
Qed.
Lemma old_cell_field_tail {F} key p:@old_cell_tail F p ->@field_tail_safe F key p.
Proof. intros Tail s t a ptr ret M F0 K L Hi E;exact(Tail s t a ret M F0 E). Qed.
Lemma bind_field_table {F} key name sh args p:
call_global_check key(preserves_key key 6)(function_body guestFn_htab_new)=true ->
@field_tail_safe F key p ->@field_tail_safe F key(DecCall name sh(strlit "htab_new")args p).
Proof.
intros Check Tail s t a ptr ret M Floor K L Hi Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & tab & z & y & _ & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as P _ _;subst pc.
set(en:=set_locals ls(dec_clock s)) in *;set(b:=set_var name tab(set_locals(locals s)z)) in *.
pose proof(table_run_floor en z (function_body guestFn_htab_new) _ (w2n a+8) eq_refl M Floor Call (or_intror(ex_intro _ _ eq_refl))) as Fz.
pose proof(full_globals_sound key _ (preserves_key_sound key 6) _ Check en z _ (proj1 M) Call) as G.
change(memory y a=memory s a);rewrite(Tail b y a ptr ret (mapped_preserved _ en _ _ Call M) Fz
ltac:(change(FLOOKUP(globals z)key=Some(ValWord ptr));rewrite G;exact K) L Hi Body).
destruct Floor as(hp & Hp & Below & Cap);exact(constructor_heap_prefix en z hp _ M Hp Cap Call a Below).
Qed.
Definition root_binding:=match function_body guestFn_state_init with Seq _ (Seq _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Definition world_state_fields:=match root_binding with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example world_state_unchanged_by_tables:List.forallb(entry_ok(strlit "ws")field_constructors)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem world_state_fields_preserve_input {F}:@field_tail_safe F(strlit "ws")world_state_fields.
Proof.
unfold world_state_fields,root_binding,function_body;cbn [guestFn_state_init body].
apply field_tail_sequence;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply field_cell_store;reflexivity|].
apply bind_field_table;[reflexivity|].
apply field_tail_sequence;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply field_cell_store;reflexivity|].
apply old_cell_field_tail;apply(allocate_field_tail (strlit "bs")80 block_state_fields);[discriminate|reflexivity|exact block_state_fields_preserve_input].
Qed.
End Qz9a9.

Module Qz9aa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68.
Import Qz60 Qzb8 Qzb4 Qzae Qz62 Qz5c Qz32 Qz5d Qz1b Qz6f.
Import Qzb9 Qzb3 Qza0 Qz9f Qzaf Qzd1 Qz5f Qz61.
Import Qz131.
Import Qz199 Qz378.
Import Qz37a Qz371.
Import Qz15f Qza6 Qz3c Qza4.
Import lemmas.

Definition install_root_hash : prog 64 :=
DecCall (strlit "h") One (strlit "alloc") [panLang.Const (n2w 32)]
(Seq (copy_call (Var Local (strlit "h")) (Var Local (strlit "root_hash")) (panLang.Const(n2w 32)))
(panLang.Store (increment (strlit "nd") (n2w 24)) (Var Local(strlit "h")))).



Lemma install_root_hash_preserves {F} (s t:state 64 F) hp fp sp root a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> w2n a+8<=w2n hp -> a<>(root+n2w 24)%w ->
evaluate(install_root_hash,s)=(None,t) -> memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & [= <-] & L & Run & Body & ->).
rewrite (proj1 M) in L.
destruct(alloc_array_call (n2w 32) pc ls rt (dec_clock s) z hp fp sp v (proj1 M) P O L Run)
as (-> & Room & Pt & Ot & Mem).
destruct(seq_done _ _ _ _ Body) as (mid & Copy & Store).
set(start:=set_var (strlit "h") (ValWord hp) (set_locals (locals s) z)) in *.
assert(H:has_word start (strlit "h") hp) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=guest_table) by exact(proj1(mapped_preserved _ _ _ _ Run M)).
change(w2n hp+32<=w2n(heap_next hp (n2w 32))) in Room.
destruct(copy_call_range start mid (Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32)) hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp (n2w 32)));lia) Copy) as (Loc & Preserve).
assert(R':has_word mid (strlit "nd") root) by (unfold has_word;rewrite Loc;exact R).
assert(H':has_word mid (strlit "h") hp) by (unfold has_word;rewrite Loc;exact H).
destruct(stored_word mid u _ (Var Local(strlit "h")) _ _ (increment_eval _ _ _ _ R') H' Store) as (_ & _ & Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by (left;exact Below).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz9aa.

Module Qz9ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68.
Import Qz60 Qzb8 Qzb4 Qzae Qz62 Qz5c Qz32 Qz5d Qz1b Qz6f.
Import Qzb9 Qzb3 Qza0 Qz9f Qzaf Qzd1 Qz5f Qz61.
Import Qz131.
Import Qz199 Qz378.
Lemma mpt_wrapper_heap {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->return_cell s (function_body guestFn__decode_witness_node_mpt) a (memory s a).
Proof.
intros M P O Fit Away v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply return_local_state in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact (witness_decoder_heap entry hp fp sp a M P O Fit Away _ _ Run) end.
Qed.

Lemma witness_node_old_heap {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit Away.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(mpt_wrapper_heap entry hp fp sp a M Ptr Ord Fit Away _ _ Run) as Kept end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End Qz9ab.

Module Qz9ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68.
Import Qz60 Qzb8 Qzb4 Qzae Qz62 Qz5c Qz32 Qz5d Qz1b Qz6f.
Import Qzb9 Qzb3 Qza0 Qz9f Qzaf Qzd1 Qz5f Qz61.
Import Qz131.
Import Qz199 Qz378.
Import Qz37a Qz371.
Import Qz9aa Qz37b Qz9ab Qz9d.
Definition cache_if : prog 64 := If (Cmp NotEqual (Var Local(strlit "nd")) (panLang.Const(n2w 0))) install_root_hash panLang.Skip.
Lemma cache_return_cell {F} (s t:state 64 F) hp fp sp root a v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> w2n a+8<=w2n hp -> a<>(root+n2w 24)%w ->
evaluate(Seq cache_if (panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall (u z:state 64 F) w,evaluate(cache_if,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(falls_through_sound cache_if eq_refl _ _ _ R). }
destruct(seq_return_after _ _ _ _ _ Fall E) as (mid & Prefix & Ret).
apply return_local_state in Ret;subst t;change(memory mid a=memory s a).
unfold cache_if in Prefix;rewrite evaluate_eqn in Prefix;cbn [evaluate_body] in Prefix.
destruct(eval s _) as [[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(install_root_hash_preserves s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as <-;reflexivity.
Qed.

Theorem public_decoder_old_heap {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M P O E Fit Away.
assert(Low:w2n a<w2n fp) by (destruct O as (_ & A & B & _);lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:Qz97.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
exact(proj2(proj2(proj1(proj2(proj2(proj2 Post))))) a Low).
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
pose proof(witness_node_old_heap node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit Away) as Keep.
destruct(witness_node_root node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit Away) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Nd:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(cache_return_cell start u2 h fp sp root a v (mapped_preserved _ _ _ _ R2 M1) Pt Ot Nd ltac:(lia) Other Cache) as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(proj2(proj2 Below) a Low).
Qed.


Import lemmas.
End Qz9ac.

Module Qz9ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68.
Import Qz60 Qzb8 Qzb4 Qzae Qz62 Qz5c Qz32 Qz5d Qz1b Qz6f.
Import Qzb9 Qzb3 Qza0 Qz9f Qzaf Qzd1 Qz5f Qz61.
Import Qz131.
Import Qz199 Qz378.
Import Qz37a Qz371.
Import Qz9aa Qz37b Qz9ab Qz9d.
Import Qz9ac Qz5d1 Qz40a Qz1b4 Qz72 Qz356 Qz46 Qz162.
Theorem public_decoder_heap_floor {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
allocated_through(w2n hp)(globals t).
Proof.
intros M P O E.
assert(Fit:w2n(n2w 0:word 64)+8<=w2n hp) by(destruct O as(L & _);change(2701131776<=w2n hp) in L;change(8<=w2n hp);lia).
assert(Away:(n2w 0:word 64)<>(n2w 0+n2w 24)%w) by discriminate.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:Qz97.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
destruct Post as(_ & Os & (Hz & _) & _);exists hp;split;[exact Hz|destruct Os as(_ & Cap & _);split;[lia|exact Cap]].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
destruct(witness_node_root node_entry parsed hp fp sp nd (n2w 0) M1 P1 O1 R2 Fit Away) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Floor:allocated_through(w2n hp)(globals start)).
{ exists h;split;[exact(proj1 Pt)|destruct Ot as(_ & Cap & _);split;[exact Rise|exact Cap]]. }
exact(table_run_floor start u2 (Seq cache_if(panLang.Return(Var Local(strlit "nd")))) _ (w2n hp) eq_refl (mapped_preserved _ node_entry _ _ R2 M1) Floor Cache (or_intror(ex_intro _ _ eq_refl))).
Qed.
End Qz9ad.

Module Qz9ae.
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
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz6ae Qz400 Qz7.
Import Qz9a9 Qz9ac Qz9ad Qz5f Qz4d Qz1b0 Qz2f4 Qz239 Qz159.
Definition world_entry_tail {F}(p:prog 64):=forall(s t:state 64 F)a ptr ret,mapped s ->guest_arenas s ->
sourceBase<=w2n a ->allocated_through(w2n a+8)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n heap_limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Example decoder_keeps_ws:
List.forallb(entry_ok(strlit "ws")outside_state_init)(functions guestAst)=true /\
keeps_key(strlit "ws")outside_state_init(function_body guestFn_decode_witness_to_mpt)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma decoded_world_entry {F}:@world_entry_tail F root_binding.
Proof.
intros s t a ptr ret M (hp & fp & sp & P & O) Base Floor Ws L Hi Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & v & mid & z & _ & Look & Call & Body & ->).
assert(D:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
lazymatch type of Body with evaluate(_,?zz)=_=>set(b:=zz) in * end.
destruct Floor as(h & H & Fit & Cap);rewrite(proj1 P) in H;injection H as <-.
destruct(public_decoder_heap_floor en mid hp fp sp v M P O Call) as(next & Hn & Ge & Top).
assert(Not:a<>(n2w 0+n2w 24)%w) by(intro Eq;rewrite Eq in Base;change(2701131776<=24) in Base;lia).
pose proof(public_decoder_old_heap en mid hp fp sp v a M P O Call Fit Not) as Saved.
destruct decoder_keeps_ws as(Closed & Check).
pose proof(run_keeps_key _ _ Closed (_,en) (proj1 M) Check _ _ Call) as G.
change(memory z a=memory s a);rewrite(world_state_fields_preserve_input b z a ptr ret (mapped_preserved _ en _ _ Call M)
ltac:(exists next;split;[exact Hn|lia]) ltac:(change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ptr));rewrite G;exact Ws) L Hi Body);exact Saved.
Qed.
Lemma world_entry_store {F} w e tail:w2n w<128 ->@world_entry_tail F tail ->
@world_entry_tail F(Seq(Store(global_field(strlit "ws")w)e)tail).
Proof.
intros Small Next s t a ptr ret M A Base Floor Ws L Hi E.
set(h:=Store(global_field(strlit "ws")w)e) in *.
destruct(returning_sequence h tail s t ret eq_refl E) as(u & Put & End).
destruct(store_keeps_bindings _ _ _ _ Put) as(_ & G).
assert(Au:guest_arenas u) by(destruct A as(hp & fp & sp & P & Ord);exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact P|exact Ord]).
rewrite(Next u t a ptr ret (mapped_preserved _ _ _ _ Put M) Au Base ltac:(rewrite G;exact Floor) ltac:(rewrite G;exact Ws) L Hi End).
exact(field_cell_store (strlit "ws") w e Small s u a ptr M Floor Ws L Hi Put).
Qed.
Theorem state_init_preserves_input {F}(s t:state 64 F)a ret:
mapped s ->guest_arenas s ->sourceBase<=w2n a ->allocated_through(w2n a+8)(globals s) ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M A Base Floor Run.
destruct(returning_sequence (allocate_global_bytes(strlit "ws")40) _ s t ret eq_refl Run) as(u & Alloc & Tail).
destruct Floor as(hp & Hp & Low & Hi).
destruct(allocate_global_layout s u _ 40 hp (proj1 M) Hp Hi eq_refl Alloc) as(Room & High & Al & G).
assert(Au:guest_arenas u) by(exact(allocate_world_state s u M A Alloc)).
assert(Next:@world_entry_tail F(Seq(Store(global_field(strlit "ws")(n2w 0))(Var Local(strlit "nodedb")))
(Seq(Store(global_field(strlit "ws")(n2w 8))(Var Local(strlit "state_root")))
(Seq(Store(global_field(strlit "ws")(n2w 16))(Var Local(strlit "codedb")))root_binding)))) by(repeat apply world_entry_store;try reflexivity;exact decoded_world_entry).
rewrite(Next u t a hp ret (mapped_preserved _ _ _ _ Alloc M) Au Base ltac:(exists(heap_next hp(n2w 40));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|lia])
ltac:(rewrite G,!FLOOKUP_UPDATE;reflexivity) Low Hi Tail).
exact(allocated_call_safe Global (strlit "ws")(strlit "alloc") _ (or_intror eq_refl) s u a M (ex_intro _ hp(conj Hp(conj Low Hi))) Alloc).
Qed.
End Qz9ae.

Module Qz9af.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz885 Qz25b Qz2ee Qz345 Qz2b9 Qz33c Qz191 Qz7e Qz5 Qz1 Qz3 Qz7f Qz4c Qze5 Qz64 Qz49 Qz46 Qz4d Qz3c Qz342 Qz17 Qz2b4 Qz198 Qz2b2 Qzdb Qz2a6 Qz19a Qz8c Qz126.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma fallthrough_raise_guard {F} g tag e (s t:state 64 F):
evaluate(If g (Raise tag e) panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g) as [[[w]|vs|nm vs]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn [evaluate_body];[|congruence].
destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.

Definition child_depth_check:=match function_body guestFn_start_child with Dec _ _ _ (Seq _ (Seq g _))=>g|_=>panLang.Skip end.
Definition open_child_call:prog 64:=panLang.Call (Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Definition child_after_prelude:=Seq child_depth_check (Seq panLang.Skip (Seq open_child_call after_open)).



Import Qz150 Qz2a6.
End Qz9af.

Module Qz9b0.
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

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz324 Qz323 Qz2b8 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d Qz2bc.
Import Qz47b.
Import Qz51.
Fixpoint is_raise_guard (p:prog 64):bool:=match p with
|panLang.Skip|Raise _ _=>true|If _ l r=>is_raise_guard l && is_raise_guard r|_=>false end.
Lemma raise_guard_completed {F} p:is_raise_guard p=true ->forall(s t:state 64 F) r,
evaluate(p,s)=(r,t) ->completed r ->r=None /\t=s.
Proof.
induction p;cbn [is_raise_guard];intros H st t r E Good;try discriminate H.
- rewrite evaluate_eqn in E;injection E as <- <-;auto.
- apply andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as[[[w]| | ]|];try solve[injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad].
destruct(negb _);[exact(IHp1 A _ _ _ E Good)|exact(IHp2 B _ _ _ E Good)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _),(eval st e);try destruct(_ && _)%bool;injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad.
Qed.
Lemma after_raise_guards {F} p q(s t:state 64 F) ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(q,s)=(Some(panSem.Return ret),t).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|] u] eqn:Body.
- injection E as -> ->;destruct(raise_guard_completed p H _ _ _ Body (or_intror(ex_intro _ ret eq_refl))) as(Bad & _);discriminate.
- destruct(raise_guard_completed p H _ _ _ Body (or_introl eq_refl)) as(_ & ->);exact E.
Qed.
Lemma raise_guard_passed {F} p q(s t:state 64 F) ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(None,s).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[o|]u] eqn:B.
- injection E as -> ->;destruct(raise_guard_completed p H _ _ _ B (or_intror(ex_intro _ ret eq_refl))) as(Bad & _);discriminate.
- destruct(raise_guard_completed p H _ _ _ B (or_introl eq_refl)) as(_ & ->);reflexivity.
Qed.
Definition create_deposit_tail:=match function_body guestFn_create_finish with
|Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ q)))=>q|_=>panLang.Skip end.
End Qz9b0.

Module Qz9b1.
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
Import Qz79a Qz9af Qz7f Qz9b0 Qz48.


Definition payload_gas_suffix := match headers_after with
|Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))))=>tail|_=>panLang.Skip end.


Definition array_suffix {F}(a b:prog 64)(s:state 64 F) p u:
code s=guest_table -> excludes_site transaction_array_mark outside_array_callers a=true ->
reached(Seq a b)s p u -> transaction_array_mark p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
End Qz9b1.

Module Qz9b2.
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
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz6ae Qz400 Qz7.
Import Qz9a9 Qz9ac Qz9ad Qz5f Qz4d Qz1b0 Qz2f4 Qz239 Qz159.
Import Qz2ff Qz9ae Qz1b4 Qz191 Qz321 Qz2c8 Qz248 Qz51 Qz7e Qz72.
Definition public_root_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition block_setup_env(f:funname):=sstore_effects f ||setup_arena_env f.
Lemma block_setup_env_sound {F}:@arena_env F block_setup_env.
Proof. intros f H;unfold block_setup_env in H;apply orb_true_iff in H as[V|V];[exact(sstore_effects_sound f V)|exact(setup_arena_checked f V)]. Qed.
Theorem state_init_allocation_floor {F}(s t:state 64 F)low ret:
mapped s ->guest_arenas s ->allocated_through low(globals s) ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
guest_arenas t /\allocated_through low(globals t).
Proof.
intros M A Floor Run;split.
- exact(arena_check_sound _ block_setup_env_sound (function_body guestFn_state_init) ltac:(vm_compute;reflexivity) s t _ M A Run Logic.I).
- set(root:=function_body guestFn_state_init) in *.
assert(Q:prefix_target public_root_mark [] root=Some root_binding) by reflexivity.
destruct(checked_prefix_path _ _ _ _ Q root s s t ret (reached_root _ _) Run) as(b & last & Trace & Site & Loc & E).
destruct(before_mark_state _ _ _ _ _ Trace) as(pre & Cut & Data).
set(prefix:=before_mark public_root_mark root) in *.
pose proof(table_run_floor s pre prefix _ low ltac:(vm_compute;reflexivity) M Floor Cut (or_introl eq_refl)) as F0.
pose proof(arena_check_sound _ setup_arena_checked prefix ltac:(vm_compute;reflexivity) s pre _ M A Cut Logic.I) as Ap.
pose proof(f_equal snd Data) as G;change(globals pre=globals b) in G.
destruct Ap as(hp & fp & sp & Ptr & Ord);unfold arena_pointers in Ptr;rewrite G in Ptr,F0.
destruct F0 as(h & H & Bound & Cap);rewrite(proj1 Ptr) in H;injection H as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Trace _ _ E) as(z & Whole & Keep);rewrite Run in Whole;injection Whole as <-.
pose proof(f_equal snd Keep) as EndG;change(globals t=globals last) in EndG;rewrite EndG.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & mid & end_ & _ & Look & Call & Body & ->).
pose proof(path_mapped _ _ _ _ M Site) as Mb.
assert(D:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
destruct(public_decoder_heap_floor en mid hp fp sp v Mb Ptr Ord Call) as(h & Hp & Lo & Top).
lazymatch type of Body with evaluate(_,?st)=_=>set(b1:=st) in * end.
assert(Available:allocated_through low(globals b1)) by(exists h;split;[exact Hp|lia]).
exact(table_run_floor b1 end_ world_state_fields _ low ltac:(vm_compute;reflexivity) (mapped_preserved _ en _ _ Call Mb) Available Body (or_intror(ex_intro _ _ eq_refl))).
Qed.
End Qz9b2.

Module Qz9b3.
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
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Import Qz99f.
Import alignment.
Import Qz9a4 Qz4b Qz162 Qz69f.
Import Qz9a5.
Import Qz1b0 Qz72 Qz5f Qz357 Qz5d1 Qz40a Qz356 Qz2a5 Qzb.
Import Qz9a6.
Import Qz9a7 Qz74c Qz792 Qz431 Qz2f4.
Import Qz9a8 Qz9ae Qz8c Qz7 Qz9b1 Qz1d.
Definition after_state_setup:=match code_database_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition state_setup_args:=[Var Local(strlit "nodedb");header_load(strlit "parent")32;Var Local(strlit "codedb")].
Example state_setup_shape:code_database_tail=Seq(discard "state_init" state_setup_args)after_state_setup.
Proof. reflexivity. Qed.
Import Qz9b2.
End Qz9b3.

Module Qz9b4.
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
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Example initialized_tail_parent:sole_parent tail_marker init_and_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example initialize_then_tail_shape:
init_and_tail=Seq(Call(Some(None,None))(strlit "state_init")state_setup_args)initialized_attempt_tail.
Proof. reflexivity. Qed.
Lemma returned_discard_has_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Local Opaque initialized_attempt_tail init_and_tail guest_table evaluate.
End Qz9b4.

Module Qz9b5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem fresh_record_geometry {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
exists base stop,88<=w2n base /\ w2n(heap_next base(n2w 72))=w2n base+72 /\ FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s Qz996.fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[unfold sourceBase in Low;lia|split].
- change 72 with (8*9);apply aligned_heap_next_words;[apply aligned_w2n in Al;exact Al|change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia].
- split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.

Lemma ordered_row_member {F}(s:state 64 F) owner lo hi rows row:
List.In row rows -> records_in_order s owner lo hi rows ->
exists tab stop,w2n lo<=w2n tab /\stored_record_table s owner tab stop row /\w2n stop<=w2n hi.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Mem Rows;[contradiction|].
destruct Rows as(tab & stop & L & Table & End & More).
destruct Mem as[<-|InTail];[exists tab,stop;auto|].
destruct(IH stop InTail More)as(q & last & Next & Own & Bound).
destruct Table as(_ & Size & _);exists q,last;split;[lia|auto].
Qed.
End Qz9b5.

Module Qz9b6.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz993 Qz2a0.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz196 Qz4da Qz4be Qz995 Qz4d1 Qz9b5 Qz889 Qz46c.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_ext_tail:=local_tail system_after_new.
Definition path_after_ext:=spine_route system_route_mark system_ext_tail.
Example system_prefix_to_out:unique_route(seq_second::binding_tail::path_after_ext)system_route_mark system_body system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma ext_return_mark {F}(ex ef:state 64 F) target ev:
code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
exists mark done_,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,done_) /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),done_)=(Some(panSem.Return value),result).
Proof.
intros Cex A Call.
assert(Get:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One))) by(vm_compute;reflexivity).
assert(Opt:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One))) by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail(function_body guestFn_ext_code_of)),ex)=(Some(panSem.Return ev),ef)) in Call.
destruct(unary_return_entry ex ef _ _ _ _ _ _ _ target ev ltac:(rewrite Cex;exact Get) A Call)
as(get & gf & gv & B & G & Call2).
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(function_body guestFn_get_account)),get)=(Some(panSem.Return gv),gf)) in Call2.
assert(Cget:code get=guest_table) by(change(code(state_frame get)=guest_table);rewrite G;exact Cex).
destruct(unary_return_entry get gf _ _ _ _ _ _ _ target gv ltac:(rewrite Cget;exact Opt) B Call2)
as(mark & fin & rv & K & Entry & Body).
rewrite(proj1 installed_account_marks) in Body.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body) as(done_ & Mark & Tail).
exists mark,done_;split;[exact K|split;[now rewrite Entry,G|split;[exact Mark|eauto]]].
Qed.

Theorem reached_system_first_read_target {F}(start wrapper:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start system_route wrapper ->
exists sys mid ex ef target ev mark after,
reached Qz1d.entry_call start system_body sys /\follows_route(seq_second::binding_tail::path_after_ext)system_body sys system_route wrapper /\evaluate(Qz995.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result).
Proof.
intros C Site;destruct(recover_route _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::path_after_ext)
(Seq Qz995.fresh_tx_call system_after_new)sys system_route wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)
mid system_ext_tail z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
destruct(ext_return_mark entry fin target v Cm eq_refl E)as(mark & after & K & Same & Mark & Tail);
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;assumption.
Qed.
End Qz9b6.

Module Qz9b7.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz993 Qz2a0.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz995 Qz68b Qz68d.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz994 Qz1a2.
Definition block_lookup_tail:=after_account_mark pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
End Qz9b7.

Module Qz9b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Lemma block_read_keys name: name=strlit "ts" \/name=strlit "bs" ->
forallb(Qz2f5.entry_ok name setter_member)(functions guestAst)=true /\
keeps_key name setter_member(function_body guestFn_record_pre_state_read)=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Theorem owned_block_read_frame {F}(s t:state 64 F)owner tab heap key ret owns:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->has_word s(strlit "addr")key ->
owned_heap_table s heap tab 20 24 (separated_segments owns tab 24) ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall a,query_words key 20 a ->exists base bytes,owns base bytes /\contained_word base bytes a) ->
w2n key+20<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\owned_heap_table t stop tab 20 24 (separated_segments owns tab 24)) /\
(forall name,name=strlit "ts" \/name=strlit "bs" ->FLOOKUP(globals t)name=FLOOKUP(globals s)name) /\
forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a.
Proof.
intros M Bs Slot Key Owned Ranges Query Fit Hp Al Limit Tab Run.
destruct(returning_block_mark s t owner tab ret (proj1 M) Bs Slot Run)as(en & fin & v & actual & Entry & Exit & A & T & K & V & Body).
unfold has_word in Key,A;rewrite Key in A;injection A as <-.
assert(Start:mapped en /\heap_ptr_at en heap /\owned_heap_table en heap tab 20 24 (separated_segments owns tab 24)).
{ change(mapped(state_frame en) /\heap_ptr_at(state_frame en)heap /\owned_heap_table(state_frame en)heap tab 20 24 (separated_segments owns tab 24));rewrite Entry;auto. }
destruct Start as(Me & H & In).
destruct(insert_around_segments en fin tab heap key (n2w 1)v 20 24 3 owns In Ranges Query Fit H Al Limit Tab ltac:(unfold table_key_width;lia) eq_refl Me T K V Body)as(Post & Keep).
split.
- destruct Post as(stop & Ptr & Align & Growth & Table);exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Growth|change(owned_heap_table(state_frame t)stop tab 20 24 (separated_segments owns tab 24));rewrite Exit;exact Table]]].
- split.
+ intros name N;destruct(block_read_keys name N)as(Closed & Safe);exact(run_keeps_key name setter_member Closed (function_body guestFn_record_pre_state_read,s) (proj1 M) Safe _ _ Run).
+ intros b n a Seg Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Keep b n a Seg Cell).
Qed.

Lemma protected_transaction_row {F}(s t:state 64 F)owner tab stop row (heap:word 64) (owns:word 64 ->N ->Prop):
memaddrs t=memaddrs s -> stored_record_table s owner tab stop row ->record_offset row+8<=72 ->
owns owner 72 ->owns tab 88 ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a) ->
stored_record_table t owner tab stop row.
Proof.
intros Dom (Slot & Fit & Empty) Small Own Header Ranges Keep.
destruct(Ranges _ _ Own)as(_ & _ & Bound);destruct(Ranges _ _ Header)as(_ & _ & BoundTab).
split;[split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite(Keep owner 72 _ Own);[exact(proj2 Slot)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);lia]]|split;[exact Fit|]].
apply(empty_header_transport s t stop stop tab _ _ _ Empty (N.le_refl _) Dom).
intros off Sm;unfold gas_cell;apply(Keep tab 88 _ Header);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qz9b8.

Module Qz9b9.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Section Target.
Variable ptr:word 64.
Variable pos:N.
Hypothesis Pos:pos+8<=176.
Definition target_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\ has_word s(strlit "target")ptr /\
(paid=true ->gas_cell s msg pos=panSem.Word ptr).
Definition target_phase {F} paid ds p:=forall(s last:state 64 F) msg,target_fact paid s msg ->
follows_route ds p s system_route last ->target_fact true last msg.
Definition target_effect {F} paid next p:=forall(s t:state 64 F) msg,target_fact paid s msg ->evaluate(p,s)=(None,t) ->target_fact next t msg.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg pos=panSem.Word ptr) ->target_fact next t msg.
Proof.
intros(Map & M & Region & Target & _) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|split;[unfold has_word;rewrite L;exact Target|exact Keep]]]].
Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply target_written;[exact H|exact W|discriminate]. Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w pos))(Var Local(strlit "target"))).
Proof.
intros s t msg H W;eapply target_written;[exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) : eval s(Var Local(strlit "target"))=Some(ValWord ptr)) W))).
Qed.
Lemma later_target_store {F} off e:pos<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply target_written;[exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & _ & Gas).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma target_end {F}:@target_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>function_body guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Target & Paid) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w pos)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Target]|].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

End Target.
Ltac install_target_field :=

repeat first [apply target_end|
eapply target_sequence;[discriminate|first[apply target_write|apply before_target_store|apply later_target_store;first[split;reflexivity|apply N.leb_le;reflexivity]|apply target_skip]|]|
eapply target_table;[apply N.leb_le;reflexivity|discriminate|discriminate|discriminate| ]] .

Lemma installed_operand_fields {F} ptr : @target_phase ptr 24 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
Lemma installed_code_fields {F} ptr : @target_phase ptr 104 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
End Qz9b9.

Module Qz9ba.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz9b9.
Section Target.
Variable ptr:word 64.
Definition target_fact {F}:= @Qz9b9.target_fact ptr 24 F.
Definition target_phase {F}:= @Qz9b9.target_phase ptr 24 F.
Definition target_effect {F}:= @Qz9b9.target_effect ptr 24 F.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid (seq_second::ds)(Seq a b).
Proof. apply Qz9b9.target_sequence;try (apply N.leb_le;reflexivity). Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 24=panSem.Word ptr) ->target_fact next t msg.
Proof. apply Qz9b9.target_written;try (apply N.leb_le;reflexivity). Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. apply Qz9b9.before_target_store;try (apply N.leb_le;reflexivity). Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w 24))(Var Local(strlit "target"))).
Proof. apply Qz9b9.target_write;try (apply N.leb_le;reflexivity). Qed.
Lemma later_target_store {F} off e:24<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof. apply Qz9b9.later_target_store;try (apply N.leb_le;reflexivity). Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. apply Qz9b9.target_skip;try (apply N.leb_le;reflexivity). Qed.
Lemma target_end {F}:@target_phase F true [] system_route.
Proof. apply Qz9b9.target_end;try (apply N.leb_le;reflexivity). Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>function_body guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof. apply Qz9b9.target_table;try (apply N.leb_le;reflexivity). Qed.

Lemma installed_target_fields {F}:@target_phase F false system_field_steps system_fields.
Proof. apply Qz9b9.installed_operand_fields. Qed.
End Target.
End Qz9ba.

Module Qz9bb.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qze6 Qz50 Qz7e Qz191.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint init_falls_through(p:prog 64):bool:=match p with
|Seq a b=>init_falls_through a && init_falls_through b|While _ b=>init_falls_through b
|StoreByte _ _=>true|_=>all_returns(fun _=>false)p end.
Lemma init_no_return {F} p:init_falls_through p=true ->@return_spec F(fun _=>False)p.
Proof.
induction p;try solve[intro H;lazymatch goal with |- return_spec _ ?q=>exact(@all_returns_sound F (fun _=>false)(fun _=>False)ltac:(intros x K;discriminate K)q H)end].
- intros _ st0 t v E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate.
- cbn[init_falls_through];intros H s t v E;apply andb_true_iff in H as(A & B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]u]eqn:R;[injection E as -> ->;exact(IHp1 A s t v R)|exact(IHp2 B u t v E)].
- intro H;exact(while_return_spec _ _ _ (IHp H)).
Qed.
Fixpoint initializer_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if init_falls_through a then initializer_target mark b else None
|Dec _ _ _ b=>initializer_target mark b|_=>None end.
Theorem initializer_target_path {F} mark p target:initializer_target mark p=Some target ->
forall root(start s t:state 64 F) ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\reached root start target u /\evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st t ret At Run;cbn [initializer_target]in Check;
match type of Check with context[if ?x then _ else _]=>destruct x eqn:Marked end;
try solve[injection Check as <-;exists st,t;split;[apply at_mark;exact Marked|auto]|discriminate Check].
- pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as -> _.
destruct(IHp Check root start _ z ret (reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ _ _ V Shape)) Body)as(u & last & Path & R & B).
exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(init_falls_through p1)eqn:A;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]v]eqn:E;[injection Run as -> ->;exfalso;exact(init_no_return p1 A st t ret E)|].
destruct(IHp2 Check root start v t ret(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Run)as(u & last & Path & R & B).
exists u,last;split;[eapply after_seq;eassumption|auto].
Qed.
End Qz9bb.

Module Qz9bc.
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
Import Qz4 Qz131 Qz5d3 Qz5d6 Qz40a Qz357 ProtectedGlobal Qz356 Qz523.
Import Qz2ff Qz1a3 Qz9bb Qz5d7 Qz5e3 Qz5da Qz43c Qz400 Qz88e Qz437 Qz43b Qz321.
Definition system_target_globals:=List.map strlit ["beacon_roots_address";"history_storage_address";"withdrawal_request_address";
"consolidation_request_address";"builder_deposit_address";"builder_exit_address"].
Definition target_allocation k(p:prog 64):=match p with
|Seq(Call(Some(Some(Global,g),None)) f [Const n]) _=>bool_decide(k=g)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)
|_=>false end.
Definition target_suffix k:=match initializer_target(target_allocation k)fork_code with Some(Seq _ tail)=>tail|_=>Skip end.
Lemma installed_slot_prefix key:List.In key system_target_globals ->
initializer_target(target_allocation key)fork_code=Some(Seq(allocate_global_bytes key 24)(target_suffix key)).
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. Qed.
Definition verify_target_init k:bool:=
let tail:=target_suffix k in let site:=Seq(allocate_global_bytes k 24)tail in
forallb(excluded_entry(target_allocation k)Qz5da.writer_family)(functions guestAst) &&
forallb(excluded_entry(target_allocation k)init_only)(functions guestAst) &&
forallb(entry_ok k after_fork_routine)(functions guestAst) &&
keeps_key k after_fork_routine tail && arena_check fork_floor_env tail &&
negb(bool_decide(k=strlit "heap_ptr")) && target_allocation k site.
Example verify_system_target_allocations:forallb verify_target_init system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition allocated_target {F}(k:mlstring)(s:state 64 F):=exists ptr,
FLOOKUP(globals s)k=Some(ValWord ptr) /\sourceBase<=w2n ptr /\allocated_through(w2n ptr+24)(globals s).
Theorem returned_fork_target {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->allocated_target key t.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split;[exact Low|]].
exact(credit_check_sound _ (unrelated_heap_floor _) _ (fork_floor_sound _) _ Effects v last _ Mv Floor Tail Logic.I).
Qed.
End Qz9bc.

Module Qz9bd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f5 Qz3 Qz5 Qz1d Qz7e Qz19d Qz31f Qz320 Qz46b Qz4da Qz4be Qz4bf Qz9bc Qz2f4 Qz17 Qz318 Qz5d6 ProtectedGlobal Qz1a2 Qz46c.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation checked_name:=(strlit "process_checked_system_transaction").
Local Abbreviation unchecked_name:=(strlit "process_unchecked_system_transaction").
Definition system_header (is_checked:bool)(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ tail)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")&&
match tail with Seq _ _=>is_checked|DecCall _ _ _ _ _=>negb is_checked|_=>false end
|_=>false end.
Definition sys_name is_checked f:=bool_decide(f=if is_checked:bool then checked_name else unchecked_name).
Lemma system_caller_checks b:
forallb(declaration_origin(system_header b)(sys_name b))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent(system_header b)(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;split;reflexivity. Qed.
Definition local_forward(p:prog 64):=match p with DecCall _ _ f (Var Local k::_) _|Call _ f (Var Local k::_)=>
bool_decide(f=unchecked_name)&&bool_decide(k=target)|_=>false end.
Definition forward_site:=List.hd Skip(guest_sites local_forward Qz1d.entry_call).
Definition forward_path:=spine_route local_forward checked.
Example system_forward_ancestry:
guest_sites local_forward Qz1d.entry_call=[forward_site] /\
unique_route forward_path local_forward checked forward_site /\slot_route target forward_path checked=true /\
forallb(fun k=>keeps_key k after_fork_routine checked)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition permitted_argument is_checked scope k:bool:=
match scope with Global=>existsb(fun g=>bool_decide(g=k))system_target_globals
|Local=>negb is_checked&&bool_decide(k=target) end.
Definition invalid_system_call is_checked(p:prog 64):=let classify f args:=
sys_name is_checked f && negb(match args with Var scope k::_=>permitted_argument is_checked scope k|_=>false end)in
match p with Call _ f args|DecCall _ _ f args _=>classify f args|_=>false end.
Lemma classified_calls b:forallb(excluded_entry(invalid_system_call b)(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma system_actual_site {F} (b:bool)(start s:state 64 F) p args:
code start=guest_table ->reached Qz1d.entry_call start p s ->
calls_here p(if b then checked_name else unchecked_name)args ->
exists scope k rest,args=Var scope k::rest /\permitted_argument b scope k=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (classified_calls b) Qz1d.entry_call start p s C ltac:(destruct b;reflexivity) At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[invalid_system_call]in Good;
assert(Name:sys_name b(if b then checked_name else unchecked_name)=true)by(destruct b;reflexivity);
rewrite Name in Good;cbn[andb]in Good;apply Bool.negb_false_iff in Good.
all:destruct args as[|arg rest];[discriminate Good|destruct arg;try discriminate Good;do 3 eexists;split;[reflexivity|exact Good]].
Qed.
End Qz9bd.

Module Qz9be.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f5 Qz516 Qz9bd Qz3 Qz5 Qz1d Qz7e Qz19d Qz31f Qz46b Qz320 Qz4da Qz4bf Qz4be Qz9bc Qz2f4 Qz17 Qz5d6 ProtectedGlobal Qz1a2 Qz46c Qz196 Qz1 Qz1a3.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Definition system_callee(b:bool):=if b then checked else unchecked.
Lemma system_first_argument {F}(b:bool)(s:state 64 F)scope key rest ls rt ptr:
code s=guest_table ->Qz7e.entry_call s(if b then ch else un)(Var scope key::rest)(system_callee b)ls rt ->
has_word(set_locals ls(dec_clock s))target ptr ->eval s(Var scope key)=Some(ValWord ptr).
Proof.
intros C(vs & A & L & _) Ptr;cbn [extra.OPT_MMAP]in A.
destruct(eval s(Var scope key))as[val|]eqn:Read;[|discriminate A].
destruct(extra.OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C in L;destruct b.
- assert(Fn:FLOOKUP guest_table ch=Some([(target,One)],(checked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as Loc _|discriminate L].
subst ls;change(Some val=Some(ValWord ptr)) in Ptr;exact Ptr.
- assert(Fn:FLOOKUP guest_table un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as Loc _|discriminate L];subst ls.
destruct vals as[|v1 [|v2 rem]];change(Some val=Some(ValWord ptr))in Ptr;exact Ptr.
Qed.
Lemma incoming_target_binding {F} (b:bool)(start u:state 64 F) ptr:
code start=guest_table ->reached Qz1d.entry_call start(system_callee b)u ->has_word u target ptr ->
exists site caller scope key rest,reached Qz1d.entry_call start site caller /\
calls_here site(if b then ch else un)(Var scope key::rest) /\permitted_argument b scope key=true /\
eval caller(Var scope key)=Some(ValWord ptr) /\globals u=globals caller.
Proof.
intros C At Ptr;destruct(system_caller_checks b)as(D & Parents).
destruct(reached_incoming (system_header b)(fun _=>false)(sys_name b) D Parents Qz1d.entry_call start u (system_callee b)
C ltac:(destruct b;reflexivity) ltac:(destruct b;reflexivity) At ltac:(destruct b;reflexivity))
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold sys_name in Name;apply bool_decide_spec in Name;subst fn.
destruct(system_actual_site b start caller site args C Visit Here)as(scope & key & rest & -> & Good).
exists site,caller,scope,key,rest;split;[exact Visit|split;[exact Here|split;[exact Good|split;[|reflexivity]]]].
exact(system_first_argument b caller scope key rest ls rt ptr (path_code _ _ C _ _ Visit) Enter Ptr).
Qed.
Lemma permitted_system_global b k:permitted_argument b Global k=true ->List.In k system_target_globals.
Proof. intro H;apply existsb_exists in H as(g & In & Eq);apply bool_decide_spec in Eq;now subst. Qed.
Theorem system_target_origin {F}(start s:state 64 F)ptr:
code start=guest_table ->reached Qz1d.entry_call start unchecked s ->has_word s target ptr ->
exists key,List.In key system_target_globals /\FLOOKUP(globals s)key=Some(ValWord ptr).
Proof.
intros C At Ptr;destruct(incoming_target_binding false start s ptr C At Ptr)as(site & caller & scope & key & rest & Visit & Here & Good & Arg & G).
destruct scope.
- change(bool_decide(key=target)=true)in Good;apply bool_decide_spec in Good;subst key.
assert(Mat:local_forward site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct system_forward_ancestry as(Catalog & Unique & Safe & Stable).
pose proof(reached_selected _ _ _ _ _ C Visit Mat)as Member;rewrite Catalog in Member;destruct Member as[<-|[]].
destruct(recover_route _ _ _ _ _ _ Unique C Visit)as(entry & Entry & Steps).
pose proof(lexical_slot _ _ _ _ target entry caller Unique Safe (path_code _ _ C _ _ Entry) Steps)as Slot.
change(FLOOKUP(locals caller)target=Some(ValWord ptr))in Arg;rewrite Slot in Arg.
destruct(incoming_target_binding true start entry ptr C Entry Arg)as(p & u & sc & k & args & V & Call & Allow & A & Gl).
destruct sc;[discriminate Allow|].
pose proof(permitted_system_global true k Allow)as Key;exists k;split;[exact Key|].
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations k Key)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite G,(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ C _ _ Entry)
((proj1(forallb_forall _ _))Stable k Key)(route_reaches _ _ _ _ _ Steps))),Gl;exact A.
- exists key;split;[exact(permitted_system_global false key Good)|rewrite G;exact Arg].
Qed.
End Qz9be.

Module Qz9bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz431 Qz4 Qz7e Qz19d Qz3 Qz5 Qz1a3 Qz5d7 Qz5d6 Qz5d8 Qz2f4 Qz1d Qz437 Qz17 Qz1a2 Qz684 Qz50 Qz2a3 Qz1ce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma split_sequence_tail {F} n p(s t:state 64 F):
evaluate(fst(split_sequence n p),s)=(None,t) ->reached p s(snd(split_sequence n p))t.
Proof.
revert p s t;induction n as[|n IH];intros p s t Run.
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply reached_root.
- destruct p;try solve[change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply reached_root].
cbn[split_sequence]in *;destruct(split_sequence n p2)as[a b]eqn:Parts;cbn[fst snd]in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[res|]mid]eqn:E;[discriminate Run|].
specialize(IH p2 mid t);rewrite Parts in IH;refine(reached_trans _ _ _ _ _ _ _ (IH Run)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact E].
Qed.
Definition system_body_marker(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")
|_=>false end.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Example before_system_fork:forallb(excluded_entry system_body_marker fork_startup)(functions guestAst)=true /\
init_spine system_body_marker fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\system_body_marker sys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start sys s ->
exists u v ret last,reached Qz1d.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz1d.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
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
End Qz9bf.

Module Qz9c0.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import Qz2f5 Qz31a Qz9bf Qz9bc Qz5d6 Qz3 Qz5 Qz1d Qz17 Qz7e Qz2f4 Qz5dd Qz5dc Qz317 Qz5db Qz5da Qz5d9 Qz316 Qz31f Qz31c Qz318 ProtectedGlobal Qz4b Qz40a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Example sys_heap_checks:
forallb(excluded_entry system_body_marker Qz5da.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine post_fork=true /\check_marks [] post_fork=true /\writes_other_heap post_fork=true /\
forallb(fun k=>keeps_key k after_fork_routine post_fork)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_static_target {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start sys s ->
List.In key system_target_globals ->allocated_target key s.
Proof.
intros M B At Member;destruct(system_after_fork start s (proj1 M) At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(returned_fork_target start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct sys_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C ((proj1(forallb_forall _ _))All key Member) Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(runtime_heap_floor post_fork last (w2n ptr+24) C _ system_body_marker Table Marks Pure _ _ _ Post (proj2(proj2(proj2 before_system_fork)))).
+ intros p u args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(allocated_through(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End Qz9c0.

Module Qz9c1.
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
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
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
Import Qz62f Qz4ba Qz742 Qz2c9 Qz743 Qz4da Qz865 Qz869.
Definition observes_message_alloc p:=root_constructor_mark p || root_open_header p.
Example message_alloc_excludes_writers:forallb(excluded_entry observes_message_alloc arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_alloc_excludes_initializers:forallb(excluded_entry observes_message_alloc init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem paired_message_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call s lower ->saved_pair_words Qz1d.entry_call s lower ->
observes_message_alloc p=true ->reached Qz1d.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena observes_message_alloc s u p lower message_alloc_excludes_writers message_alloc_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma paired_earlier_constructors {F}(start:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
earlier_constructors start lower.
Proof. intros M B U P p s H At Low;destruct H as[H|H];subst p;lazymatch type of At with reached _ _ ?q _=>exact(paired_message_arenas start s q lower M B U P eq_refl At Low) end. Qed.
End Qz9c1.

Module Qz9c2.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import Qz31c Qz4dc Qz9ba Qz9be Qz9c0 Qz9bc Qz9b6 Qz4bf Qz9c1 Qz60f Qz5f2 Qz743 Qz1a3 Qz2ff Qz516.
Import Qz9b9.
Local Lemma installed_recipient_field {F} ptr : @Qz9b9.target_phase ptr 32 F false Qz4dc.system_field_steps Qz4dc.system_fields.
Proof. Qz9b9.install_target_field. Qed.
Theorem system_message_recipient {F}(start last:state 64 F) msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_route last ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists ptr,has_word last(strlit "target")ptr /\sourceBase<=w2n ptr /\allocated_region last msg /\gas_cell last msg 24=panSem.Word ptr /\gas_cell last msg 32=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(reached_system_first_read_target start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(system_target_origin start sys ptr C Root Target)as(key & Member & Actual).
destruct(system_static_target start sys key Map0 B Root Member)as(other & G & Low & Floor);rewrite Actual in G;injection G as <-.
assert(Last:has_word last(strlit "target")ptr).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ C _ _ Root) Route);exact Target. }
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:Qz9b9.target_fact ptr 24 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
assert(Fact32:Qz9b9.target_fact ptr 32 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_recipient_field ptr entry last m Fact32 Rest)as(_ & _ & _ & _ & Rec).
destruct(Qz9b9.installed_operand_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists ptr;exact(conj Last(conj Low(conj R(conj(Cell eq_refl)(Rec eq_refl))))).
Qed.
End Qz9c2.

Module Qz9c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Definition code_row_at {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\stored_record_table s owner tab stop code_row.




Definition older_empty_block {F}(s:state 64 F)(owner tab:word 64):=exists bs block frontier,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 block /\empty_owned_table s frontier block 20 24 no_segments /\
w2n frontier<=w2n(owner+n2w 40)%w /\w2n frontier<=w2n tab.
Lemma code_row_after_empty_read {F}(s t:state 64 F)owner tab stop ret:
mapped s ->code_row_at s owner tab stop ->older_empty_block s owner tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->code_row_at t owner tab stop.
Proof.
intros M (Ts & (Dom & Handle) & Fit & Table) (bs & block & frontier & Bs & Slot & Empty & Lower & Before) Run.
destruct(empty_block_read_frame s t bs block frontier 20 24 ret M Bs Slot Empty Run)as(Gl & Live & Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Same.
split;[rewrite Gl;exact Ts|split;[split;[rewrite Same;exact Dom|unfold gas_cell;rewrite Keep by exact Lower;exact Handle]|split;[exact Fit|]]].
apply(empty_header_transport s t stop stop tab _ _ _ Table (N.le_refl _) Same);intros off Sm;unfold gas_cell;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia].
Qed.
Import Qz9c2 Qz19d Qz4bf Qz31c Qz5f2 Qz60f Qz322.
End Qz9c3.

Module Qz9c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz680 Qz69e Qz3a8 Qz996 Qz9b5 Qz19d Qz5f.


Definition older_words {F}(s t:state 64 F)(base:word 64):=forall a,88<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a.
End Qz9c4.

Module Qz9c5.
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
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz29c Qz29b Qz752.
Theorem fresh_environment_words {F}(s t:state 64 F) te ret:
code s=guest_table ->heap_ptr_at s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te /\zero_words_before t te 25.
Proof.
intros C H Align Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;unfold heap_ptr_at in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hp;rewrite H in Hp;injection Hp as <-.
split;[reflexivity|].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
change(zero_words_before z te 25).
refine(zeroed_word_range 200 _ z te _ ltac:(vm_compute;reflexivity) eq_refl _ _ Align Fit Clear).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord te) |+ (strlit "n",ValWord(n2w 200)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary fresh_environment_authorizations {F}(s t:state 64 F) te ret:
code s=guest_table ->heap_ptr_at s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te /\gas_cell t te 152=panSem.Word(n2w 0).
Proof.
intros C H A Room Run;destruct(fresh_environment_words s t te ret C H A Room Run)as[Result Words].
split;[exact Result|exact(Words 19 eq_refl)].
Qed.
End Qz9c5.

Module Qz9c6.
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
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Local Opaque evaluate guest_table.
Import Qz4eb Qz4da Qz4d9 Qz9c5.
Definition system_environment_setup:=match find_binding(strlit "te")(function_body guestFn_process_unchecked_system_transaction)
with Some(DecCall _ _ _ _ b)=>b|_=>Skip end.
Definition environment_store_steps:=List.repeat seq_second 5.
Section Setup.
Context {F:Type}(te sender target:word 64).
Definition setup_fields (s:state 64 F):=has_word s(strlit "te")te /\ has_word s(strlit "target")target /\
FLOOKUP(globals s)(strlit "vm_system_address")=Some(ValWord sender) /\heap_ptr_at s(heap_next te(n2w 200)) /\gas_cell s te 152=panSem.Word(n2w 0).
Definition setup_phase ds p:=forall s t,setup_fields s ->follows_route ds p s system_constructor t ->setup_fields t.
Lemma setup_store_step ds p off rhs:off<=88 ->p<>Store(increment(strlit "te")(n2w off))rhs ->
w2n te+200<=dimword 64 ->
(forall s v,setup_fields s ->eval s rhs=Some v ->N.of_nat(List.length(flatten v))<=4) ->
setup_phase ds p ->setup_phase(seq_second::ds)(Seq(Store(increment(strlit "te")(n2w off))rhs)p).
Proof.
intros Small Diff Room Width More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
destruct H as(T & K & G & Heap & Z);apply(More u last);[|exact Tail].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as[L Gl];
destruct(bounded_store_effect _ _ s u None _ 32 (increment_eval s _ te(n2w off)T)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v V;pose proof(Width s v (conj T(conj K(conj G(conj Heap Z)))) V);lia) W)as(_ & Keep) end.
unfold setup_fields,has_word,gas_cell,heap_ptr_at in *;rewrite L,Gl,Keep;[auto|right;rewrite !frame_slot_offset by lia;lia].
Qed.
Lemma quad_setup_width (s:state 64 F)a v:eval s(panLang.Load(Comb[One;One;One;One])a)=Some v ->
N.of_nat(List.length(flatten v))<=4.
Proof.
cbn[eval];destruct(eval s a)as[[[w]| |]|];intro E;try discriminate E.
destruct(is_wf_shape _ _)eqn:Q in E;try discriminate E.
pose proof((proj1 mem_loads_some_shape_eq) _ _ _ _ _ _ E)as Sh.
assert(Len:forall(xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)
by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,length_flatten_eq_size_of_shape;rewrite Sh;reflexivity.
Qed.
Lemma initialized_setup_fields:w2n te+200<=dimword 64 ->setup_phase environment_store_steps system_environment_setup.
Proof.
intro Room;unfold system_environment_setup,environment_store_steps;cbn[List.repeat].
repeat first [apply setup_store_step;[lia|discriminate|exact Room| |]|
solve[intros s v (T & K & G & Z) E;first[change(FLOOKUP(globals s)(strlit "vm_system_address")=Some v)in E;rewrite G in E;injection E as <-;change(1<=4);lia
|change(FLOOKUP(locals s)(strlit "target")=Some v)in E;unfold has_word in K;rewrite K in E;injection E as <-;change(1<=4);lia
|eapply quad_setup_width;exact E|injection E as <-;change(1<=4);lia]]].
intros s t H (_ & <-);exact H.
Qed.
End Setup.
End Qz9c6.

Module Qz9c7.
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
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Local Opaque evaluate guest_table.
Import Qz4eb Qz4da Qz4d9 Qz9c5.
Import alignment.
Import SourceSemantics.
Import Qz9c6 Qz752 Qz751 Qz319 Qz1ad Qz2f0 Qz437 Qz22 Qz2ff Qz4bf Qz9b6.
Definition system_environment_bind:=DecCall(strlit "te") One(strlit "te_new")[]system_environment_setup.
Definition environment_to_message:=binding_tail::environment_store_steps.
Definition system_message_binding:=path_mark system_to_message system_route_mark.
Example environment_message_route:unique_route environment_to_message system_message_binding system_environment_bind system_constructor.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma environment_allocation_fits {F}(s t:state 64 F)te ret:
code s=guest_table ->heap_ptr_at s te ->w2n te<=scratchStart ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
w2n te+200<=w2n(heap_next te(n2w 200))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(p & Old & Space & Lim & _) end.
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as <-.
exact(conj(Space Hi)Lim).
Qed.
Local Opaque guestAst.
Theorem constructed_system_environment input ctxt s0 k last target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start system_constructor last ->
has_word last(strlit "target")target ->
exists te,has_word last(strlit "te")te /\sourceBase<=w2n te /\w2n te+200<=scratchStart /\aligned 3 te /\
gas_cell last te 152=panSem.Word(n2w 0) /\heap_ptr_at last(heap_next te(n2w 200)) /\w2n te+200<=w2n(heap_next te(n2w 200)).
Proof.
intros D start At Last.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ environment_message_route (proj1 M) At)as(s & Site & Path).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Target:has_word s(strlit "target")target).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ environment_message_route ltac:(vm_compute;reflexivity) (proj1 Me) Path)in Last;exact Last. }
destruct(transaction_environment_heap start s system_environment_bind M Base eq_refl Site)as(te & Hp & Lo & Hi & Al).
destruct Path as(q & b & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s b environment_message_route (proj1 Me) Edge)as(pc & ls & rt & ret & z & (vs & Args & Lookup & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn Lookup)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(new_transaction_environment st z ret (proj1 Me) Run)as(p & Old & Eq & Next & Space);
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-;
pose proof(environment_allocation_fits st z te ret (proj1 Me) Hp Hi Run)as Bounds;
destruct(fresh_environment_authorizations st z te ret (proj1 Me) Hp Al ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia) Run)as[-> Zero] end.
lazymatch type of Tail with follows_route _ _ ?entry _ _=>set(b:=entry)in * end.
assert(Rb:reached Qz1d.entry_call start system_environment_setup b)by(eapply reached_child;[exact Site|exact Edge]).
assert(Sender:global_word b(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ Rb);change(global_word s0(strlit "vm_system_address")).
eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
destruct Sender as(sender & Sender).
assert(Fields:setup_fields te sender target b).
{ split;[unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Target.
- exact(conj Sender(conj Next Zero)). }
destruct(initialized_setup_fields te sender target ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia) b last Fields Tail)as(AtTe & _ & _ & HpLast & Value).
exists te;split;[exact AtTe|split;[exact Lo|split;[lia|auto 6]]].
Qed.
End Qz9c7.

Module Qz9c8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f5 Qz516 Qz9bd Qz3 Qz5 Qz1d Qz7e Qz19d Qz31f Qz46b Qz320 Qz4da Qz4bf Qz4be Qz9bc Qz2f4 Qz17 Qz5d6 ProtectedGlobal Qz1a2 Qz46c Qz196 Qz1 Qz1a3.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Import Qz9be.
Theorem reached_system_arguments {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start unchecked s ->
exists t d n,has_word s target t /\has_word s(strlit "data")d /\has_word s(strlit "data_n")n.
Proof.
intros C At;destruct(system_caller_checks false)as(D & Parents).
destruct(reached_incoming (system_header false)(fun _=>false)(sys_name false) D Parents Qz1d.entry_call start s (system_callee false)
C eq_refl eq_refl At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold sys_name in Name;apply bool_decide_spec in Name;subst fn.
destruct Enter as(vs & _ & Lookup & _);unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Visit)in Lookup.
assert(Fn:FLOOKUP guest_table un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in Lookup;change (system_callee false) with unchecked in Lookup.
destruct(_ && _)%bool eqn:Shapes in Lookup;[|discriminate Lookup].
pose proof(f_equal (fun x=>match x with Some (_, (l,_))=>l|None=>ls end) Lookup)as Loc;cbn iota beta in Loc;subst ls.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x b xs X Rest];subst;inversion Rest as[|a y b ys Y Tail];subst;inversion Tail as[|a z b zs Z Nil];subst;inversion Nil;subst.
destruct(shaped_one _ (eq_sym X))as[t ->];destruct(shaped_one _ (eq_sym Y))as[d ->];destruct(shaped_one _ (eq_sym Z))as[n ->].
exists t,d,n;repeat split;reflexivity.
Qed.

Import Qz9b6 Qz9c7 Qz9c6 Qz4d9.
Definition before_message:=seq_second::binding_tail::environment_to_message.
Example argument_path:unique_route before_message system_message_binding unchecked system_constructor.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_constructor_inputs {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start system_constructor s ->
exists t d n c len,has_word s target t /\has_word s(strlit "data")d /\has_word s(strlit "data_n")n /\
FLOOKUP(locals s)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord len]).
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ argument_path C At)as(sys & Site & Route).
destruct(reached_system_arguments _ _ C Site)as(t & d & n & T & D & N).
pose proof(path_code _ _ C _ _ Site)as Cs.
assert(Keep:forall key,List.In key [target;strlit "data";strlit "data_n"] ->
FLOOKUP(locals s)key=FLOOKUP(locals sys)key).
{ intros key [<-|[<-|[<-|[]]]];eapply (lexical_slot _ _ _ _ _ _ _ argument_path);first[exact Cs|exact Route|vm_compute;reflexivity]. }
destruct Route as(q & mid & [= <-] & First & q2 & after & [= <-] & Binding & Rest).
assert(Cm:code mid=guest_table)by(eapply child_code;[exact Cs|exact First]).
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local target]system_ext_tail)
mid system_ext_tail after)in Binding.
assert(Ca:code after=guest_table)by(eapply child_code;[exact Cm|exact Binding]).
pose proof(lexical_slot _ _ _ _ (strlit "code") _ _ environment_message_route ltac:(vm_compute;reflexivity) Ca Rest)as KeptCode.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cm Fn L)as Bad;discriminate Bad end.
- match goal with H:shape_of ?v=Comb[One;One] |- _=>destruct(shaped_pair v H)as(c & len & ->)end.
exists t,d,n,c,len;unfold has_word;rewrite (Keep target),(Keep(strlit "data")),(Keep(strlit "data_n")),KeptCode;
try solve[cbn[List.In];tauto];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz9c8.

Module Qz9c9.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657 Qz72.
Import Qz6b5 Qz682 Qzdb.
Definition block_tail_writes (base a:word 64):=a<>(base+n2w 56)%w /\a<>(base+n2w 64)%w /\a<>(base+n2w 72)%w.
Lemma block_clear_effect {F}(s t:state 64 F) base off:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->evaluate(set_zero_field off,s)=(None,t) ->
globals t=globals s /\forall a,a<>(base+n2w off)%w ->memory t a=memory s a.
Proof.
intros G Run;destruct(store_keeps_bindings _ _ _ _ Run) as(_ & Gl);split;[exact Gl|].
assert(Addr:eval s(global_field(strlit "bs")(n2w off))=Some(ValWord(base+n2w off)%w)).
{ unfold global_field;cbn [eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_scalar s t _ (panLang.Const(n2w 0)) _ (Word(n2w 0)) Addr eq_refl Run))).
Qed.
Theorem block_extra_result {F}(s t:state 64 F) base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->heap_ptr_at s hp ->
aligned 3 hp ->sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(block_extra,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
records_in_order t base hp stop [account_index_table] /\
forall a,w2n a+8<=w2n hp ->block_tail_writes base a ->memory t a=memory s a.
Proof.
intros M G Hp Al Low Room Limit Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & W1 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(v & W2 & Last).
destruct(block_clear_effect s u base 56 G W1) as(G1 & F1).
destruct(block_clear_effect u v base 64 ltac:(rewrite G1;exact G) W2) as(G2 & F2).
assert(C:@record_tail_contract F(strlit "bs")80 [account_index_table](record_chain(strlit "bs")account_index_table journal_tail)).
{ apply record_chain_sound;[now right|vm_compute;reflexivity|intros r [<-|[]];vm_compute;discriminate|intros r []|apply journal_tail_checked]. }
destruct(C v t base hp ret (mapped_preserved _ _ _ _ W2 (mapped_preserved _ _ _ _ W1 M)) ltac:(rewrite G2,G1;exact G)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact Hp) Al Low Room Limit Last) as(stop & H & A & End & Result & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact End|split;[exact Result|]]]].
intros a Bound (D1 & D2 & D3);rewrite(Frame a Bound),F2,F1;try assumption;[reflexivity|].
intros r [<-|[]];exact D3.
Qed.
End Qz9c9.

Module Qz9ca.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682.
Import Qz6af Qzdb Qz183.

Import Qz2a0 Qz7f Qz2f5 Qz6ad Qz6ae.
Import Qz6b2.
Import Qz6b3.
Import Qz6b0 Qz6b1.
Lemma records_order_frame {F}(s t:state 64 F) base lo hi rows width (untouched:word 64->Prop):
records_in_order s base lo hi rows ->w2n base+width<=w2n lo ->
memaddrs t=memaddrs s ->
(forall r,List.In r rows ->record_offset r+8<=width /\untouched(base+n2w(record_offset r))%w) ->
(forall a,w2n base+width<=w2n a ->untouched a) ->
(forall a,w2n a+8<=w2n hi ->untouched a ->memory t a=memory s a) ->
records_in_order t base lo hi rows.
Proof.
intros Table;revert lo Table;induction rows as[|r rs IH];intros lo Table Begin Dom Fields High Frame;[exact Table|].
destruct Table as(tab & stop & L & (Slot & Bound & Empty) & R & Tail).
destruct(Fields r(or_introl eq_refl)) as(Offset & Safe).
pose proof(w2n_lt hi) as Lim.
exists tab,stop;split;[exact L|split;[|split;[exact R|apply(IH stop Tail ltac:(lia) Dom);[intros r' I;apply Fields;now right|exact High|exact Frame]]]].
split;[destruct Slot as(D & Read);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Frame;[exact Read|rewrite frame_slot_offset by lia;lia|exact Safe]]|split;[exact Bound|]].
apply(empty_header_transport s t stop stop tab _ _ _ Empty ltac:(lia) Dom).
intros k K;unfold gas_cell;apply Frame;[rewrite frame_slot_offset by lia;lia|apply High;rewrite frame_slot_offset by lia;lia].
Qed.


Lemma record_lists_append {F}(s:state 64 F) base lo mid hi rows more:
w2n mid<=w2n hi ->records_in_order s base lo mid rows ->records_in_order s base mid hi more ->
records_in_order s base lo hi (rows++more).
Proof.
intros Grow;revert lo;induction rows as[|r rs IH];intros lo H T.
- change(w2n lo<=w2n mid) in H;cbn [app];destruct more as[|x xs];[cbn [records_in_order] in *;lia|].
destruct T as(tab & stop & A & Table & B & Tail);exists tab,stop;split;[lia|auto].
- destruct H as(tab & stop & L & Table & E & Tail);exists tab,stop;split;[exact L|split;[exact Table|split;[lia|exact(IH stop Tail T)]]].
Qed.
End Qz9ca.

Module Qz9cb.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657 Qz72.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Theorem block_record_tables {F}(s t:state 64 F) base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(block_state_fields,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\exists stop,heap_ptr_at t stop /\aligned 3 stop /\
w2n hp<=w2n stop<=w2n heap_limit /\records_in_order t base hp stop (block_rows++[account_index_table]).
Proof.
intros M G P Al Low B Limit Run.
split;[rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,s) (proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact G|].
rewrite block_initializer_shape in Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store) as(_ & Gu).
destruct(record_sequence_prefix (strlit "bs")80 block_rows block_extra u t base hp ret (or_intror eq_refl) block_rows_checked
(mapped_preserved _ _ _ _ Store M) ltac:(rewrite Gu;exact G) ltac:(unfold heap_ptr_at;rewrite Gu;exact P) Al Low B Limit Tail)
as(mid & after & (Ptr & A & Grow & Prefix & _) & Map & _ & Bind & Extra).
destruct(block_extra_result mid t base after ret Map Bind Ptr A ltac:(lia) ltac:(lia) ltac:(lia) Extra)
as(stop & Final & Aligned & End & Last & Same).
exists stop;split;[exact Final|split;[exact Aligned|split;[lia|]]].
apply(record_lists_append t base hp after stop block_rows [account_index_table] ltac:(lia));[|exact Last].
apply(records_order_frame mid t base hp after block_rows 80 (block_tail_writes base) Prefix B (proj1(evaluate_invariants _ _ _ _ Extra))).
- intros r In;pose proof(planned_offsets 80 block_rows block_rows_checked r In) as Width;split;[exact Width|].
assert(L:w2n base+80<dimword 64) by(pose proof(w2n_lt hp);lia).
assert(Small:record_offset r<=48) by(cbv [block_rows List.In] in In;repeat destruct In as[<-|In];try contradiction;vm_compute;discriminate).
unfold block_tail_writes;repeat split;intro E;apply(f_equal w2n) in E;rewrite !frame_slot_offset in E by lia;lia.
- intros a H;unfold block_tail_writes;repeat split;intro E;subst a;rewrite frame_slot_offset in H by(pose proof(w2n_lt hp);lia);lia.
- exact Same.
Qed.
End Qz9cb.

Module Qz9cc.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz2ff Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.
Definition block_allocation_mark(p:prog 64):=match p with
|Seq (panLang.Call(Some(Some(Global,k),None)) f _) _=>bool_decide(k=strlit "bs" /\ f=strlit "alloc")
|_=>false end.
Definition block_creation:=Seq(allocate_global_bytes(strlit "bs")80)block_state_fields.
Example block_factory_position:prefix_target block_allocation_mark [] (function_body guestFn_state_init)=Some block_creation.
Proof. reflexivity. Qed.
Theorem state_init_record_tables {F}(s t:state 64 F) ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base stop,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\sourceBase<=w2n base /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+80<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 80)) stop (block_rows++[account_index_table]).
Proof.
intros M Arenas Run;set(root:=function_body guestFn_state_init) in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)
as(u & last & Path & At & _ & Whole).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(arena_check_sound _ block_setup_env_sound (before_mark block_allocation_mark root)
ltac:(vm_compute;reflexivity) s pre _ M Arenas Cut Logic.I) as (base & fp & sp & Ptr & Ord).
pose proof(f_equal snd Data) as G;change(globals pre=globals u) in G;unfold arena_pointers in Ptr;rewrite G in Ptr.
destruct Ord as(Low & Limit & _);pose proof(path_mapped _ _ _ _ M At) as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 base (proj1 Mu)(proj1 Ptr) Limit eq_refl Alloc) as(Room & High & Al & Gl).
set(h:=heap_next base(n2w 80)) in *.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base)) by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:heap_ptr_at mid h) by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(block_record_tables mid last base h ret (mapped_preserved _ _ _ _ Alloc Mu) B H Al ltac:(lia) Room High Init)
as(Binding & stop & Post & A & End & Tables).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole) as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z)) in All;rewrite Run in All;injection All as <-.
pose proof(f_equal fst Keep) as Mem;change(memory t=memory last) in Mem.
pose proof(f_equal snd Keep) as G2;change(globals t=globals last) in G2.
pose proof(mapped_preserved _ _ _ _ Run M) as Mt;pose proof(mapped_preserved _ _ _ _ Whole Mu) as Ml.
assert(Dom:memaddrs t=memaddrs last) by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,stop;split;[rewrite G2;exact Binding|split;[exact Low|split;[unfold heap_ptr_at;rewrite G2;exact Post|split;[exact A|split;[lia|]]]]].
apply(records_order_frame last t base h stop _ 80 (fun _=>True) Tables Room Dom).
- intros r Inside;split;[|exact Logic.I];apply in_app_or in Inside as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End Qz9cc.

Module Qz9cd.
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
Example block_record_floor_checks:
forallb(excluded_entry block_allocation_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry block_allocation_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_block_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark early_calls a=true ->block_allocation_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 block_record_floor_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem block_record_permanent_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
block_allocation_mark p=true ->reached Qz1d.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_block_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_block_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_block_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ block_allocation_mark (proj2 block_record_floor_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qz9cd.

Module Qz9ce.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Section Environment.
Variable ptr slot:word 64.
Variable contents:panSem.word_lab 64.
Definition environment_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\ has_word s(strlit "te")ptr /\
(paid=true ->gas_cell s msg 8=panSem.Word ptr) /\w2n slot<w2n msg /\memory s slot=contents.
Definition environment_phase {F} paid ds p:=forall(s last:state 64 F) msg,environment_fact paid s msg ->
follows_route ds p s system_route last ->environment_fact true last msg.
Definition environment_effect {F} paid next p:=forall(s t:state 64 F) msg,environment_fact paid s msg ->evaluate(p,s)=(None,t) ->environment_fact next t msg.
Lemma environment_sequence {F} paid next a b ds:a<>b ->@environment_effect F paid next a ->
@environment_phase F next ds b ->@environment_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma environment_written {F} paid next s t msg off rhs:
off<176 ->environment_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 8=panSem.Word ptr) ->environment_fact next t msg.
Proof.
intros Off (Map & M & Region & Environment & _ & Small & Old) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|split;[unfold has_word;rewrite L;exact Environment|split;[exact Keep|split;[exact Small|]]]]]].
destruct Region as(hp & fp & sp & P & Ord & Top);rewrite <-Old;apply(store_above s t _ _ (msg+n2w off)%w(w2n msg) Map (increment_eval s _ msg(n2w off)M) ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) W slot Small).
Qed.
Lemma before_environment_store {F} off rhs:off<176 ->@environment_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros Off s t msg H W;eapply environment_written;[exact Off|exact H|exact W|discriminate]. Qed.
Lemma environment_write {F}:@environment_effect F false true(Store(increment(strlit "m")(n2w 8))(Var Local(strlit "te"))).
Proof.
intros s t msg H W;eapply environment_written with(off:=8);[lia|exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) : eval s(Var Local(strlit "te"))=Some(ValWord ptr)) W))).
Qed.
Lemma later_environment_store {F} off e:8<off<176 ->@environment_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply environment_written with(off:=off);[lia|exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & _ & Gas & _).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma environment_skip {F}:@environment_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma environment_end {F}:@environment_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma environment_table {F} key args b ds:key<>strlit "m" ->key<>strlit "te" ->b<>function_body guestFn_htab_new ->
@environment_phase F true ds b ->@environment_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Environment & Paid & Small & Old) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 8)%w L Map B)) as Frame;
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ slot L Map B))as SlotFrame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
destruct(SlotFrame _ _ _ Ptr Ord ltac:(lia))as(_ & _ & _ & _ & Kept).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Environment]|].
split;[|split;[exact Small|cbn[set_var set_locals memory];rewrite Kept;exact Old]].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

Lemma installed_environment_fields {F}:@environment_phase F false system_field_steps system_fields.
Proof.
repeat first [exact environment_end|
eapply environment_sequence;[discriminate|first[apply environment_write|apply before_environment_store;reflexivity|apply later_environment_store;split;reflexivity|apply environment_skip]|]|
apply environment_table;[discriminate|discriminate|discriminate|]].
Qed.
End Environment.
End Qz9ce.

Module Qz9cf.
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
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz87a Qz29c Qz29b.
Theorem fresh_message_words {F}(s t:state 64 F) m ret:
code s=guest_table ->heap_ptr_at s m ->aligned 3 m ->w2n m+176<=dimword 64 ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\zero_words_before t m 22.
Proof.
intros C Hp Al Room E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(base & At & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m")base) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
split;[reflexivity|].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
exact(branch_clear_words entry z m p ls2 rt2 val Ce L2 Al Room Clear).
Qed.
End Qz9cf.

Module Qz9d0.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Definition system_scalar_rhs:list(exp 64):=[
Var Global(strlit "be");Var Local(strlit "te");Var Global(strlit "vm_system_address");
Var Local(strlit "target");Var Local(strlit "data");Var Local(strlit "data_n");
RField 0 (Var Local(strlit "code"));RField 1 (Var Local(strlit "code"));
Const(n2w 30000000);Panop Mul [Const(n2w 97920);Const(n2w 16)]].
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Definition scalar_inputs:=forall (s:state 64 F),locals s=locals entry ->globals s=globals entry ->
forall e,List.In e system_scalar_rhs ->forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=1.
Definition flag_fact (early:bool)(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
gas_cell s msg 136=gas_cell entry msg 136 /\(early=true ->locals s=locals entry /\globals s=globals entry).
Definition flag_phase early ds p:=forall s last,flag_fact early s ->follows_route ds p s system_route last ->gas_cell last msg 136=gas_cell entry msg 136.
Lemma flag_store early off e ds b:
(early=true /\ off+8<=136 /\List.In e system_scalar_rhs \/136<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs ->
flag_phase early ds b ->flag_phase early (seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last (Map & M & Region & Old & Eq) (q & u & [= <-] & Edge & Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as(L & G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply mapped_preserved;eassumption|split;[unfold has_word;now rewrite L|split;[eapply region_globals;eassumption|split]]].
- destruct Region as(hp & fp & sp & Ptr & Ord & End);pose proof(w2n_lt hp)as Top;rewrite <-Old;unfold gas_cell.
destruct Bound as[(-> & Small & Member)|Large].
+ destruct(Eq eq_refl)as(Le & Ge).
destruct(bounded_store_effect _ _ s u None _ 8 (increment_eval s _ msg(n2w off) M)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia) Run)as(_ & Keep).
apply Keep;right;rewrite !frame_slot_offset by lia;lia.
+ apply(store_above s u _ _ (msg+n2w off)%w(w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) Run);rewrite frame_slot_offset by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma flag_table early key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
flag_phase false ds b ->flag_phase early (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last (Map & M & (hp & fp & sp & Ptr & Ord & End) & Old & Eq) (q & u & [= <-] & Edge & Tail).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 136)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold gas_cell;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma flag_skip early ds b:Skip<>b ->flag_phase early ds b ->flag_phase early (seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end;eapply More;eassumption.
Qed.
Theorem constructed_flag_footprint:scalar_inputs ->flag_phase true system_field_steps system_fields.
Proof.
intro Width;repeat first [apply flag_store;[first[right;split;reflexivity|left;split;[reflexivity|split;[apply N.leb_le;reflexivity|cbn[system_scalar_rhs List.In];tauto]]]|discriminate|exact Width|]|
apply flag_table;[discriminate|discriminate|]|apply flag_skip;[discriminate|]].
intros s last (_ & _ & _ & Old & _) (_ & <-);exact Old.
Qed.
End Flag.

Theorem system_flag_after_fields {F}(entry last:state 64 F) msg te target data len be sender c n:
mapped entry ->has_word entry(strlit "m")msg ->allocated_region entry msg ->
has_word entry(strlit "te")te ->has_word entry(strlit "target")target ->
has_word entry(strlit "data")data ->has_word entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry system_route last ->
gas_cell last msg 136=gas_cell entry msg 136.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(constructed_flag_footprint entry msg _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold has_word in *;cbn[system_scalar_rhs List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as <-;reflexivity.
Qed.
End Qz9d0.

Module Qz9d1.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz31c Qz4dc Qz9ba Qz9be Qz9c0 Qz9bc Qz9b6 Qz4bf Qz9c1 Qz60f Qz5f2 Qz743 Qz1a3 Qz2ff Qz516.
Import Qz162 Qz9c7 Qz9ce Qz73d Qz2f0 Qz437 Qz22.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz9cf.
Lemma fresh_flag_region {F}(s t:state 64 F) ret:code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\allocated_region t m /\gas_cell t m 136=panSem.Word(n2w 0).
Proof.
intros C Arena Run;destruct(constructed_region s t ret C Arena Run)as(m & -> & R).
destruct(new_message_heap_prefix s t _ C Run)as(p & Hp & V & _);injection V as <-.
destruct Arena as(hp & fp & sp & (H & _) & Ord);unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h & f & a & _ & _ & Bound);pose proof(w2n_lt h);lia).
destruct(fresh_message_words s t hp _ C H ltac:(unfold ordered_arenas in Ord;tauto) Fit Run)as(_ & Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero 17 eq_refl)]].
Qed.
End Qz9d1.

Module Qz9d2.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz31c Qz4dc Qz9ba Qz9be Qz9c0 Qz9bc Qz9b6 Qz4bf Qz9c1 Qz60f Qz5f2 Qz743 Qz1a3 Qz2ff Qz516.
Import Qz162 Qz9c7 Qz9ce Qz73d Qz2f0 Qz437 Qz22.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz9cf Qz9d0 Qz9c8 Qz9d1.
Local Abbreviation fields:=Qz4dc.system_fields.
Local Abbreviation steps:=Qz4dc.system_field_steps.
Example message_flag_route:unique_route steps system_route_mark fields system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_system_transfer_flag input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start system_route last ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->gas_cell last msg 136=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Steps))as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(reached_constructor_inputs _ _ C At)as(ptr & d & n & c & len & T & Data & Len & Code).
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & _).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached Qz1d.entry_call start fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,global_word s0 key ->global_word u key).
{ intros key H;apply(reached_global_word _ _ _ _ _ Ru);exact H. }
assert(Be:global_word u(strlit "be"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:global_word u(strlit "vm_system_address"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be & Be);destruct Send as(sender & Send).
inversion New;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map)as Mu;destruct(fresh_flag_region st _ _ (proj1 Map) Arena B)as(m & -> & Region & Zero) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:has_word entry(strlit "m")m)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold has_word in M;rewrite(lexical_slot _ _ _ _ (strlit "m") entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu) Rest)in M.
unfold has_word in W;rewrite W in M;injection M as <-.
rewrite(system_flag_after_fields entry last m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Qz9d2.

Module Qz9d3.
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

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz514 Qz1b Qza1.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import Qz6d3 Qz6d5 Qz6d4 Qz4b.
Import Qz6d6 Qz39b Qz638 Qz1d Qz5d5 Qz2f0 Qz22 Qz63c Qz63b.
Import SourceSemantics Parameters.
Import alignment.
Import Qz4d0 Qz50 Qz19d Qz162 Qz4cb Qz437 Qz39b.
Import ffi.





Definition returned_packet {F}(t:state 64 F) out :=
exists sp fp,holds(saved_arena_packet out sp fp)(memory t) /\
(sp=n2w 0 \/ (w2n sp<=scratchEnd /\ aligned 3 sp /\safe_frame_mark sp fp)).
Definition returned_frame_marks {F}(mid:state 64 F) frame :=
w2n heap_limit<=w2n frame /\w2n frame+280<=dimword 64 /\
exists sp fp,gas_cell mid frame 208=panSem.Word sp /\gas_cell mid frame 224=panSem.Word fp /\
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Lemma inner_exit_after_outer {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro R;induction R;[reflexivity|eapply N.le_trans;[exact IHR|eapply child_exit_clock;eassumption]]. Qed.
End Qz9d3.

Module Qz9d4.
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
Import Qz4be Qz3e.
Import Qz4bf Qz4d0 Qz4d2.
Fixpoint route_keeps_local key ds (p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::rest,Seq a _=>framed key a &&route_keeps_local key rest a
|seq_second::rest,Seq a b=>framed key a &&route_keeps_local key rest b
|conditional_yes::rest,If _ a _=>route_keeps_local key rest a
|conditional_no::rest,If _ _ b=>route_keeps_local key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&route_keeps_local key rest b
|_,_=>false end.
Theorem routed_local {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
route_keeps_local key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;try apply andb_true_iff in Frame as(Safe & Next).
all:rewrite(IH _ _ Tail ltac:(eassumption) Cu Steps).
1,2:inversion Edge;subst;[reflexivity|];eapply(framed_sound _ _ Safe);[eassumption|exact Logic.I].
1,2:inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
Example msg_routes_keep_pointer:route_keeps_local(strlit "msg")to_ordinary route_body=true /\
route_keeps_local(strlit "msg")to_create route_body=true /\route_keeps_local(strlit "msg")to_child creation_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz9d4.

Module Qz9d5.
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

Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz31c Qz73e Qz73f Qz19a Qz740 Qz741 Qz4dc.
Local Opaque guest_table guestAst evaluate route_body creation_body create_route.
Import Qz9d4 Qz743 Qz4d6.
Lemma timed_wrapper_pointer {F} ds mark body goal (start last:state 64 F) msg:
unique_route ds mark body goal ->route_keeps_local(strlit "msg")ds body=true ->code start=guest_table ->
reached Qz1d.entry_call start goal last ->has_word last(strlit "msg")msg ->
exists en,clock last<=clock en /\ reached Qz1d.entry_call start body en /\has_word en(strlit "msg")msg.
Proof.
intros U K C At Msg;destruct(recover_route _ _ _ _ _ _ U C At) as(en & R & Steps).
exists en;split;[exact(lexical_clock _ _ _ _ _ Steps)|split;[exact R|]].
unfold has_word in *;rewrite <-(routed_local _ _ _ _ _ en last U K (path_code _ _ C _ _ R) Steps);exact Msg.
Qed.
Theorem routed_message_extent {F}(start s:state 64 F) ptr lower:mapped start ->earlier_constructors start lower ->
lower<=clock s ->reached Qz1d.entry_call start route_body s ->has_word s(strlit "msg")ptr ->w2n ptr+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(timed_message_operand _ _ _ _ _ _ _ _ route_callers (proj1 Map) Site Msg) as(p & u & Time & Calls & At & Arg & Same).
destruct Calls as[<-|[<-|[]]].
- assert(Env:forall x,reached Qz1d.entry_call start system_constructor x ->clock u<=clock x ->mapped x /\guest_arenas x).
{ intros x Rx Earlier;split;[split;[exact(path_code _ _ (proj1 Map) _ _ Rx)|rewrite(reached_domain _ _ _ _ Rx);exact(proj2 Map)]|exact(Constructors _ x (or_introl eq_refl) Rx ltac:(lia))]. }
destruct(proj1(local_system_message_funded start u ptr (proj1 Map) At Arg Env)) as(hp & fp & sp & _ & Ord & End & _);unfold ordered_arenas in Ord;lia.
- destruct(local_transaction_region_at_call start u ptr Map ltac:(intros x Rx Earlier;exact(Constructors _ x (or_intror eq_refl) Rx ltac:(lia))) At Arg)
as(hp & fp & sp & _ & Ord & End);unfold ordered_arenas in Ord;lia.
Qed.
Theorem process_message_extent {F}(start s:state 64 F) msg lower:mapped start ->earlier_constructors start lower ->
lower<=clock s ->reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(timed_message_operand _ _ _ _ _ _ _ _ process_callers (proj1 Map) Site Msg) as(p & u & Time & Calls & At & Arg & Same).
destruct msg_routes_keep_pointer as(Ord & Cre & Child);destruct Calls as[<-|[<-|[]]].
- destruct(timed_wrapper_pointer _ _ _ _ start u msg child_route_checked Child (proj1 Map) At Arg) as(en & Before & Entry & Ptr).
destruct(timed_message_operand _ _ _ _ _ _ _ _ creation_callers (proj1 Map) Entry Ptr) as(q & z & Early & [<-|[]] & Visit & Z & _).
destruct(timed_wrapper_pointer _ _ _ _ start z msg create_route_checked Cre (proj1 Map) Visit Z) as(rt & Earlier & Rt & Word).
exact(routed_message_extent start rt msg lower Map Constructors ltac:(lia) Rt Word).
- destruct(timed_wrapper_pointer _ _ _ _ start u msg ordinary_route_checked Ord (proj1 Map) At Arg) as(rt & Earlier & Rt & Word).
exact(routed_message_extent start rt msg lower Map Constructors ltac:(lia) Rt Word).
Qed.
End Qz9d5.

Module Qz9d6.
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
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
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
Import Qz62f Qz5fa Qz4b8 Qz3a5 Qz63 Qz4cb Qz4b Qz349.
Import alignment.

Import Qz630 Qz4b9 Qze5 Qz6d7 Qz2a3 Qz9d3 Qz50 Qz1 Qz4d0.
Definition opening_entry_observer (p:prog 64):=match p with
|Dec _ _ _ (DecCall k One f _ _) =>bool_decide(k=strlit "child") && bool_decide(f=strlit "frame_new")
|_=>false end.
Example opening_entry_excludes_writers:forallb(excluded_entry opening_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_entry_excludes_setup:forallb(excluded_entry opening_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem opening_entry_arenas {F}(start s:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_open_body s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P At Bound.
refine(paired_source_arena opening_entry_observer start s frame_open_body lower opening_entry_excludes_writers opening_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.


Lemma opening_uses_clock {F}(s t:state 64 F) v:
evaluate(frame_open_body,s)=(Some(panSem.Return v),t) ->clock t<clock s.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & z & _ & Bind & ->).
exact(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Bind).
Qed.
Theorem wrapper_frame_record {F}(start s t:state 64 F) body frame lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
(body=process_body \/body=creation_body) ->reached Qz1d.entry_call start body s ->
evaluate(body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
frame_record frame.
Proof.
intros M B U P Kind At Run Time.
assert(Origin:exists en opened,reached body s frame_open_body en /\
evaluate(frame_open_body,en)=(Some(panSem.Return(ValWord frame)),opened)).
{ destruct Kind as[->| ->].
- destruct(process_open_origin _ s s t frame (path_code _ _ (proj1 M) _ _ At) (reached_root _ _) Run)
as(en & opened & Reach & Call & _);exists en,opened;auto.
- destruct(created_open_origin _ s s t frame (path_code _ _ (proj1 M) _ _ At) (reached_root _ _) Run)
as(mid & (en & opened & Reach & Call & _) & _);exists en,opened;auto. }
destruct Origin as(en & opened & Reach & Call).
pose proof(inner_exit_after_outer _ _ _ _ Reach)as Bound;rewrite Run,Call in Bound;cbn [snd]in Bound.
pose proof(opening_uses_clock _ _ _ Call)as Strict.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(opening_entry_arenas start en (lower+1) M B U P Site ltac:(lia))
as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & End & _).
assert(Arena:frame_arena en)by(exists fp,sp;auto).
destruct(open_returns_record _ _ _ (path_code _ _ (proj1 M) _ _ Site) Arena Call)as(ptr & R & Record).
injection R as ->;exact Record.
Qed.
End Qz9d6.

Module Qz9d7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Definition system_mark_key:=strlit "system_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition system_capture k sh e:=match sh with One=>bool_decide(k=system_mark_key) && operand_eq e output_scratch|_=>false end.
Definition system_guard (e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=system_mark_key) && bool_decide(w=n2w 0)|_=>false end.
Lemma system_guard_eq e:system_guard e=true ->e=nonzero_guard system_mark_key.
Proof.
unfold system_guard;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive system_phase:=unseen|captured|guarded.
Definition keep_decl phase k:=if bool_decide(k<>system_mark_key /\k<>strlit "out") then phase else unseen.
Definition keep_left phase p:=if framed system_mark_key p && framed(strlit "out") p then phase else unseen.
Definition capture_phase phase k sh e:=if system_capture k sh e then captured else keep_decl phase k.
Definition guard_phase phase e:=match phase with captured=>if system_guard e then guarded else unseen|_=>unseen end.
Definition system_checked_call phase f (args:list(exp 64)):=match args with [Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=system_mark_key) then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint system_checked phase(p:prog 64):=match p with
|Dec k sh e q=>system_checked(capture_phase phase k sh e)q
|If g a b=>system_checked(guard_phase phase g)a &&system_checked unseen b
|Seq a b=>system_checked phase a &&system_checked(keep_left phase a)b
|While _ q=>system_checked unseen q
|DecCall _ _ f args q=>system_checked_call phase f args &&system_checked unseen q
|panLang.Call(Some(_,Some(_,(_,q)))) f args=>system_checked_call phase f args &&system_checked unseen q
|panLang.Call _ f args=>system_checked_call phase f args
|_=>true end.
Definition system_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=system_checked unseen(fst(snd(snd d))).
Example all_system_releases_guarded:forallb system_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma system_check_callee {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz7e.entry_call s f args b ls sh ->system_checked unseen b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_system_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=Qz1d.entry_call.
Definition observed phase(s:state 64 F):=match phase with unseen=>True|_=>
exists out w capture sh q,reached root start(Dec system_mark_key sh output_scratch q)capture /\
has_word capture(strlit "out")out /\gas_cell capture out 80=panSem.Word w /\has_word s(strlit "out")out /\has_word s system_mark_key w /\(phase=guarded ->w<>n2w 0) end.
Lemma preserve_observed phase (s u:state 64 F):
FLOOKUP(locals u)system_mark_key=FLOOKUP(locals s)system_mark_key ->
FLOOKUP(locals u)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->observed phase s ->observed phase u.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros L O (out & w & st & sh & q & At & K & Cell & Out & M & N);
exists out,w,st,sh,q;unfold has_word in *;rewrite L,O;auto 8.
Qed.
Lemma capture_observed phase k sh e q (s:state 64 F) v:
reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed phase s ->
observed(capture_phase phase k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold capture_phase;destruct(system_capture k sh e) eqn:Q.
- destruct sh;try discriminate Q;apply andb_true_iff in Q as (Key & ReadExpr);apply bool_decide_spec in Key;apply operand_identical in ReadExpr;subst k e.
destruct(shaped_one v(eq_sym Sh)) as (w & ->);destruct(frame_operand_cell _ _ _ _ V) as (out & O & Cell).
exists out,w,s,One,q;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
- unfold keep_decl;destruct(bool_decide _) eqn:Good;[apply bool_decide_spec in Good|exact I].
apply(preserve_observed phase s _);try exact Old;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Lemma true_guard_observed phase g (s:state 64 F) w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->
observed phase s ->observed(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On (out & mark & capture & sh & q & R & K & Cell & O & M & _).
unfold guard_phase;destruct(system_guard g) eqn:Q;[|exact I];apply system_guard_eq in Q;subst g.
exists out,mark,capture,sh,q;split;[exact R|split;[exact K|split;[exact Cell|split;[exact O|split;[exact M|intros _ Z;subst mark]]]]].
cbn [nonzero_guard eval] in G;rewrite M in G;injection G as <-;discriminate On.
Qed.
Theorem system_release_phase p s:code start=guest_table ->reached root start p s ->
exists phase,system_checked phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (phase & Check & Ob);pose proof(path_code _ _ C _ _ Site) as Code;destruct H;cbn [system_checked] in Check.
+ exists(capture_phase phase x sh e);split;[exact Check|eapply capture_observed;eassumption].
+ exists phase;apply andb_true_iff in Check;tauto.
+ exists(keep_left phase p);apply andb_true_iff in Check;split;[tauto|].
unfold keep_left;destruct(_ && _)%bool eqn:Kept;[apply andb_true_iff in Kept as (K & O)|exact I].
apply(preserve_observed phase s u);[exact(framed_sound _ _ K _ _ _ H I)|exact(framed_sound _ _ O _ _ _ H I)|exact Ob].
+ apply andb_true_iff in Check as (A & B);destruct(negb _) eqn:On.
* exists(guard_phase phase g);split;[exact A|exact(true_guard_observed _ _ _ _ H On Ob)].
* exists unseen;exact(conj B I).
+ exists unseen;split;[exact(system_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact(system_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
End Observed.
Theorem guarded_system_words {F} (start s:state 64 F) scratch frame:
code start=guest_table ->reached Qz1d.entry_call start(release_call(strlit "scratch_release")(scratch_operand system_pair))s ->
pair_words system_pair s scratch frame ->scratch<>n2w 0 /\
exists out capture sh q,reached Qz1d.entry_call start(Dec system_mark_key sh output_scratch q)capture /\
has_word capture(strlit "out")out /\gas_cell capture out 80=panSem.Word scratch /\has_word s(strlit "out")out /\gas_cell s out 88=panSem.Word frame.
Proof.
intros C Site (M & out & O & Fm);destruct(system_release_phase start _ s C Site) as (phase & Q & Ob).
destruct phase;try discriminate Q;destruct Ob as (p & mark & st & sh & q & At & K & Cell & P & Local & NZ).
unfold has_word in M,O,P,Local;change(FLOOKUP(locals s)system_mark_key=Some(ValWord scratch)) in M;rewrite M in Local;injection Local as <-.
rewrite O in P;injection P as <-;split;[exact(NZ eq_refl)|exists out,st,sh,q;auto 7].
Qed.
End Qz9d7.

Module Qz9d8.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz7e Qz19d Qz1d Qz46c Qz349 Qz5f2 Qz5f3 Qz5f4 Qz9d7 Qz34b Qzdb Qz633.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Example system_mark_definition:
system_mark_dec=Dec(strlit "system_mark")One output_scratch system_guard_seq.
Proof. vm_compute;reflexivity. Qed.
Example system_len_definition:
system_len_dec=Dec(strlit "system_ret_n")One (panLang.Load One(retention_output 48)) system_copy_then_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_guard_definition:
exists g,system_mark_guard=If g system_len_dec panLang.Skip.
Proof. eexists;vm_compute;reflexivity. Qed.
Example system_guard_sequence:
exists q,system_guard_seq=Seq system_mark_guard (panLang.Return q).
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma declaration_child_value {F} key sh e p (s t:state 64 F):
child_run(Dec key sh e p)s p t ->
exists value,eval s e=Some value /\t=set_var key value s.
Proof. intro Edge;inversion Edge;subst;eauto. Qed.
Lemma branch_child_same_state {F} g l r p (s t:state 64 F):
child_run(If g l r)s p t ->t=s.
Proof. intro Edge;inversion Edge;reflexivity. Qed.
Local Opaque system_mark_dec system_guard_seq system_mark_guard system_len_dec system_copy_then_pair.
End Qz9d8.

Module Qz9d9.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz7e Qz19d Qz1d Qz46c Qz349 Qz5f2 Qz5f3 Qz5f4 Qz9d7 Qz34b Qzdb Qz633.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz9d8 Qz5f5 Qz5fa Qz3a5 Qz3e Qz1a2.
Local Opaque system_mark_dec system_incorporate_then_mark system_out_tail system_out_bind message_wrapper.

Lemma binding_child_cases {F} key shape f args tail (s t:state 64 F) p:
child_run(DecCall key shape f args tail)s p t ->
(exists ls rt,Qz7e.entry_call s f args p ls rt /\t=set_locals ls(dec_clock s)) \/
(exists body ls rt value returned,Qz7e.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),returned) /\
p=tail /\ t=set_var key value(set_locals(locals s)returned)).
Proof.
intro Step;inversion Step;subst;[left;do 2 eexists;split;[eassumption|reflexivity]|right;do 5 eexists;repeat split;try eassumption;reflexivity].
Qed.
Example system_tail_distinct_from_wrapper:system_out_tail<>message_wrapper.
Proof. vm_compute;discriminate. Qed.
End Qz9d9.

Module Qz9da.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz639 Qz9d8 Qz9d9 Qz5f5 Qz5f4 Qz34b Qz3e.

Example retention_keeps_scratch_mark:framed(strlit "system_mark")system_return_copy=true.
Proof. vm_compute;reflexivity. Qed.
End Qz9da.

Module Qz9db.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz7e Qz19d Qz1d Qz46c Qz349 Qz5f2 Qz5f3 Qz5f4 Qz9d7 Qz34b Qzdb Qz633.
Import Qz9d8 Qz5f5 Qz5fa Qz3a5 Qz3e Qz1a2.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Import Qz639 Qz5f5 Qz5f4 Qz34b Qz3e.
Import Qz9d8 Qz9da Qz9d9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem timed_mark_snapshot {F} (start before:state 64 F) out scratch:
code start=guest_table ->reached Qz1d.entry_call start system_copy_then_pair before ->
has_word before(strlit "out")out ->has_word before(strlit "system_mark")scratch ->
exists captured,reached Qz1d.entry_call start system_mark_dec captured /\
clock before=clock captured /\ memory before=memory captured /\has_word captured(strlit "out")out /\gas_cell captured out 80=panSem.Word scratch.
Proof.
intros Code At O S;destruct system_mark_ancestry as(Len & Guard & SeqC & Declaration).
destruct(recover_sole_parent _ _ _ _ _ Len Code At eq_refl) as (a & PA & XA).
destruct(recover_sole_parent _ _ _ _ _ Guard Code PA eq_refl) as (b & PB & XB).
destruct(recover_sole_parent _ _ _ _ _ SeqC Code PB eq_refl) as (c & PC & XC).
destruct(recover_sole_parent _ _ _ _ _ Declaration Code PC eq_refl) as (d & PD & XD).
rewrite system_len_definition in XA.
rewrite system_mark_definition in XD.
destruct system_guard_definition as(g & B);rewrite B in XB.
destruct system_guard_sequence as(q & D);rewrite D in XC.

destruct(declaration_child_value _ _ _ _ _ _ XA) as (len & _ & ->).
pose proof(branch_child_same_state _ _ _ _ _ _ XB) as Same;subst a.
destruct(seq_child_cases _ _ _ _ _ XC) as [[_ ->]|[Impossible _]].
2:{ rewrite B in Impossible;discriminate. }
destruct(declaration_child_value _ _ _ _ _ _ XD) as (mark & Read & ->).
unfold has_word in O,S;cbn [set_var set_locals locals] in O,S;rewrite !FLOOKUP_UPDATE in O,S;injection S as Mark;subst mark.
destruct(frame_operand_cell _ _ _ _ Read) as (ptr & Ptr & Field).
change(FLOOKUP(locals d)(strlit "out")=Some(ValWord out)) in O.
unfold has_word in Ptr;rewrite O in Ptr;injection Ptr as Eq;subst ptr.
exists d;split;[exact PD|split;[reflexivity|split;[reflexivity|split;[exact O|exact Field]]]].
Qed.

Theorem system_incorporation_parent {F} (start mark:state 64 F) out:
code start=guest_table ->reached Qz1d.entry_call start system_mark_dec mark ->
has_word mark(strlit "out")out ->
exists entry returned before,
reached Qz1d.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached Qz1d.entry_call start system_incorporate_then_mark before /\
has_word before(strlit "out")out /\ clock before=clock returned /\
evaluate(system_incorporate_call,before)=(None,mark) /\memory before=memory returned /\globals before=globals returned.
Proof.
intros C At Out;destruct system_output_ancestry as (Inc & SeqC & Bind).
destruct(recover_sole_parent _ _ _ _ _ Inc C At eq_refl) as (before & P0 & X0).
destruct(recover_sole_parent _ _ _ _ _ SeqC C P0 eq_refl) as (cont & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ Bind C P1 eq_refl) as (call & P2 & X2).
rewrite system_incorporate_shape in X0;destruct(seq_child_cases _ _ _ _ _ X0) as [[Bad _]|[_ Incorporated]].
{ unfold system_incorporate_call in Bad;rewrite system_mark_definition in Bad;discriminate Bad. }
assert(IncAt:reached Qz1d.entry_call start system_incorporate_call before).
{ rewrite system_incorporate_shape in P0;eapply reached_child;[exact P0|apply seq_left_run]. }
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1) as [[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct system_binding_shape as(args & Shape);rewrite Shape in X2.
pose proof(path_code _ _ C _ _ P2) as CallCode.
destruct(binding_child_cases _ _ _ _ _ _ _ _ X2) as [(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
{ destruct Entry as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl L) as Eq.
exact(False_rect _ (system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl Look) as ->.
unfold has_word in Out;rewrite(framed_sound (strlit "out") system_incorporate_call eq_refl _ _ _ Incorporated Logic.I) in Out.
cbn [set_var set_locals locals] in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as Eq;subst value.
exists(set_locals ls(dec_clock call)),returned,(set_var(strlit "out")(ValWord out)(set_locals(locals call)returned)).
repeat split;try assumption;try reflexivity.
rewrite Shape in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
Qed.
Theorem system_restore_packet_path {F} (start s:state 64 F) scratch frame:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(scratch_restore system_pair)s ->
unpaired_releases_from Qz1d.entry_call start (clock s+1) ->
saved_pair_words Qz1d.entry_call start (clock s+1) ->
eval s(scratch_operand system_pair)=Some(ValWord scratch) ->
eval s(frame_operand system_pair)=Some(ValWord frame) ->

exists out entry returned incorporated finish,
reached Qz1d.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached Qz1d.entry_call start system_incorporate_then_mark incorporated /\
has_word incorporated(strlit "out")out /\clock s<=clock finish /\clock incorporated=clock returned /\
evaluate(system_incorporate_call,incorporated)=(None,finish) /\
memory incorporated=memory returned /\globals incorporated=globals returned /\
gas_cell finish out 80=panSem.Word scratch /\gas_cell finish out 88=panSem.Word frame.
Proof.
intros M B At Prior Saved S Fm.
destruct(retained_system_mark_cells start s M B At Prior Saved)
as (before & out & entry & returned & Entry & Run & Time & Parent & CopySite & Copy & Out & OutS & Keep).
destruct(pair_at_input system_pair s scratch frame S Fm) as (Mark & p & P & Cell).
unfold has_word in P,OutS;rewrite OutS in P;injection P as Eq;subst p.
assert(SavedMark:has_word before(strlit "system_mark")scratch).
{ unfold has_word in Mark|-*;rewrite <-(framed_sound _ _ retention_keeps_scratch_mark _ _ _ Copy Logic.I);exact Mark. }
pose proof(evaluate_clock _ _ _ _ Copy) as CopyClock.
destruct(timed_mark_snapshot start before out scratch (proj1 M) Parent Out SavedMark)
as (finish & Cap & Tm & Mem & OutFinish & Field).
destruct(system_incorporation_parent start finish out (proj1 M) Cap OutFinish)
as (en & ret & inc & En & Body & IncAt & BoundOut & SameClock & IncRun & Memory & Globals).
exists out,en,ret,inc,finish;repeat split;try assumption;try lia.
unfold gas_cell in *;rewrite <-Mem,<-(Keep 88 (or_intror eq_refl));exact Cell.
Qed.
End Qz9db.

Module Qz9dc.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz2b8 Qz2b7 Qz39b Qz46b Qz5ed Qz5f6 Qz5f5 Qz8c Qze5 Qz1a3.

Import Qz5f7 Qz659.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qz2f4.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Definition builder_readers:=map strlit ["htab_item";"memeq";"u256_eq"].


Definition listed_builder_call (names:list mlstring) f:=existsb(fun name=>bool_decide(f=name))names.




Example builder_decl:FLOOKUP guest_table(strlit "update_builder_from_tx")=Some([],(builder_body,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz9dc.

Module Qz9dd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz2f5 Qz4c1 Qz5f5 ProtectedGlobal.
Open Scope N_scope.
Definition incorporation_functions:=Eval vm_compute in
grow_preparation 24 [strlit "incorporate_tx_into_block"].
End Qz9dd.

Module Qz9de.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123 Qz51 Qz50 Qz659 Qz7e Qz19d Qz5 Qz3 Qz1d Qz39b Qz638.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition loop_control (p:prog 64):=match p with panLang.Break|panLang.Continue=>true|_=>false end.
Lemma loop_control_cell {F} root (s:state 64 F) a p:loop_control p=true ->normal_cell root s a p.
Proof.
destruct p;cbn [loop_control];try discriminate;intros _ u t r At Call _;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;injection Call as <- <-;reflexivity.
Qed.
Section FrameChecker.
Variable writer:funname->bool.
Fixpoint returning_tree (depth:nat)(name:funname):bool:=
if writer name then true else match depth with
|O=>false
|S k=>match FLOOKUP guest_table name with
|Some(_,(body,_))=>effect_body loop_control(fun _ _=>false)(returning_tree k) body
|None=>false end end.
Lemma returning_tree_sound {F} root (s:state 64 F) a:
code s=guest_table ->returning_cell_calls root s a writer ->
forall depth,returning_cell_calls root s a (returning_tree depth).
Proof.
intros C Frontier depth;induction depth as[|d IH];intros f vs body ls rt Allowed Lookup u t ret At Call;
cbn [returning_tree]in Allowed;destruct(writer f)eqn:W.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- discriminate Allowed.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- destruct(FLOOKUP guest_table f)as[[params [p sh]]|]eqn:Decl in Allowed;[|discriminate Allowed].
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_effect_body root s a C loop_control (fun _ _=>false)(returning_tree d)
IH (loop_control_cell root s a) ltac:(intros;discriminate) p Allowed u t _ At Call I).
Qed.
End FrameChecker.
Import Qz5f7 Qz19e.
End Qz9de.

Module Qz9df.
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
Definition captured_frame_packet {F}(s:state 64 F) frame :=
exists sp fp,gas_cell s frame 208=panSem.Word sp /\gas_cell s frame 224=panSem.Word fp /\
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Local Opaque guestAst.
End Qz9df.

Module Qz9e0.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz2ff Qz17 Qz22 Qz437 Qz2f0 Qz2c9 Qz73e Qz9d5 Qz9c1 Qz60f Qz5f2 Qz5f Qz2f7 Qz9d6 Qz9df Qz4b9 Qz2ec Qz4b7 Qz2b2 Qzdb Qz46c Qz4d0 Qz6d7 Qz1 Qz46 Qz2a3 Qz196 Qz4ba Qz2ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qze5 Qz2b4.
Definition opened_child_layout {F}(t:state 64 F) child:=
frame_record child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Theorem opened_root_layout input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start root_open x ->
Qz7e.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->captured_frame_packet t child /\ opened_child_layout t child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz1d.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[msg ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & msg & Arg & Msg).
destruct(timed_root_message start x msg C Site Arg)as(proc & Clock & At & Ptr & _).
assert(Ord:clock en<=clock x)by(unfold en;cbn [clock set_locals dec_clock set_clock];lia).
pose proof(process_message_extent start proc msg (lower+1) M (paired_earlier_constructors start (lower+1) M B U P)
ltac:(lia) At Ptr)as Extent.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(gas_cell en msg 120)as[len]eqn:L;destruct(gas_cell en msg 40)as[g]eqn:G;destruct(gas_cell en msg 48)as[bank]eqn:Bank.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Length.
destruct(frame_open_saves_arena_marks en t parent (n2w 0) msg fp sp len g bank _ Me Empty Ev Cur Kind Msg Fp Sp
Order (or_introl Gap) Room L Length G Bank Run)as(rec & E & Active & X & Y).
injection E as <-;split;[exists sp,fp;unfold safe_frame_mark;auto 7|].
assert(Arena0:frame_arena en)by(exists fp,sp;auto 7).
destruct(open_returns_record en t _ (proj1 Me) Arena0 Run)as(f & Eq & Record);injection Eq as <-.
destruct(frame_open_disjoint_memory en t parent (n2w 0) msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Length G Bank Run)as(f & _ & Eq & _ & _ & _ & _ & _ & Rec).
injection Eq as <-;split;[exact Record|split;assumption].
Qed.
End Qz9e0.

Module Qz9e1.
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

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz196 Qze5.
Import Qz4d0 Qz6d7 Qz630 Qz9d3 Qz19d Qz9e0 Qz9df Qz1a3 Qz22 Qz60f Qz5f2 Qz2a3 Qz2c9 Qz2f7 Qz4b9 Qz50.
Import SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Lemma returning_child_path {F}(s t:state 64 F) p name args ps callee tail child:
code s=guest_table ->
prefix_target(child_binding name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP guest_table name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->
evaluate(p,s)=(Some(panSem.Return(ValWord child)),t) ->
exists caller ls rt opened after last,
reached p s (DecCall(strlit "child")One name args tail)caller /\
Qz7e.entry_call caller name args callee ls rt /\
reached p s callee(set_locals ls(dec_clock caller)) /\
evaluate(callee,set_locals ls(dec_clock caller))=(Some(panSem.Return(ValWord child)),opened) /\
reached p s tail after /\state_frame after=state_frame opened /\has_word after(strlit "child")child /\
evaluate(tail,after)=(Some(panSem.Return(ValWord child)),last) /\memory t=memory last.
Proof.
intros C Prefix D Check Run;destruct(checked_prefix_path _ _ _ _ Prefix _ _ _ _ _ (reached_root p s) Run)
as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E) as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
pose proof(eq_trans(reached_code _ _ _ _ At) C)as Cb.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child")tail Check after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
exists b,ls,sh,mid,after,last;split;[exact At|split;[exists vs;auto|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Ptr|split;[exact Exec|]]]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory z)in M;rewrite M.
exact(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
Definition tail_preserves_marks {F}(start:state 64 F)lower tail:=
forall s t frame,
reached Qz1d.entry_call start tail s ->has_word s(strlit "child")frame ->
captured_frame_packet s frame ->evaluate(tail,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->captured_frame_packet t frame.
Lemma captured_packet_memory {F}(s t:state 64 F) frame:
memory t=memory s ->captured_frame_packet s frame ->captured_frame_packet t frame.
Proof. intros M (sp & fp & X & Y & Bound & A & O);exists sp,fp;unfold gas_cell in *;rewrite M;auto. Qed.
Definition opened_tail_preserves_marks {F}(start:state 64 F)lower:=
forall s t frame,reached Qz1d.entry_call start process_child_tail s ->has_word s(strlit "child")frame ->
opened_child_layout s frame ->captured_frame_packet s frame ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->captured_frame_packet t frame.
Theorem opened_process_returns_marks input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
opened_tail_preserves_marks start lower ->
forall s t frame,reached Qz1d.entry_call start process_body s ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->captured_frame_packet t frame.
Proof.
intros D start Prior Saved ProcessTail.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
intros s t frame At Run Time.
destruct(returning_child_path s t _ _ _ _ _ _ frame (path_code _ _ C _ _ At)
process_open_site open_decl (proj2 child_return_checks) Run)
as(b & ls & rt & mid & after & last & Visit & Enter & Open & Body & Post & M & Ptr & Tail & Last).
pose proof(inner_exit_after_outer _ _ _ _ Open)as Before;rewrite Run,Body in Before;cbn [snd]in Before.
pose proof(inner_exit_after_outer _ _ _ _ Post)as After;rewrite Run,Tail in After;cbn [snd]in After.
destruct(opened_root_layout input ctxt s0 k b ls rt mid frame lower D Prior Saved
(reached_trans _ _ _ _ _ _ At Visit) Enter Body ltac:(lia))as(Packet & Layout).
apply(captured_packet_memory last t frame Last).
exact(ProcessTail after last frame (reached_trans _ _ _ _ _ _ At Post) Ptr
ltac:(change(opened_child_layout(state_frame after)frame);rewrite M;exact Layout)
(captured_packet_memory mid after frame (f_equal (@memory _ _) M) Packet) Tail ltac:(lia)).
Qed.
End Qz9e1.

Module Qz9e2.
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


Example system_entry_after_state_init:
forallb(cut_entry tail_marker system_body_marker safe_before_init)(functions guestAst)=true /\
before_cut tail_marker system_body_marker safe_before_init Qz1d.entry_call=true /\
before_cut tail_marker system_body_marker safe_before_init(function_body guestFn_process_unchecked_system_transaction)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.




Theorem initialized_tail_storage_key {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start initialized_attempt_tail st ->
exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals st).
Proof.
intros M Base Site.
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(returned_initializer_key_floor start _ last v M Base E Run)as(buf & Key & Floor).
exists buf;auto.
Qed.



Import Qz4dc Qz9d2 Qz73d Qz2a3 Qz4d1 Qz4bf Qz50 Qz9e1.
End Qz9e2.

Module Qz9e3.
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
Import Qz88f Qz890 ProtectedGlobal Qz2f5 Qz2f4 Qz5da Qz5dc Qz5f9 Qz40a Qz5d9 Qz5db.
Definition nibble_key:=strlit "mpt_nib_scratch".
Definition nibble_first:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32)].
Definition nibble_suffix:=Seq mpt_hash_allocation(Seq mpt_key_allocation mpt_after_allocations).
Theorem initializer_nibble_range {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix nibble_first(Seq(allocate_global_bytes nibble_key 64)nibble_suffix),s)=(Some(panSem.Return ret),t))in E.
pose proof(returned_allocation_prefix nibble_first _ s t hp ret eq_refl C H Hi E) as First.
destruct(allocation_result nibble_first hp(globals s))as[buf gs].
destruct First as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence (allocate_global_bytes nibble_key 64) nibble_suffix u t ret eq_refl Tail)as(b & Alloc & Rest).
destruct(allocate_global_layout u b nibble_key 64 buf Cu Ptr Upper eq_refl Alloc)as(Room & High & Al & Gb).
set(nh:=heap_next buf(n2w 64))in *.
assert(Hb:heap_ptr_at b nh)by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu)as Cb.
destruct(returning_sequence mpt_hash_allocation _ b t ret eq_refl Rest)as(v & Hash & Next).
destruct(allocate_global_layout b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh & Vh & _ & Gv).
set(kh:=heap_next nh(n2w 40))in *.
assert(Hv:heap_ptr_at v kh)by(unfold heap_ptr_at;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Cb)as Cv.
destruct(returning_sequence mpt_key_allocation _ v t ret eq_refl Next)as(z & Key & End).
destruct(allocate_global_layout v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk & Zk & _ & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->
FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End)).
exists buf;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
exists(heap_next kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qz9e3.

Module Qz9e4.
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
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Import Qz99f.
Import alignment.
Import Qz9a4 Qz4b Qz162 Qz69f.
Import Qz9a5.
Import Qz1b0 Qz72 Qz5f Qz357 Qz5d1 Qz40a Qz356 Qz2a5 Qzb.
Import Qz9a6.
Import Qz9a7 Qz74c Qz792 Qz431 Qz2f4.
Import Qz9a8 Qz9ae Qz8c Qz7 Qz9b1 Qz1d.
Import Qz9b3 Qz194 Qz3e Qz51 Qz50 Qz52.
Definition header_binding:=database_call_site(strlit "hdr").
End Qz9e4.

Module Qz9e5.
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
Import Qz9e2 Qz46b Qz996 Qz9e3 Qz9b5.
Example block_pointer_after_init:
forallb(Qz2f5.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz9e4 Qz9c4 Qz3e Qz4da Qz52 Qz99f Qz194 Qz9a8 Qz9bf Qz50 Qz51 Qz9b3 Qz317 Qz31 Qz19d.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
End Qz9e5.

Module Qz9e6.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.

Import Qz9cd Qz9e5 Qz9cc Qz99a Qz436 Qz2ff Qz4da Qz40a.
Example initialized_block_key_frame:keeps_key(strlit "bs")after_init_name block_state_fields=true.
Proof. vm_compute;reflexivity. Qed.
Theorem state_init_after_sponge {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n sponge_frontier<=w2n bs.
Proof.
intros M Base Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_record_permanent_floor start u block_creation M Base eq_refl Visit)as(bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[|exact Low];rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End Qz9e6.

Module Qz9e7.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657 Qz72.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz400 Qz99c Qz6b7 Qz5da.
Lemma journal_returns_storage_buffer {F}(s t:state 64 F)buf ret:
mapped s ->heap_ptr_at s buf ->w2n buf<=w2n heap_limit ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)sk_key=Some(ValWord buf).
Proof.
intros M H Hi E;change(evaluate(Seq sk_alloc after_key_alloc,s)=(Some(panSem.Return ret),t))in E.
destruct(returning_sequence sk_alloc after_key_alloc s t ret eq_refl E)as(mid & A & Tail).
destruct(allocate_global_layout s mid sk_key 64 buf (proj1 M) H Hi eq_refl A)as(_ & _ & _ & G).
rewrite(run_keeps_key _ _ sk_alloc_callees (after_key_alloc,mid) (proj1(mapped_preserved _ _ _ _ A M)) eq_refl _ _ Tail).
change(FLOOKUP(globals mid)sk_key=Some(ValWord buf));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem block_index_before_storage_key {F}(s t:state 64 F)base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(block_extra,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)sk_key=Some(ValWord buf) /\records_in_order t base hp buf [account_index_table].
Proof.
intros M G Hp Al Low Room Limit Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & W1 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & W2 & Last).
destruct(block_clear_effect s u base 56 G W1)as(G1 & _).
destruct(block_clear_effect u v base 64 ltac:(rewrite G1;exact G) W2)as(G2 & _).
destruct(record_sequence_prefix (strlit "bs")80 [account_index_table] journal_tail v t base hp ret (or_intror eq_refl) eq_refl
(mapped_preserved _ _ _ _ W2 (mapped_preserved _ _ _ _ W1 M)) ltac:(rewrite G2,G1;exact G)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact Hp) Al Low Room Limit Last)
as(mid & buf & (Ptr & Abuf & Bounds & Row & _) & Map & _ & Bind & Tail).
exists buf;split;[exact(journal_returns_storage_buffer mid t buf ret Map Ptr (proj2 Bounds) Tail)|].
destruct(journal_tail_checked mid t base buf ret Map Bind Ptr Abuf ltac:(lia) ltac:(lia) (proj2 Bounds) Tail)as(stop & H & A & End & Rows & Frame).
apply(records_order_frame mid t base hp buf [account_index_table] 80 (fun _=>True) Row Room (proj1(evaluate_invariants _ _ _ _ Tail))).
- intros r [<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a Bound _;apply(Frame a Bound);intros r [].
Qed.
End Qz9e7.

Module Qz9e8.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz2ff Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.
Import Qz9cc Qz9e7 Qz6b7 Qz9e6.
Theorem state_init_table_before_key {F}(s t:state 64 F) ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base lo buf,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord buf) /\
w2n base+80<=w2n lo /\records_in_order t base lo buf [account_index_table].
Proof.
intros M Arenas Run;set(root:=function_body guestFn_state_init) in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)
as(u & last & Path & At & _ & Whole).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(arena_check_sound _ block_setup_env_sound (before_mark block_allocation_mark root)
ltac:(vm_compute;reflexivity) s pre _ M Arenas Cut Logic.I) as (base & fp & sp & Ptr & Ord).
pose proof(f_equal snd Data) as G;change(globals pre=globals u) in G;unfold arena_pointers in Ptr;rewrite G in Ptr.
destruct Ord as(Low & Limit & _);pose proof(path_mapped _ _ _ _ M At) as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 base (proj1 Mu)(proj1 Ptr) Limit eq_refl Alloc) as(Room & High & Al & Gl).
set(h:=heap_next base(n2w 80)) in *.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base)) by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:heap_ptr_at mid h) by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,mid)(proj1 Mm) initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(return_after_store _ _ _ _ _ _ Init)as(y & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gy).
destruct(record_sequence_prefix (strlit "bs")80 block_rows block_extra y last base h ret (or_intror eq_refl) block_rows_checked
(mapped_preserved _ _ _ _ Store Mm) ltac:(rewrite Gy;exact B) ltac:(unfold heap_ptr_at;rewrite Gy;exact H) Al ltac:(lia) Room High Tail)as(q & lo & (PtrLo & AlLo & Bounds & _) & Mq & _ & Gq & Extra).
destruct(block_index_before_storage_key q last base lo ret Mq Gq PtrLo AlLo ltac:(lia) ltac:(lia) (proj2 Bounds) Extra)as(buf & Kbuf & Table).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole) as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z)) in All;rewrite Run in All;injection All as <-.
pose proof(f_equal fst Keep) as Mem;change(memory t=memory last) in Mem.
pose proof(f_equal snd Keep) as G2;change(globals t=globals last) in G2.
pose proof(mapped_preserved _ _ _ _ Run M) as Mt;pose proof(mapped_preserved _ _ _ _ Whole Mu) as Ml.
assert(Dom:memaddrs t=memaddrs last) by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,lo,buf;split;[rewrite G2;exact Binding|split;[rewrite G2;exact Kbuf|split;[lia|]]].
apply(records_order_frame last t base lo buf _ 80 (fun _=>True) Table ltac:(lia) Dom).
- intros r [<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End Qz9e8.

Module Qz9e9.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Import alignment.
Import Qz93 Qz17e Qz521 Qz526 Qz356.
Import Qz5cf Qz5d0.
Theorem exact_array_frontier {F} (s t:state 64 F) tab nodes cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "ncap") (n2w cap) ->
heap_ptr_at s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n heap_limit -> (cap+1)*32<dimword 64 ->
evaluate(allocate_arrays,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t (heap_next (heap_next nodes (n2w((cap+1)*32))) (n2w((cap+1)*8))).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ C Hp Fit (array_size_eval _ _ 32 Cap) E)
as (u & final & order & OrderExact & Lu & Mu & Cu & Ou & Room & Limit & Run & Out & Gout).
assert (Tu:has_word u (strlit "t") tab /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as (Tu & Nu & Capu).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval u _ _ (n2w 40) Tu) Nu Put) as (_ & Node & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
assert (Ov:heap_ptr_at v order) by (unfold heap_ptr_at;rewrite Gv;exact Ou).
assert (Cv:code v=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Put) Cu).
assert (Kv:has_word v (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lv;exact Capu).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ Cv Ov Limit (array_size_eval v cap 8 Kv) Tail) as (w & z & stop & StopExact & Lw & Mw & Cw & Hstop & OrdRoom & End & Init & Mfinal & Gfinal).
assert (W:has_word w (strlit "t") tab /\ has_word w (strlit "order") order /\ has_word w (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as (Tw & Ow & Kw).
destruct (store_trace_sound w w z _ _ _ order_init ret eq_refl (order_init_trace _ _ _ _ Tw Ow Kw) Init) as (-> & _ & Writes).
assert(G:globals z=globals w)by(exact(globals_check_sound _ copy_globals_env order_init eq_refl w z _ Cw Init)).
unfold heap_ptr_at;rewrite <-Gout,<-Gfinal,G;rewrite <-OrderExact,<-StopExact;exact Hstop.
Qed.
End Qz9e9.

Module Qz9ea.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Import Qza5 Qz49.
Import Qz522 Qz521.
Import Qz5cf Qz163 Qz9e9 Qz5d0.
Import alignment.
Definition array_end nodes cap:=heap_next (heap_next nodes (n2w((cap+1)*32))) (n2w((cap+1)*8)).
Definition table_end tab len raw:=array_end (initial_node_array tab len raw) (N.max 2(w2n raw)).
Theorem init_exact_frontier {F} (s t:state 64 F) tab keys len stride raw cap ret:
aligned 3 keys ->code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> heap_ptr_at t (array_end (heap_next keys (n2w(cap+1)*stride)%w) cap).
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert (Values:header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Exact & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End & GE).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv) as Cz.
pose proof(exact_array_frontier z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia) NodeFit Small Tail)as Result.
unfold heap_ptr_at;rewrite <-GE,<-Exact;exact Result.
Qed.
Theorem constructor_exact_frontier {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t (table_end tab len raw).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_frontier _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End & GE).
change (w2n tab+88<=w2n keys) in Room.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
assert(Le:has_word entry(strlit "key_len")len) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn [eval extra.OPT_MMAP] in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v) in V;injection V as <-.
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") raw) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
change (w2n(n2w 2:word 64)) with 2 in Guard.
assert(Result:heap_ptr_at z (array_end (heap_next keys (n2w(N.max 2(w2n raw)+1)*table_stride len)%w) (N.max 2(w2n raw)))).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (init_exact_frontier _ _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (init_exact_frontier before _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold heap_ptr_at,table_end,initial_node_array;rewrite <-GE,<-Exact;exact Result.
Qed.
End Qz9ea.

Module Qz9eb.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz7f Qz2a0 Qz6b0 Qz6b1 Qz6af Qz9ea Qz6b2 Qz6b3 Qz6b4.
Definition row_end (hp:word 64)(r:record_table):=table_end hp (n2w(record_key_size r)) (n2w(2*record_half r)).
Definition rows_end(rows:list record_table)(hp:word 64):=List.fold_left row_end rows hp.
Lemma record_call_end {F}(s t:state 64 F)hp size half:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(N.max 2(w2n(n2w(2*half):word 64))+1)*32<dimword 64 ->
evaluate(local_table_constructor size half,s)=(None,t) ->heap_ptr_at t (table_end hp (n2w size) (n2w(2*half))).
Proof.
intros M Hp Lim Small Run;destruct(returning_local_call s t (Some(strlit "t")) _ _ Run)as(p & ls & sh & ret & fin & (vs & A & Lookup & Tick) & E & Frame & Loc).
cbn[constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
change(heap_ptr_at(state_frame t)(table_end hp(n2w size)(n2w(2*half))));rewrite Frame;lazymatch type of E with evaluate(_,?en)=_=>exact(constructor_exact_frontier en fin hp (n2w size)(n2w(2*half)) ret (proj1 M) Hp Lim eq_refl eq_refl Small E)end.
Qed.
Theorem record_sequence_end {F}name rows tail (s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall r,List.In r rows ->(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64) ->
evaluate(fold_right(record_chain name)tail rows,s)=(Some(panSem.Return ret),t) ->
exists mid,mapped mid /\heap_ptr_at mid (rows_end rows hp) /\w2n(rows_end rows hp)<=w2n heap_limit /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction rows as[|r more IH];intros s hp M Hp Lim Small E;[exists s;auto|].
change(evaluate(record_chain name r (fold_right(record_chain name)tail more),s)=(Some(panSem.Return ret),t))in E.
unfold record_chain in E;destruct(returning_sequence (local_table_constructor _ _) _ s t ret eq_refl E)as(u & A & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & Put & Next).
pose proof(record_call_end s u hp _ _ M Hp Lim (Small r(or_introl eq_refl)) A)as End.
pose proof(mapped_preserved _ _ _ _ A M)as Mu;destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
assert(Hi:w2n(row_end hp r)<=w2n heap_limit).
{ destruct(table_run_floor s u (local_table_constructor _ _) None (w2n hp) eq_refl M ltac:(exists hp;split;[exact Hp|lia]) A (or_introl eq_refl))as(q & Q & _ & Bound).
change(heap_ptr_at u(row_end hp r))in End;unfold heap_ptr_at in Q,End;rewrite End in Q;injection Q as <-;exact Bound. }
apply(IH v (row_end hp r) (mapped_preserved _ _ _ _ Put Mu) ltac:(unfold heap_ptr_at;rewrite G;exact End) Hi (fun a H=>Small a(or_intror H)) Next).
Qed.
End Qz9eb.

Module Qz9ec.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz2ff Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.
Import Qz9cc Qz9e7 Qz6b7 Qz9e6.
Import Qz9eb.
Definition block_key_address (base:word 64):=rows_end [account_index_table] (rows_end block_rows (heap_next base(n2w 80))).
Lemma block_row_size r:List.In r (block_rows++[account_index_table]) ->
(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64.
Proof. cbn[block_rows List.app List.In];intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
Theorem state_init_key_address {F}(s t:state 64 F) ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord(block_key_address base)).
Proof.
intros M Arenas Run;set(root:=function_body guestFn_state_init) in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)
as(u & last & Path & At & _ & Whole).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(arena_check_sound _ block_setup_env_sound (before_mark block_allocation_mark root)
ltac:(vm_compute;reflexivity) s pre _ M Arenas Cut Logic.I) as (base & fp & sp & Ptr & Ord).
pose proof(f_equal snd Data) as G;change(globals pre=globals u) in G;unfold arena_pointers in Ptr;rewrite G in Ptr.
destruct Ord as(Low & Limit & _);pose proof(path_mapped _ _ _ _ M At) as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 base (proj1 Mu)(proj1 Ptr) Limit eq_refl Alloc) as(Room & High & Al & Gl).
set(h:=heap_next base(n2w 80)) in *.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base)) by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:heap_ptr_at mid h) by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,mid)(proj1 Mm) initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(return_after_store _ _ _ _ _ _ Init)as(y & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gy).
destruct(record_sequence_end (strlit "bs") block_rows block_extra y last h ret (mapped_preserved _ _ _ _ Store Mm)
ltac:(unfold heap_ptr_at;rewrite Gy;exact H) High (fun r In=>block_row_size r (List.in_or_app _ _ _ (or_introl In))) Tail)as(q & Mq & Hq & Hiq & Extra).
destruct(return_after_store _ _ _ _ _ _ Extra)as(v & Z1 & Rest);destruct(return_after_store _ _ _ _ _ _ Rest)as(w & Z2 & One).
destruct(store_keeps_bindings _ _ _ _ Z1)as(_ & G1);destruct(store_keeps_bindings _ _ _ _ Z2)as(_ & G2).
destruct(record_sequence_end (strlit "bs") [account_index_table] journal_tail w last (rows_end block_rows h) ret
(mapped_preserved _ _ _ _ Z2 (mapped_preserved _ _ _ _ Z1 Mq)) ltac:(unfold heap_ptr_at;rewrite G2,G1;exact Hq) Hiq
(fun r In=>block_row_size r (List.in_or_app _ _ _ (or_intror In))) One)as(end_ & Me & He & Hie & J).
pose proof(journal_returns_storage_buffer end_ last _ ret Me He Hie J)as Buf.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole) as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z)) in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G2';change(globals t=globals last)in G2'.
exists base;rewrite G2';exact(conj Binding Buf).
Qed.
End Qz9ec.

Module Qz9ed.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9e8 Qz9ec.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=
empty_owned_table s hp tab 20 24 no_segments /\w2n tab+88<=w2n(block_key_address bs) /\
empty_owned_table s (block_key_address bs) tab 20 24 no_segments.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:
bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E & Bound & Tight) Grow Dom Cells;split;[exact(empty_header_transport _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(empty_header_transport _ _ _ _ _ _ _ _ Tight (N.le_refl _) Dom Cells)]].
Qed.
Definition sponge_block_table {F}(s:state 64 F)(hp:word 64):=exists bs tab,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 tab /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\bounded_empty_read s hp bs tab.
Lemma sponge_block_table_frame {F}(s t:state 64 F)(hp next:word 64):
sponge_block_table s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Grow G Dom Mem.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
Theorem initialized_empty_sponge_table input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->
exists hp,heap_ptr_at st hp /\w2n hp<=w2n heap_limit /\sponge_block_table st hp.


Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_record_tables _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(owner & hp & G & OwnerLow & H & _ & Limit & Rows).
destruct(state_init_after_sponge start _ _ _ M (declaration_base _ _ _ D) E Run)as(bs & Bs & Sb);rewrite G in Bs;injection Bs as <-.
pose proof(installed_initializer_arenas input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(state_init_table_before_key _ _ _ Mi Ar Run)as(bs & lo & buf & B2 & Key & Old & block & frontier & Below & (Slot & Room & Table) & Bound & _).
rewrite G in B2;injection B2 as <-.
destruct(state_init_key_address _ _ _ Mi Ar Run)as(bs & B2 & Address);rewrite G in B2;injection B2 as <-.
rewrite Key in Address;injection Address as Eq.
destruct(returned_initializer_key_floor start _ _ _ M (declaration_base _ _ _ D) E Run)as(w & K & stop & Ptr & Floor & Fits);change(FLOOKUP(globals last)sk_key=Some(ValWord w))in K;rewrite Key in K;injection K as <-.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp;split;[exact H|split;[lia|]];exists owner,block;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]].
split;[apply(empty_header_transport _ _ _ hp _ _ _ _ Table ltac:(lia) eq_refl);reflexivity|].
rewrite <-Eq;split;[lia|apply(empty_header_transport _ _ _ buf _ _ _ _ Table Bound eq_refl);reflexivity].
Qed.

Import Qz9e4 Qz46b Qz99b Qz9e2 Qz46c.
End Qz9ed.

Module Qz9ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Definition block_read_layout {F}(s:state 64 F)(hp bs tab:word 64):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 tab /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\
(empty_owned_table s hp tab 20 24 no_segments \/live_heap_table s hp tab 20 24).
End Qz9ee.

Module Qz9ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz9ed Qz9c4 Qz436.
Import Qz9ee.
Theorem first_block_read_layout {F}(s t:state 64 F)hp bs tab ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot s bs 72 tab ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n tab ->w2n tab+88<=w2n hp ->
empty_owned_table s hp tab 20 24 no_segments ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\block_read_layout t hp bs tab.
Proof.
intros M B Slot Low Gap Fit Initial Run.
destruct(empty_block_read_frame s t bs tab hp 20 24 ret M B Slot Initial Run)as(G & Live & _).
split;[exact G|split;[rewrite G;exact B|split]].
- destruct(returning_block_mark s t bs tab ret (proj1 M) B Slot Run)as(en & fin & v & key & Entry & Exit & _ & T & K & V & Body).
change(empty_owned_table(state_frame s)hp tab 20 24 no_segments)in Initial;rewrite <-Entry in Initial.
destruct Initial as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell in *;rewrite <-Cell.
change(memory(state_frame t)(bs+n2w 72)%w=memory(state_frame s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
refine(empty_setter_outside en fin tab(n2w 1)20 24 ks ns ord(n2w 0)(2*half) _ v Me T V Zero Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay Body _ _).
left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Low(conj Gap(conj Fit(or_intror Live)))).
Qed.
End Qz9ef.

Module Qz9f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Theorem live_block_read_fields {F}(s t:state 64 F)bs tab hp key ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot s bs 72 tab ->
88<=w2n bs ->w2n bs+80<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
live_heap_table s hp tab 20 24 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall ks ns ord cap pos next,ready_routed_table s tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot t bs 72 tab /\live_heap_table t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Q Run.
destruct(returning_block_mark s t bs tab ret (proj1 M) Bs Slot Run)as(en & fin & v & actual & Entry & Exit & Addr & T & K & V & Body).
unfold has_word in Addr,Key;rewrite Key in Addr;injection Addr as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
change(live_heap_table(state_frame s)hp tab 20 24)in Live;rewrite <-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,ready_routed_table en tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20).
{ intros ks ns ord cap pos next R;apply(Q ks ns ord cap pos next);change(ready_routed_table(state_frame s)tab ks ns ord 20 24 cap pos next);rewrite <-Entry;exact R. }
destruct(insert_live_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 Live He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl Qe Me T K V Body)as(stop & Stop & As_ & Limits & Lf).
exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (function_body guestFn_record_pre_state_read,s) (proj1 M) (proj2(block_read_keys _ (or_intror eq_refl))) _ _ Run);exact Bs.
- split;[|change(live_heap_table(state_frame t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell in *;rewrite <-Cell;change(memory(state_frame t)(bs+n2w 72)%w=memory(state_frame s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End);pose proof Ready as((Lay & _) & _);pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin tab ks ns ord pos 20 24 (2*half) next hp key (n2w 1) v bs 80 Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo ltac:(lia) ltac:(lia) _ Body _ _).
+ right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
+ unfold table_outside_segment,segment_apart;repeat split;lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz9f0.

Module Qz9f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Definition resident_block_key {F}(s:state 64 F)hp tab key:=forall ks ns ord cap pos next,
ready_routed_table s tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20.
Lemma older_block_key {F}(s:state 64 F)hp tab key:w2n key+27<=w2n tab ->w2n tab<=w2n hp ->resident_block_key s hp tab key.
Proof.
intros Older Fit ks ns ord cap pos next Ready;pose proof Ready as((Layout & _) & _);pose proof Layout as(_ & Gap & _).
split;[apply query_below_header;lia|split;[lia|apply(query_before_arrays s tab ks ns ord pos 20 24 cap key Layout);[apply query_below_header;lia|lia]]].
Qed.
Theorem record_block_read_layout {F}(s t:state 64 F)hp bs tab key ret:
mapped s ->block_read_layout s hp bs tab ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "addr")key ->resident_block_key s hp tab key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\block_read_layout t stop bs tab.
Proof.
intros M (B & S & Low & Gap & Fit & [Empty|Live]) Hp A Hi K Q Run.
- destruct(first_block_read_layout s t hp bs tab ret M B S Low Gap Fit Empty Run)as(G & L).
exists hp;split;[unfold heap_ptr_at;rewrite G;exact Hp|split;[exact A|split;[lia|exact L]]].
- assert(88<=w2n sponge_frontier /\ sourceBase<=w2n sponge_frontier)by(vm_compute;split;discriminate).
destruct(live_block_read_fields s t bs tab hp key ret M B S ltac:(lia) Gap ltac:(lia) Fit Live Hp A Hi K Q Run)as(stop & P & Al & Lim & Bt & St & Lt).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|unfold block_read_layout;split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[lia|right;exact Lt]]]]]]]].
Qed.
End Qz9f1.

Module Qz9f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz680 Qz69e Qz3a8 Qz996 Qz9b5 Qz19d Qz5f.
Import Qz9ee Qz9ed.
Import Qza4 Qz17e Qz436.
Definition owned_block_read_layout {F}(s:state 64 F)(hp bs tab:word 64)(owns:word 64->N->Prop):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 tab /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\
(forall base bytes,owns base bytes ->segment_apart base bytes bs 80) /\
(empty_owned_table s hp tab 20 24 owns \/owned_heap_table s hp tab 20 24 (separated_segments owns tab 24)).
Lemma segment_frame_away {F}(s t:state 64 F)base bytes seg len a:
unchanged_around_bytes s t (w2n base) bytes ->segment_apart base bytes seg len ->
contained_word seg len a ->memory t a=memory s a.
Proof. intros Keep [A|B] [Low High];apply Keep;lia. Qed.
Theorem owned_block_read_write {F}(s t:state 64 F)hp bs tab owns base bytes:
owned_block_read_layout s hp bs tab owns ->owns base bytes ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n base) bytes ->
owned_block_read_layout t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Outside & Shape) Member G Dom End Keep.
assert(Cell:forall ptr off len,segment_apart base bytes ptr len ->off+8<=len ->w2n ptr+len<=w2n hp ->
gas_cell t ptr off=gas_cell s ptr off).
{ intros ptr off len Away Bound Room;unfold gas_cell;apply(segment_frame_away _ _ _ _ _ _ _ Keep Away).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|rewrite(Cell bs 72 80 (Outside _ _ Member) ltac:(lia) ltac:(lia));exact Slot]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Sep & Ready & Count & Twice & Min & Ak & An & Ao & Hi)].
- left;pose proof Empty as(ks & ns & ord & half & _ & _ & _ & _ & _ & _ & _ & _ & Sep).
apply(empty_header_transport s t hp hp tab _ _ _ Empty (N.le_refl _) Dom).
intros off Small;apply(Cell tab off 88 (proj1(Sep _ _ Member)));lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom End).
destruct(Sep _ _ Member)as(A & Bk & C & O);intros seg len a Segment In.
apply(segment_frame_away _ _ _ _ seg len _ Keep);[destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption|exact In].
Qed.
Theorem owned_block_storage_key {F}(s t:state 64 F)hp bs tab owns buf ret:
owned_block_read_layout s hp bs tab owns ->owns buf 64 ->mapped s ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
owned_block_read_layout t hp bs tab owns.
Proof.
intros Layout Member M G Room Run;destruct(storage_key_range s t buf ret (proj1 M) G ltac:(lia) Run)as(Gl & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & End & _).
apply(owned_block_read_write s t hp bs tab owns buf 64 Layout Member);[rewrite Gl;reflexivity|exact D|exact End|].
intros a [A|B];apply Keep;lia.
Qed.
Lemma older_empty_block_owned {F}(s:state 64 F)limit hp (owns:word 64->N->Prop):
sponge_block_table s limit ->w2n limit<=w2n hp ->
(forall b n,owns b n ->w2n limit<=w2n b) ->exists bs tab,owned_block_read_layout s hp bs tab owns.
Proof.
intros(bs & tab & Bs & Slot & Low & Gap & Fit & (ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _) & _) Grow Above.
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split]]]]].
- intros b n Member;right;specialize(Above _ _ Member);lia.
- left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros b n Member;specialize(Above _ _ Member);pose proof Lay as((_ & Nend & _) & _ & Kend & _).
unfold table_outside_segment;repeat split;right;lia.
Qed.
End Qz9f2.

Module Qz9f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Lemma owned_block_layout_forget {F}(s:state 64 F)hp bs tab owns:
owned_block_read_layout s hp bs tab owns ->block_read_layout s hp bs tab.
Proof.
intros(B & S & Lo & Gap & Fit & _ & Shape);split;[exact B|split;[exact S|split;[exact Lo|split;[exact Gap|split;[exact Fit|]]]]].
destruct Shape as[(ks & ns & ord & h & Lay & Head & Zero & Min & Ak & An & Ao & End & _)|(ks & ns & ord & h & pos & next & _ & Live)].
- left;exists ks,ns,ord,h;split;[exact Lay|split;[exact Head|split;[exact Zero|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n H;contradiction.
- right;exists ks,ns,ord,h,pos,next;exact Live.
Qed.
Theorem record_owned_block_read {F}(s t:state 64 F)hp bs tab key ret owns:
mapped s ->owned_block_read_layout s hp bs tab owns ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
has_word s(strlit "addr")key ->resident_block_key s hp tab key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\owned_block_read_layout t stop bs tab owns.
Proof.
intros M L Hp Ah Hi Bounds Key Query Run.
destruct(record_block_read_layout s t hp bs tab key ret M (owned_block_layout_forget _ _ _ _ _ L) Hp Ah Hi Key Query Run)as(stop & Ptr & Al & Span & Bt & St & Low & Gap & Fit & _).
destruct L as(B & Slot & _ & _ & _ & Outside & Table).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Span|split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[exact Outside|right]]]]]]]]].
destruct(returning_block_mark s t bs tab ret (proj1 M) B Slot Run)as(en & fin & v & actual & Entry & Exit & Addr & T & K & V & Body).
unfold has_word in Addr,Key;rewrite Key in Addr;injection Addr as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
assert(Hf:heap_ptr_at fin stop)by(change(heap_ptr_at(state_frame t)stop)in Ptr;rewrite Exit in Ptr;exact Ptr).
change(owned_heap_table(state_frame t)stop tab 20 24 (separated_segments owns tab 24));rewrite Exit.
destruct Table as[Empty|Live].
- change(empty_owned_table(state_frame s)hp tab 20 24 owns)in Empty;rewrite <-Entry in Empty.
destruct(first_owned_table_insert en fin tab hp 20 24 owns key (n2w 1) v Empty Bounds He Hi Me T K V Body)as(P & R & _).
unfold heap_ptr_at in P,Hf;rewrite Hf in P;injection P as <-;exact R.
- change(owned_heap_table(state_frame s)hp tab 20 24 (separated_segments owns tab 24))in Live;rewrite <-Entry in Live.
assert(Base:sourceBase<=w2n tab)by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(insert_owned_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 _ Live
ltac:(intros ks ns ord cap ns' ord' Sep Nodes Order b len H;destruct(Sep b len H)as(Header & _);destruct(Bounds b len H)as(_ & _ & End);split;[exact Header|split;[left;lia|split;left;lia]])
He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(Query ks ns ord cap pos next);change(ready_routed_table(state_frame s)tab ks ns ord 20 24 cap pos next);rewrite <-Entry;exact Ready)
Me T K V Body)as(q & P & _ & _ & R).
unfold heap_ptr_at in P,Hf;rewrite Hf in P;injection P as <-;exact R.
Qed.
End Qz9f3.

Module Qz9f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz9f1 Qz993.
Definition around_code (lo hi:word 64) (keys nodes order:word 64)(cap:N):=w2n order+(cap+1)*8<=w2n lo \/w2n hi<=w2n keys.
Theorem second_mark_arrays_around_code {F}(s t:state 64 F) owner tab frontier hp key ct ce:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner 8 tab ->
sourceBase<=w2n tab ->w2n tab+88<=w2n frontier ->w2n frontier<=w2n ct ->w2n ct+88<=w2n ce ->w2n ce<=w2n hp ->
live_heap_table s frontier tab 20 24 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
exists stop,heap_ptr_at t stop /\owned_heap_table t stop tab 20 24 (around_code ct ce).
Proof.
intros M Ts Slot Base Fit Older Ct Limit Live Hp Ah Hi K Old Run.
destruct(returning_mark_read s t _ _ owner tab key (proj1 M) Ts Slot K Run)as(en & fin & v & T & Key & Value & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
change(live_heap_table(state_frame s)frontier tab 20 24)in Live;rewrite <-Entry in Live.
assert(Owned:owned_heap_table en hp tab 20 24 (around_code ct ce)).
{ destruct Live as(ks & ns & ord & half & pos & next & R & N & Twice & Min & Ak & An & Ao & End).
exists ks,ns,ord,half,pos,next;split;[left;lia|split;[exact R|split;[exact N|split;[exact Twice|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]]]. }
destruct(insert_owned_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 (around_code ct ce) Owned
ltac:(intros;right;lia) He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(older_block_key en hp tab key Old ltac:(lia) ks ns ord cap pos next Ready))
Me T Key Value Body)as(stop & H & Al & Bounds & Out).
exists stop;split;[change(heap_ptr_at(state_frame t)stop)|change(owned_heap_table(state_frame t)stop tab 20 24 (around_code ct ce))];rewrite Exit;assumption.
Qed.
End Qz9f4.

Module Qz9f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz680 Qz69e Qz3a8 Qz996 Qz9b5 Qz19d Qz5f.
Import Qz9ee Qz9ed.
Import Qz9f4.
Lemma owned_table_word_frame {F}(s t:state 64 F)tab hp P:
owned_heap_table s hp tab 20 24 P ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->owned_heap_table t hp tab 20 24 P.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End) Dom Byte Keep.
exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Range) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg bytes a Member (Start & Last);pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) hp Lay End seg bytes Member)as Z.
pose proof Lay as((NF & NE & _) & KF & KE & _);apply Keep;destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qz9f5.

Module Qz9f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Definition block_middle (low high b:word 64)(bytes:N):=88<=w2n b /\24<=bytes /\w2n low<=w2n b /\w2n b+bytes<=w2n high.




Lemma block_middle_frame {F}(s t:state 64 F)hp bs tab owns:
owned_block_read_layout s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->owned_block_read_layout t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Sep & Shape) G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(empty_header_transport s t hp hp tab _ _ _ Empty (N.le_refl _) Dom).
intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;apply(owned_table_word_frame s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qz9f6.

Module Qz9f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import alignment.
Import Qz681 Qz17c Qz161 Qz6b0 Qz67d Qz186 Qz183.
Record table_arrays:={array_keys:word 64;array_nodes:word 64;array_order:word 64;array_half:N}.
Definition array_capacity a:=2*array_half a.
Definition array_segments tab stride a:=table_segment tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride.
Definition table_contents {F}(s:state 64 F)(hp tab:word 64) size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
1<=array_half a /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n hp /\
((insertion_table_layout s tab ks ns ord(n2w 0)size stride cap /\node_header s tab(n2w 0)(n2w 1)cap stride /\root_known_empty s tab) \/
exists pos next,ready_routed_table s tab ks ns ord size stride cap pos next /\0<w2n next<=cap /\w2n next=2*w2n pos).
Lemma table_contents_segments {F}(s:state 64 F) hp tab size stride a:
table_contents s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,array_segments tab stride a b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Low Str.
assert(L:exists pos,insertion_table_layout s tab(array_keys a)(array_nodes a)(array_order a)pos size stride(array_capacity a)).
{ destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
change(2701131776<=w2n tab)in Low;intros b n [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity in *;repeat split;nia.
Qed.
Lemma table_contents_frame {F}(s t:state 64 F)hp stop tab size stride lanes a:
table_contents s hp tab size stride a ->w2n hp<=w2n stop ->table_key_width size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,array_segments tab stride a b n ->contained_word b n cell ->memory t cell=memory s cell) ->
table_contents t stop tab size stride a.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Grow Width Lanes Dom Byte Same.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]].
destruct Shape as[(Layout & Head & Empty)|(p & q & Ready & Range & Twice)].
- left;pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Cell:forall i,i<=80 ->gas_cell t tab i=gas_cell s tab i).
{ intros i B;unfold gas_cell;apply(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes a));lia);lia. }
assert(Slot:forall i v,i<=80 ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v B [D V];split;[now rewrite Dom|now rewrite Cell]. }
split.
+ pose proof(proj1 Layout)as R;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+ split;[intros i v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head i v Cases)]|unfold root_known_empty;rewrite Cell by lia;exact Empty].
- right;exists p,q;split;[exact(frame_routed_table s t tab _ _ _ size stride lanes _ p q Ready (proj2 Range) Ak Lanes Width Dom Byte Same)|auto].
Qed.
End Qz9f7.

Module Qz9f8.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.
Import Qz517 Qz5aa Qz52b Qz51c Qz15a.
Definition pool_head (slots:list(word 64)):=hd (n2w 0) slots.
Fixpoint pool_links {F}(s:state 64 F) nodes (slots:list(word 64)):Prop:=
match slots with []=>True |i::rest=>node_link s nodes i 0 (pool_head rest) /\pool_links s nodes rest end.
Definition free_node_pool {F}(s:state 64 F) tab nodes (frontier:word 64) (live:word 64->Prop) slots:=
leaf_table_slot s tab 72 (pool_head slots) /\NoDup slots /\
Forall(fun i:word 64=>0<w2n i<w2n frontier /\~live i)slots /\pool_links s nodes slots.
Definition pool_balance (count frontier:word 64)(slots:list(word 64)):=
w2n frontier=(if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots).
Lemma pool_links_frame {F}(s t:state 64 F) nodes slots:
pool_links s nodes slots ->(forall i,List.In i slots ->memory t(node_field_word nodes i(n2w 0))=memory s(node_field_word nodes i(n2w 0))) ->
pool_links t nodes slots.
Proof.
induction slots as[|i rest IH];intros L Frame;[exact I|].
destruct L as(Head & Tail);split;[unfold node_link in *;rewrite Frame by(now left);exact Head|].
apply IH;[exact Tail|intros j J;apply Frame;now right].
Qed.
Theorem pop_free_node {F}(s t:state 64 F) tab nodes frontier live i rest cap ret:
free_node_pool s tab nodes frontier live (i::rest) ->nodes_separate tab nodes cap ->w2n frontier<=cap+1 ->
leaf_table_slot s tab 40 nodes ->memaddrs s(node_field_word nodes i(n2w 0)) ->code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\ ~List.In i rest /\ ~live i /\
free_node_pool t tab nodes frontier live rest /\forall a,a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros([D H] & Dist & All & Link & Tail) Sep N Ns Access Code T Run.
inversion Dist as[|? ? Fresh Unique];subst.
inversion All as[|? ? [Inside Dead] Other];subst.
assert(NZ:i<>n2w 0) by(intro E;subst i;change(0<0<w2n frontier) in Inside;lia).
destruct(allocate_free_node_result s t tab i ret T D H NZ Run) as(-> & Frame).
destruct(allocate_free_node_head s t tab nodes i (pool_head rest) _ Code Ns (conj Link Access) T D H NZ Run) as(G & Top).
split;[reflexivity|split;[exact G|split;[exact Fresh|split;[exact Dead|split;[|exact Frame]]]]].
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|exact Top]|].
split;[exact Unique|split;[exact Other|]];apply(pool_links_frame s t nodes rest Tail).
intros j J;rewrite Forall_forall in Other;specialize(Other j J);apply Frame;intro E.
apply(header_outside_nodes tab nodes cap j(n2w 0)72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity));symmetry;exact E.
Qed.
End Qz9f8.

Module Qz9f9.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.
Import Qz517 Qz5aa Qz52b Qz51c Qz15a.
Import Qz9f8 Qz533.
Lemma pool_word (m:word 64->word_lab 64) addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Fixpoint check_pool_nodes (m:word 64->word_lab 64)(nodes frontier:word 64)(live:word 64->bool)(slots:list(word 64)):bool:=
match slots with []=>true |i::rest=>
(0<?w2n i) && (w2n i<?w2n frontier) && negb(live i) &&
negb(existsb(fun j=>bool_decide(i=j))rest) &&
bool_decide(theWord(m(node_field_word nodes i(n2w 0)))=pool_head rest) &&
check_pool_nodes m nodes frontier live rest end.
Lemma absent_pool_slot (i:word 64) rest:
negb(existsb(fun j=>bool_decide(i=j))rest)=true <->~List.In i rest.
Proof.
rewrite Bool.negb_true_iff;split.
- intros No In;assert(Yes:existsb(fun j=>bool_decide(i=j))rest=true)
by(apply existsb_exists;exists i;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
- intros Not;destruct(existsb _ rest) eqn:E;[|reflexivity];apply existsb_exists in E as(j & J & Eq).
apply bool_decide_spec in Eq;subst j;contradiction.
Qed.
Theorem check_pool_nodes_exact {F}(s:state 64 F)nodes frontier live slots:
check_pool_nodes(memory s)nodes frontier live slots=true <->
NoDup slots /\Forall(fun i:word 64=>0<w2n i<w2n frontier /\~(live i=true))slots /\pool_links s nodes slots.
Proof.
induction slots as[|i rest IH];cbn [check_pool_nodes pool_links].
- split;[intros;split;[constructor|split;constructor]|reflexivity].
- rewrite !Bool.andb_true_iff,absent_pool_slot,!N.ltb_lt,Bool.negb_true_iff,IH.
split.
+ intros(Ch & Uni & Safe & Links);destruct Ch as [[[[L U] Dead] Fresh] Link].
apply bool_decide_spec in Link;split;[now constructor|split;[constructor;[split;[lia|congruence]|exact Safe]|]].
split;[unfold node_link;rewrite <-(Link);apply pool_word|exact Links].
+ intros(Uni & Safe & Lk & More);inversion Uni as[|? ? Fresh Unique];subst;inversion Safe as[|? ? [[L U] Dead] Valid];subst.
assert(B:live i=false) by(destruct(live i);auto;contradiction).
assert(Link:bool_decide(theWord(memory s(node_field_word nodes i(n2w 0)))=pool_head rest)=true)
by(apply bool_decide_spec;unfold node_link in Lk;rewrite Lk;reflexivity).
tauto.
Qed.
Definition check_free_pool (m:word 64->word_lab 64)(tab nodes count frontier:word 64) live slots:=
bool_decide(theWord(m(tab+n2w 72)%w)=pool_head slots) &&
(w2n frontier =? (if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots)) &&
check_pool_nodes m nodes frontier live slots.
Theorem reflected_pool_exact {F}(s:state 64 F)tab nodes count frontier live slots:
memaddrs s(tab+n2w 72)%w ->
(check_free_pool(memory s)tab nodes count frontier live slots=true <->
free_node_pool s tab nodes frontier(fun i=>live i=true)slots /\pool_balance count frontier slots).
Proof.
intro D;unfold check_free_pool;rewrite !Bool.andb_true_iff,N.eqb_eq,check_pool_nodes_exact.
split.
- intros(Pair & Unique & Ok & Links);destruct Pair as[Head Bal];apply bool_decide_spec in Head.
split;[split;[split;[exact D|unfold gas_cell;rewrite <-Head;apply pool_word]|auto]|exact Bal].
- intros(([Domain H] & Unique & Ok & Links) & Bal);split;[split;[apply bool_decide_spec;unfold gas_cell in H;rewrite H;reflexivity|exact Bal]|auto].
Qed.
End Qz9f9.

Module Qz9fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import alignment.
Import Qz681 Qz6b0 Qz67d Qz183.
Import Qz9f7 Qz5bb Qz599 Qz9f8 Qz9f9 Qz5c5 Qz17c Qz161 Qz598 Qz186.
Definition reusable_table_contents {F}(s:state 64 F)(hp tab:word 64)size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
1<=array_half a /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n hp /\
exists pos next live slots,insertion_table_layout s tab ks ns ord pos size stride cap /\node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\
(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0 /\root_known_empty s tab /\forall i,~live i) \/(0<w2n pos /\exists root tag,routed_index s tab ns ord root size pos cap live tag(fun i=>Qz598.slot_address ks i stride))).
Lemma fresh_empty_pool {F}(s:state 64 F)tab ns next cap stride live:
node_header s tab(n2w 0)next cap stride ->free_node_pool s tab ns next live [].
Proof.
intros H;split;[exact(H 72 _ (or_introl eq_refl))|split;[constructor|split;constructor]].
Qed.
Theorem fresh_contents_reusable {F}(s:state 64 F)hp tab size stride a:
table_contents s hp tab size stride a ->reusable_table_contents s hp tab size stride a.
Proof.
intros(Min & Ak & An & Ao & End & Shape);split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(Layout & Head & Empty)|(pos & next & ((Layout & Head) & root & live & tag & Idx & Bound) & Range & Twice)].
- exists(n2w 0),(n2w 1),(fun _:word 64=>False),([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply fresh_empty_pool;exact Head|split;[reflexivity|]]]].
split;[change(0<1<=2*array_half a);lia|split;[intros i Bad;contradiction|left;auto]].
- exists pos,next,live,([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply fresh_empty_pool;exact Head|]]].
assert(P:0<w2n pos)by lia;assert(Nz:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);split;[unfold pool_balance;rewrite Nz;change(w2n next=2*w2n pos+0);lia|].
split;[exact Range|split;[exact Bound|right;split;[exact P|exists root,tag;exact Idx]]].
Qed.
Lemma table_contents_free_head {F}(s:state 64 F)hp tab size stride a:
table_contents s hp tab size stride a ->gas_cell s tab 72=panSem.Word(n2w 0).
Proof.
intros(_ & _ & _ & _ & _ & [(L & Head & _)|(p & q & ((_ & Head) & _) & _)]);
exact(proj2(Head 72 _ (or_introl eq_refl))).
Qed.
Lemma released_head_excludes_fresh {F}(s:state 64 F)hp tab ns size stride a next live leaf slots:
leaf<>n2w 0 ->free_node_pool s tab ns next live(leaf::slots) ->~table_contents s hp tab size stride a.
Proof.
intros Nz ((D & H) & _) Fresh;pose proof(table_contents_free_head s hp tab size stride a Fresh)as Old;rewrite Old in H;injection H as Eq;apply Nz;exact(eq_sym Eq).
Qed.
End Qz9fa.

Module Qz9fb.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.
Import Qz517 Qz5aa Qz52b Qz51c Qz15a.
Import Qz9f8 Qz533.
Theorem remove_last_live_node {F}(s t:state 64 F) tab nodes root bytes cap next slots:
free_node_pool s tab nodes next (fun i=>i=root) slots ->pool_balance(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap+1 ->nodes_separate tab nodes cap ->
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->leaf_table_slot s tab 24(n2w 1) ->
ordered_nodes s nodes(bytes*n2w 8)%w (fun i=>i=root)(fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16(n2w 0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24(n2w 0) /\leaf_table_slot t tab 56(n2w 0) /\
free_node_pool t tab nodes next (fun _=>False)(root::slots) /\pool_balance(n2w 0)next(root::slots).
Proof.
intros(Free & Unique & All & Links) Bal Iroot Max Sep C T Len Nodes Root Count Tree Back Run.
destruct(public_singleton_removed s t tab nodes root bytes (pool_head slots) cap C T Sep ltac:(lia) Len Nodes Root Count Free Tree Back Run)
as(Zero & Empty & Head & Link & Frame).
split;[exact Zero|split;[exact Empty|split]].
- split;[exact Head|].
rewrite Forall_forall in All;split.
+ constructor;[intro H;exact(proj2(All root H)eq_refl)|exact Unique].
+ split.
* constructor;[split;[exact Iroot|auto]|rewrite Forall_forall;intros j J;split;[exact(proj1(All j J))|auto]].
* split;[exact Link|apply(pool_links_frame s t nodes slots Links)].
intros j J;destruct(All j J) as(R & Diff);apply Frame.
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 24 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 56 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
intro E;apply Diff;apply word_eq_w2n;apply(f_equal w2n) in E.
destruct Sep as(_ & Safe & _);rewrite (bounded_node_field nodes j (n2w 0) cap Safe ltac:(lia) ltac:(reflexivity)),(bounded_node_field nodes root (n2w 0) cap Safe ltac:(lia) ltac:(reflexivity)) in E;lia.
- unfold pool_balance in *;change(w2n next=2+N.of_nat(length slots)) in Bal.
change(w2n next=1+N.of_nat(S(length slots)));lia.
Qed.
End Qz9fb.

Module Qz9fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import alignment.
Import Qz681 Qz17c Qz161 Qz6b0 Qz67d Qz186 Qz183.
Import Qz9f7.
Definition segments_avoid (owns:word 64->N->Prop) tab stride a:=
separated_segments owns tab stride(array_keys a)(array_nodes a)(array_order a)(array_capacity a).
Lemma unpack_owned_table {F}(s:state 64 F)hp tab size stride owns:
owned_heap_table s hp tab size stride(separated_segments owns tab stride) ->
exists a,table_contents s hp tab size stride a /\segments_avoid owns tab stride a.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Range & Twice & Min & Ak & An & Ao & End).
exists(Build_table_arrays ks ns ord half);split;[|exact Sep];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;auto]]]]].
Qed.
Theorem insert_table_contents {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
table_contents s hp tab size stride a ->segments_avoid owns tab stride a ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key size cell ->exists b n,owns b n /\contained_word b n cell) ->
w2n key+size<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n tab ->
table_key_width size ->stride=8*lanes ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_contents t stop tab size stride new /\segments_avoid owns tab stride new /\
forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell.
Proof.
intros(Min & Ak & An & Ao & End & Shape) Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay & Head & Empty)|(p & q & Ready & Range & Twice)].
- assert(E:empty_owned_table s hp tab size stride owns).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj Lay(conj Head(conj Empty(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))). }
destruct(first_owned_table_insert s t tab hp size stride owns key value ret E Bounds H High M T K V Run)as(Ht & R & Frame).
destruct(unpack_owned_table _ _ _ _ _ _ R)as(new & Post & S).
exists hp,new;exact(conj Ht(conj A(conj(conj(N.le_refl _)High)(conj Post(conj S Frame))))).
- assert(L:owned_heap_table s hp tab size stride(separated_segments owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
destruct(insert_around_segments s t tab hp key value ret size stride lanes owns L Bounds Query Fit H A High Base Width Str M T K V Run)
as((stop & P & Al & Span & R) & Frame).
destruct(unpack_owned_table _ _ _ _ _ _ R)as(new & Post & S);exists stop,new;exact(conj P(conj Al(conj Span(conj Post(conj S Frame))))).
Qed.
End Qz9fc.

Module Qz9fd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import alignment.
Import Qz681 Qz17c Qz161 Qz6b0 Qz67d Qz186 Qz183.
Import Qz9f7.
Import Qz9fc.
Record table_instance:={table_address:word 64;table_bytes:N;table_lanes:N;table_arrays_at:table_arrays}.
Definition table_stride r:=8*table_lanes r.
Definition instance_segments r:=array_segments(table_address r)(table_stride r)(table_arrays_at r).
Definition instance_ready {F}(s:state 64 F)hp r:=
sourceBase<=w2n(table_address r) /\table_key_width(table_bytes r) /\8<=table_stride r /\
table_contents s hp (table_address r)(table_bytes r)(table_stride r)(table_arrays_at r).
Definition apart_from (F:word 64->N->Prop) r:=forall b n c k,F b n ->instance_segments r c k ->segment_apart b n c k.
Lemma apart_as_segments owns r:apart_from owns r <->segments_avoid owns(table_address r)(table_stride r)(table_arrays_at r).
Proof.
split.
- intros A b n Own;unfold table_outside_segment;repeat split;apply(A b n _ _ Own);unfold instance_segments,array_segments,table_segment;auto 6.
- intros A b n c k Own Seg;destruct(A b n Own)as(Head & Keys & Nodes & Ord);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
Lemma apart_instances r q:apart_from(instance_segments r)q ->apart_from(instance_segments q)r.
Proof. intros A b n c k B C;destruct(A c k b n C B);unfold segment_apart;auto. Qed.
Definition instance_group {F}(s:state 64 F)hp (owns:word 64->N->Prop) rows:=
(forall r,List.In r rows ->instance_ready s hp r /\apart_from owns r) /\
forall r q,List.In r rows ->List.In q rows ->table_address r<>table_address q ->apart_from(instance_segments q)r.
Definition other_segments (owns:word 64->N->Prop) rows (b:word 64)(n:N):Prop:=
owns b n \/exists r,List.In r rows /\instance_segments r b n.
Definition replace_arrays r a:=Build_table_instance(table_address r)(table_bytes r)(table_lanes r)a.
Theorem insert_in_table_group {F}(s t:state 64 F)hp owns r rows key value ret:
instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros(Items & Pairs) Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as((Base & Width & Wide & Rep) & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
destruct(insert_table_contents s t hp (table_address r)(table_bytes r)(table_stride r)(table_lanes r)(table_arrays_at r)(other_segments owns rows) key value ret
Rep (proj1(apart_as_segments _ _)Full) Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop & a & P & Al & Span & New & S & Frame).
set(fresh:=replace_arrays r a).
assert(Apart:apart_from(other_segments owns rows)fresh)by(apply(proj2(apart_as_segments _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[|exact Frame]]]].
split.
- intros q [<-|In].
+ split;[exact(conj Base(conj Width(conj Wide New)))|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(table_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.
End Qz9fd.

Module Qz9fe.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Theorem singleton_release_contents {F}(s t:state 64 F) hp tab a size stride root next slots:
let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let cap:=array_capacity a in
1<=array_half a ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
insertion_table_layout s tab keys nodes order (n2w 1) size stride cap ->
node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab nodes next(fun i=>i=root)slots ->pool_balance(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) ->
node_link s nodes root 16(n2w 0) ->code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reusable_table_contents t hp tab size stride a /\
check_free_pool(memory t)tab nodes(n2w 0)next(fun _=>false)(root::slots)=true /\
~table_contents t hp tab size stride a.
Proof.
intros keys nodes order cap Min Ak An Ao End (R & KL & KR & _ & Width & Len & Str & Keys & Ns & Count & Ord)
H Pool Bal Range Limit Root Tree Back Code T Run.
assert(Sep:nodes_separate tab nodes cap) by (destruct R as (Lo & NR & OR);pose proof(w2n_lt order);unfold nodes_separate;split;[lia|split;[lia|auto]]).
destruct(remove_last_live_node s t tab nodes root(n2w size)cap next slots Pool Bal Range ltac:(lia) Sep Code T Len Ns Root Count Tree Back Run)
as(Zero & Empty & New & Balanced).
destruct(public_singleton_removed s t tab nodes root(n2w size)(pool_head slots)cap Code T Sep ltac:(lia) Len Ns Root Count (proj1 Pool) Tree Back Run)
as(_ & _ & Free & _ & Frame).
assert(Keep:forall off w,off<88 ->off<>24 ->off<>56 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Low D24 D56 D72 [Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Valid|unfold gas_cell;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia|reflexivity].
exact(header_outside_nodes tab nodes cap root(n2w 0) off Sep ltac:(lia) ltac:(reflexivity) Low). }
split.
- split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),next,(fun _:word 64=>False),(root::slots);split.
+ change(insertion_table_layout t tab keys nodes order (n2w 0) size stride cap).
unfold insertion_table_layout;repeat first[assumption|solve[change(0<=cap);lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
+ split.
* intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first [exact Free|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply H;auto 8]].
* split;[exact New|split;[exact Balanced|split;[change(0<w2n next<=cap);lia|split;[intros i Bad;contradiction|left;split;[reflexivity|split;[exact(proj2 Empty)|tauto]]]]]].
- split.
+ apply(proj2(reflected_pool_exact t tab nodes(n2w 0)next(fun _=>false)(root::slots)(proj1 Free))).
split;[|exact Balanced];destruct New as(Head & Unique & All & Links);split;[exact Head|split;[exact Unique|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros i [Bounds _];split;[exact Bounds|discriminate].
+ eapply released_head_excludes_fresh;[|exact New];intro Eq;rewrite Eq in Range;change(w2n(n2w 0:word 64)) with 0 in Range;lia.
Qed.
End Qz9fe.

Module Qz9ff.
Import Base.
Import panSem.
Import Qz7e Qz63b.
Open Scope N_scope.
Lemma reached_return_time {F} root (start:state 64 F) body entry:
reached root start body entry ->clock(snd(evaluate(root,start)))<=clock(snd(evaluate(body,entry))).
Proof. induction 1;[reflexivity|eapply N.le_trans;[exact IHreached|apply child_exit_clock;assumption]]. Qed.
End Qz9ff.
