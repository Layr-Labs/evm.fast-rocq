From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0004 ProofBatch0007 ProofBatch0025 ProofBatch0039 ProofBatch0048 ProofBatch0024 ProofBatch0022 ProofBatch0034 ProofBatch0010 ProofBatch0011 ProofBatch0050 ProofBatch0012 ProofBatch0005 ProofBatch0027 ProofBatch0052 ProofBatch0036 ProofBatch0023 ProofBatch0021 ProofBatch0035 ProofBatch0030 ProofBatch0029 ProofBatch0006 ProofBatch0013 ProofBatch0001 ProofBatch0031 ProofBatch0014 ProofBatch0043 ProofBatch0040 ProofBatch0044 ProofBatch0008 ProofBatch0016 ProofBatch0028 ProofBatch0026 ProofBatch0032 ProofBatch0041 ProofBatch0038 ProofBatch0051 ProofBatch0042 ProofBatch0045 ProofBatch0049 ProofBatch0037 ProofBatch0020 ProofBatch0015 ProofBatch0046 ProofBatch0019 ProofBatch0017 ProofBatch0033 ProofBatch0047 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module Qzd00.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651 Qz61c Qz4f9 Qz2ea.
Import asm.
Import panLang.

Import Qz2ac.
Import Qzcff Qzcfe Qzbce Qz623 Qz1a Qz1 Qz2bc Qz4a.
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
End Qzd00.

Module Qzd01.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651 Qz61c Qz4f9 Qz2ea.
Import asm.
Import panLang.

Import Qz2ac.
Import Qzd00 Qzcff Qzcfe Qzcfd Qz4a.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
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
End Qzd01.

Module Qzd02.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651 Qz61c Qz4f9 Qz2ea.
Import asm.
Import panLang.

Import Qz2ac.
Import Qzd00 Qzcff Qzcfe Qzcfd Qz4a.
Import Qzd01.
Theorem bound_output_scan {F}(start s u:state 64 F) p xs b ls rt q out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")xs ->Qz81.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
has_word(set_locals ls(dec_clock s))account_output_key out ->
reached b(set_locals ls(dec_clock s))q u ->lane_store q=true ->
exists x len,code x=guest_table /\reached balance_scan x q u /\has_word x account_output_key out /\w2n out+56<=scratchStart /\
eval x balance_length=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Output Visit Mark;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(lane_passed_guard en u q C Visit Mark)as(st & z & Region & Guard & Tail).
pose proof(path_code _ en C _ _ Region)as Cs;destruct(normal_balance_guard st z Cs Guard)as(-> & len & Len & Fit).
destruct scan_prefix_shape as(Shape & Clear & Reset & End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en clear_balance st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(initialized_output_site start s st p xs decoder_body ls rt clear_balance M Base At Here Enter ClearAt eq_refl)as(out' & Out & Ext).
assert(EntryOut:has_word st account_output_key out)by(unfold has_word;rewrite(decoder_output_local en st clear_balance C ClearAt eq_refl);exact Output).
unfold has_word in EntryOut,Out;rewrite EntryOut in Out;injection Out as <-.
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
exists x,len;split;[exact Cx|];split;[exact Scan|split;[unfold has_word;rewrite Keep by(left;reflexivity);exact EntryOut|]].
split;[exact Ext|split;[rewrite(read_balance_length st x (Keep _ (or_intror eq_refl)));exact Len|exact Fit]].
Qed.
Lemma lane_body_range {F}(s t:state 64 F) e out len i dst:
code s=guest_table ->has_word s account_output_key out ->w2n out+56<=scratchStart ->
eval s balance_length=Some(ValWord len) ->has_word s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->
reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->
w2n out+8<=w2n dst /\ w2n dst+8<=w2n out+40.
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

Theorem decoder_lane_range {F}(start s:state 64 F)p args b ls rt out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
has_word(set_locals ls(dec_clock s))account_output_key out ->
forall e u dst,reached b(set_locals ls(dec_clock s))(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst /\ w2n dst+8<=w2n out+40.
Proof.
intros M Base At Here Enter O e u dst Visit Read.
destruct(bound_output_scan _ _ _ _ _ _ _ _ _ out M Base At Here Enter O Visit eq_refl)
as(x & len & Cx & Scan & Out & Ext & Len & Bound).
destruct(scan_iteration_origin x u _ out len Cx Out Len Scan eq_refl)as(entry & i & Ce & In & V & L & I & Active).
exact(lane_body_range entry u e out len i dst Ce V Ext L I Active Bound In Read).
Qed.
End Qzd02.

Module Qzd03.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbce Qzbcd Qz622.
Import Qzcf3 Qzcf4 Qzbcf Qz60c Qz56 Qz2ac Qzab4 Qz473 Qz479 Qz477 Qz170 Qz616 Qz4f5 Qz55 Qz63.
Import panLang.
Import Qz3de Qzcf5 Qzcf6 Qzd02 Qzcfc Qz3bb Qz3bc Qz9d Qz70 Qz48f Qz491.
Definition older_room {F}(s:state 64 F)(a:word 64):=exists hp fp sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp /\w2n a+8<=w2n hp.
Lemma older_room_globals {F}(u z:state 64 F) a:globals z=globals u ->older_room u a ->older_room z a.
Proof. intros G(hp & fp & sp & P & O & B);exists hp,fp,sp;split;[unfold arena_pointers in *;rewrite G;exact P|auto]. Qed.
Example memzero_evm_safe:evm_safe_callee 3(strlit "memzero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem older_decoder_flow_with_room {F}(start s t:state 64 F)p args b ls rt r addr out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key root_constants ->global_word start key) ->
let en:=set_locals ls(dec_clock s) in
has_word en account_output_key out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->older_room en addr ->
evaluate(b,en)=(r,t) ->finish_or_error r ->older_room t addr /\memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>older_room u addr /\ tracked_word addr(memory s addr)u).
assert(Same:forall u z,memory_globals z=memory_globals u ->P u ->P z).
{ intros u z E (Room & Cell);split;[exact(older_room_globals u z addr (f_equal snd E) Room)|exact(tracked_word_frame addr(memory s addr) u z E Cell)]. }
assert(KeepOut:forall q u,reached decoder_body en q u ->account_output_site q=true ->has_word u account_output_key out).
{ intros q u V G;unfold has_word;rewrite(decoder_output_local en u q C V G);exact Out. }
assert(Caught:preserves_phrase decoder_body en P caught_item).
{ intros u o z Visit [(hp & fp & sp & Ptr & Ord & Hi) Cell] E Good.
destruct(caught_item_low_region u z hp fp sp o (path_mapped _ en _ _ Ms Visit) Ptr Ord E Good) as(next & Pz & Oz & Inc & _ & _ & Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold tracked_word in *;rewrite Low by lia;exact Cell]. }
assert(Keep:preserves_phrase decoder_body en P decoder_body).
{ refine(invariant_check_sound decoder_body en P Same decoder_leaf decoder_rlp _ _ decoder_body decoder_plan).
- intros q Check;unfold decoder_leaf in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) _ Pure _ _ _ (path_code _ en C _ _ Visit) E) Prior). }
destruct q;try discriminate Action.
+ intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold decoder_store_class in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i & In & Eq);apply bool_decide_spec in Eq;subst e.
destruct(initialized_decoder_field_width start s u p args decoder_body ls rt i e0 val (proj1 M) Constants At Here Enter Visit V)as(w & ->).
rewrite(account_field_eval u out i (KeepOut _ _ Visit eq_refl))in D;injection D as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;pose proof(field_fits i In);rewrite frame_slot_offset in Eq by lia;lia.
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(scalar_rhs_value e0 u val Scalar V)as(w & ->);split;[|exact Logic.I];intro Eq;subst dst.
destruct(decoder_lane_range _ _ _ _ _ _ _ out M Base At Here Enter Out _ _ _ Visit D);lia. }
unfold P,tracked_word in *;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as <- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as <- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(misses_words_sound _ _ _ _ _ _ (Sep dst val D V) Put);exact(proj2 Prior).
+ destruct o as[[[dst|][[tag [key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
* apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(fail_has_no_flow u z _ o (path_code _ en C _ _ Visit) E Good).
* apply bool_decide_spec in Clear;rewrite Clear.
refine(preserves_plain_call _ _ P Same None _ _ eq_refl _).

intros u body loc sh o z Visit Prior Call E Good;pose proof(path_code _ en C _ _ Visit)as Cu.
destruct Call as(vals & Values & Lookup & T);rewrite Cu in Lookup.
pose proof Lookup as Saved;unfold lookup_code in Lookup;rewrite memzero_lookup_region in Lookup.
cbn[clear_balance_args extra.OPT_MMAP]in Values;rewrite(account_field_eval u out 8 (KeepOut _ _ Visit eq_refl))in Values;injection Values as <-.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;lazymatch type of E with evaluate(_,?st)=_=>exact(evm_safe_callee_sound 3 _ memzero_evm_safe _ _ _ _ Saved st z ex Cu E)end. }
split;[apply(older_room_globals u z addr);[lazymatch type of E with evaluate(_,?st)=_=>exact(memzero_keeps_globals st z _ Cu E)end|exact(proj1 Prior)]|].
unfold tracked_word; lazymatch type of E with evaluate(_,?st)=_=>pose proof(cleared_range st z (out+n2w 8)%w 32 v eq_refl eq_refl ltac:(change(64<18446744073709551616);lia)
ltac:(rewrite frame_slot_offset by lia;lia) E)as K end.
rewrite(K addr) by(left;rewrite frame_slot_offset by lia;lia);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold decoder_rlp in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi) Cell].
destruct(decoder_rlp_low_region u z f xs body loc sh o hp fp sp In (path_mapped _ en _ _ Ms Visit) Ptr Ord Call E Good)as(next & Pz & Oz & Inc & _ & _ & Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold tracked_word in *;rewrite Low by lia;exact Cell]. }
assert(Flow:launch_flow r)by(destruct r as[[| | | |v|tag err|event]|];exact GoodFlow || contradiction).
exact(Keep en _ t (reached_root _ _) (conj Arenas eq_refl) Run Flow).
Qed.

Theorem older_decoder_flow {F}(start s t:state 64 F)p args b ls rt r addr out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key root_constants ->global_word start key) ->
let en:=set_locals ls(dec_clock s) in
has_word en account_output_key out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->older_room en addr ->
evaluate(b,en)=(r,t) ->finish_or_error r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
exact(proj2(older_decoder_flow_with_room start s t p args b ls rt r addr out
M Base At Here Enter Constants Out Floor Ext Arenas Run GoodFlow)).
Qed.

Theorem older_decoder_cell {F}(start s t:state 64 F)p args b ls rt ret addr out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key root_constants ->global_word start key) ->
let en:=set_locals ls(dec_clock s) in
has_word en account_output_key out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->older_room en addr ->
evaluate(b,en)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run.
exact(older_decoder_flow start s t p args b ls rt _ addr out M Base At Here Enter Constants Out Floor Ext Arenas Run Logic.I).
Qed.
End Qzd03.

Module Qzd04.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Definition delegation_unproved f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256"]).


Lemma delegation_cases f:delegation_data f=true ->
f=strlit "htab_new" \/f=strlit "key_to_nibbles" \/delegation_unproved f=true.
Proof.
unfold delegation_data;rewrite existsb_exists;intros(g & In & Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Theorem initialized_delegation_words input ctxt s0 k en ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 -> let start:=set_clock k s0 in
reached Qz1e.entry_call start depth_prepare en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->gas_cell en ev 112=panSem.Word msg ->
(forall entry, reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->
Qz81.entry_call s f args b ls rt -> forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
table_writes_separate b(set_locals ls(dec_clock s))addr) ->
(forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w /\
(singleton_root s ev rec ->table_writes_separate b(set_locals ls(dec_clock s))(rec+n2w 16)%w)).
Proof.
intros D start Depth Root Gap Cells Floor Ext Value Delegate.
intros site s args b ls rt At Here Enter.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Depth) as C.
pose proof(path_code _ _ C _ _ At) as Cs.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One))) by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L) as ->.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Body:reached depth_prepare en deleg_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as BodyAt.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
assert(W:forall addr, addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->table_writes_separate deleg_body entry addr).
{ intros addr Choice;assert(FloorA:scratchStart<=w2n addr).
{ destruct Choice as[Eq|Eq];rewrite Eq;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
apply(delegation_data_footprint input ctxt s0 k entry ev addr D BodyAt (eq_trans G (proj1 Root)) FloorA).
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Choice as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia.
- intros p u f xs q loc sh Visit Call Class H;pose proof(reached_trans _ _ _ _ _ _ BodyAt Visit)as All.
destruct(delegation_cases f Class)as[Eq|[Eq|Other]];[subst f|subst f|exact(Delegate _ Body _ _ _ _ _ _ _ Visit Call Other H addr Choice)].
+ exact(heap_table_constructor_writes start u p xs q loc sh addr M (declaration_base _ _ _ D) All Call H FloorA).
+ exact(delegation_nibble_writes input ctxt s0 k entry p u xs q loc sh addr D BodyAt Visit Call H FloorA). }
split;[apply W;left;reflexivity|intro _Root;apply W;right;reflexivity].
Qed.
End Qzd04.

Module Qzd05.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Definition semantic_dispatch_leaf(p:prog 64):=
pure_statement p ||dispatch_copy_mark p || match p with Store a e=>dispatch_direct a e|_=>false end.
Definition query_name f:=existsb(fun g=>bool_decide(f=g))account_queries.
Definition semantic_dispatch_callee f:= dispatch_reader f ||fee_entry f ||bool_decide(f=strlit "compute_jumpdests") ||query_name f.
Example semantic_dispatch_check:invariant_check semantic_dispatch_leaf semantic_dispatch_callee dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma below_dispatch_offsets ev addr:
handler_frame_cells ev ->w2n addr<w2n ev ->
forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w.
Proof.
intros Cells Below i Small _ Eq;apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia.
Qed.
Lemma direct_separated_dispatch_cell {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(dispatch_message_store_separate en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Away;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.


Theorem separated_dispatch_from_account_frames input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
(forall p args,calls_here p(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p f args) ->
evaluate(dispatch_body,en)=(r,t) ->finish_or_error r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@tracked_word F addr(memory en addr))end.
assert(Keep:preserves_phrase dispatch_body en P dispatch_body).
{ refine(invariant_check_sound _ _ P (tracked_word_frame addr(memory en addr)) semantic_dispatch_leaf semantic_dispatch_callee _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold semantic_dispatch_leaf in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ C _ _ Visit) E) Val).
+ apply dispatch_copy_exact in Copy;subst p.
refine(preserves_plain_call dispatch_body en P (tracked_word_frame addr(memory en addr)) None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(dispatch_copy_separates_scratch start u b ls rt addr M
(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root At) Enter Floor)as Foot.
pose proof(path_code _ _ C _ _ At)as Cu;unfold P,tracked_word in *;
rewrite(run_memory_cell b (set_locals ls(dec_clock u))addr Cu Foot (_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cu Enter) rr v Body);exact Prior.
+ destruct p;try discriminate Direct;unfold P,tracked_word in *;
rewrite(direct_separated_dispatch_cell en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor Away Visit Direct E);exact Val.
- intros p f args H Here;unfold semantic_dispatch_callee in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:table_writes_separate b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock s)) _ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply Away;lia. }
pose proof(separated_fee_writes s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+ unfold query_name in Query;apply existsb_exists in Query as(g & In & Eq);apply bool_decide_spec in Eq;subst g;
exact(Data p f args In Here). }
apply(Keep _ r _ (reached_root _ _) eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
Theorem dispatch_from_account_frames input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->w2n addr<w2n ev ->
(forall p args,calls_here p(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p f args) ->
evaluate(dispatch_body,en)=(r,t) ->finish_or_error r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Below Bitmap Data Run Flow.
exact(separated_dispatch_from_account_frames input ctxt s0 k en ev msg addr r t
D Root Ev Cells Value Ext Floor(below_dispatch_offsets ev addr Cells Below)Bitmap Data Run Flow).
Qed.
End Qzd05.

Module Qzd06.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qz2bc Qz67 Qz491 Qz48f Qz48e.


Example bitmap_no_error:evm_safe_callee 6(strlit "compute_jumpdests")=true.
Proof. vm_compute;reflexivity. Qed.
End Qzd06.

Module Qzd07.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz610 Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qz61a Qz619.
Definition depth_tag_actions {F}(en:state 64 F) ev rec:=forall p f args,
depth_helper f=true ->calls_here p f args ->
preserves_invocation depth_prepare en (fun s=>root_credit s ev rec word_root_cap)p f args.


Theorem depth_actions_keep_tag {F}(en t:state 64 F) ev rec rv:mapped en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->reservoir_tag_separate en ev rec ->depth_tag_actions en ev rec ->
evaluate(depth_prepare,en)=(Some(panSem.Return rv),t) ->singleton_root t ev rec.
Proof.
intros M Root Gap Cells Reservoir Calls Run.
set(P:=fun s:state 64 F=>root_credit s ev rec word_root_cap).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P (fun s t Eq=>root_credit_frame s t ev rec word_root_cap Eq)
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p H;unfold direct_prepare in H;apply orb_true_iff in H as[Pure|H];[exact(pure_funding_phrase _ _ _ _ _ _ (proj1 M) Pure)|].
apply prepare_store_exact in H;intros s r z At Fund E Flow;apply single_root_credit;apply single_root_credit in Fund.
pose proof(path_mapped _ _ _ _ M At) as Ms.
destruct H as[H|[H|H]];subst p;pose proof(normal_store_flow _ _ _ _ _ E Flow) as ->.
+ exact(frame_store_keeps_tag 200 _ s z ev rec Ms Fund Gap Cells ltac:(lia) E).
+ exact(frame_store_keeps_tag 192 _ s z ev rec Ms Fund Gap Cells ltac:(lia) E).
+ exact(reservoir_keeps_tag en s z ev rec Ms Fund Cells Reservoir At E).
- intros p f args H Here;apply orb_true_iff in H as[Helper|Reader].
+ exact(Calls p f args Helper Here).
+ apply bool_decide_spec in Reader;subst f;intros s b ls rt r z At Fund (vs & _ & L & _) E Flow.
pose proof(path_code _ _ (proj1 M) _ _ At) as C.
assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn L) as ->.
set(st:=set_locals ls(dec_clock s)) in *.
exact(root_credit_frame st z ev rec word_root_cap
(arithmetic_read_only_sound _ (@no_reads_sound F) (function_body guestFn_frame_state_gas_used) eq_refl st z r C E) (root_credit_frame s st ev rec word_root_cap eq_refl Fund)). }
apply single_root_credit;exact(Plan en _ t (reached_root _ _) (proj1(single_root_credit en ev rec) Root) Run Logic.I).
Qed.
Lemma normal_prepare_actions {F}(u s:state 64 F) ev rec:mapped u ->singleton_root u ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->
(forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
reservoir_tag_separate en ev rec /\ depth_tag_actions en ev rec) ->
evaluate(preparation,u)=(None,s) ->singleton_root s ev rec.
Proof.
intros M Root Gap Cells Sites Run;pose proof(proj1 M) as Cu.
destruct(Qz10.source_work_total statement_steps preparation u) as(j & W).
destruct(normal_preparation_mapped_trace u s j Cu Run W) as[(Eq & _)|(en & z & value & i & Ce & Mu & Call & Work & Mt & Cost & _ & Edge)].
- exact(singleton_root_frame u s ev rec Eq Root).
- destruct(Sites en Edge Mu) as(Reservoir & Calls).
exact(singleton_root_frame z s ev rec Mt (depth_actions_keep_tag en z ev rec value
(path_mapped _ _ _ _ M Edge) (singleton_root_frame u en ev rec Mu Root) Gap Cells Reservoir Calls Call)).
Qed.
End Qzd07.

Module Qzd08.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz1e Qz36d Qz6b4 Qz327 Qz32b Qz31f Qz8aa Qze1 Qz31e Qz32a Qz318 Qz2ea Qz1da Qz173 Qz896.
Definition depth_entry_mark(p:prog 64):=match p with
| Seq Skip (Dec k One _ (Dec l One _ _))=>bool_decide(k=strlit "msg") && bool_decide(l=strlit "te")
| _=>false end.
Definition depth_named(f:funname):=bool_decide(f=strlit "depth0_prepare").
Definition invokes_depth(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>depth_named f|_=>false end.
Example depth_origins:origins_checked depth_entry_mark no_origin depth_named /\
guest_sites invokes_depth Qz1e.entry_call=[catch_prepare].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Lemma snapshot_globals {F}(s t:state 64 F) v:evaluate(snapshot_body,s)=(Some(panSem.Return v),t) ->globals t=globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem reached_depth_record_order {F}(start en:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start depth_prepare en ->record_is_cursor en /\ ordered_record_globals(globals en).
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start en depth_prepare C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:invokes_depth p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(reached_selected _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(recover_sole_parent _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(recover_sole_parent _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(recover_sole_parent _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
destruct(recover_sole_parent _ _ _ _ _ G C P8 eq_refl)as(u9 & P9 & X9).
destruct preparation_origins as(_ & Prep & Cont).
destruct(recover_sole_parent _ _ _ _ _ Prep C P9 eq_refl)as(u10 & P10 & X10).
destruct(recover_sole_parent _ _ _ _ _ Cont C P10 eq_refl)as(u11 & P11 & X11).
assert(G5:globals s=globals u5)by(unfold error_binding in X5;inversion X5;subst;reflexivity).
assert(G6:globals u5=globals u6)by(unfold reservoir_binding in X6;inversion X6;subst;reflexivity).
assert(G7:globals u6=globals u7).
{ pose proof(path_code _ _ C _ _ P7) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
unfold snapshot_arm in X7;inversion X7;subst;
match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(snapshot_globals _ _ _ H)end. }
assert(G8:globals u7=globals u8)by(inversion X8;subst;reflexivity).
assert(G9:globals u8=globals u9)by(inversion X9;subst;reflexivity).
assert(G10:globals u9=globals u10).
{ unfold root_open_cont in X10;inversion X10;subst;match goal with H:evaluate(Skip,_)=(None,_)|-_=>
rewrite evaluate_eqn in H;injection H as <-;reflexivity end. }
change(record_is_cursor s /\ ordered_record_globals(globals s));unfold record_is_cursor;rewrite G5,G6,G7,G8,G9,G10.
pose proof(path_code _ _ C _ _ P11)as Cu.
unfold root_open in X11;inversion X11;subst;
match goal with En:Qz81.entry_call _ _ _ _ _ _|-_=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu open_decl L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>exact(frame_open_record_order st t v Cu H)end.
Qed.
End Qzd08.

Module Qzd09.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz81 Qz31e Qz318 Qz61c Qz36d Qz45c Qz45f.
Open Scope N_scope.
Definition nonlocal_release f (args:list(exp 64)):=
bool_decide(f=strlit "scratch_release") && negb(reads_local_mark args).
Definition depth_unsafe_release(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _ =>nonlocal_release f args ||bool_decide(f=strlit "frame_mem_release" \/ f=strlit "mem_init")
|_=>false end.
Example depth_release_check:
forallb(excluded_entry depth_unsafe_release checked_preparation_members)(functions guestAst)=true /\
excludes_site depth_unsafe_release checked_preparation_members depth_prepare=true /\check_live false depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_release_arg {F}(en s:state 64 F) p args:code en=guest_table ->reached depth_prepare en p s ->
calls_here p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros C At Here;destruct depth_release_check as(Table & Body & _).
pose proof(excluded_reach _ _ Table _ en _ _ C Body At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change((true && negb(reads_local_mark args)) || false=false)in Good;
destruct args as[|x [|y tail]];try discriminate Good;destruct x;try discriminate Good;
match goal with k:varkind|-_=>destruct k end;try discriminate Good;
unfold reads_local_mark in Good;destruct(bool_decide _)eqn:Eq in Good;try discriminate Good;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
End Qzd09.

Module Qzd0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz1 Qz4e Qz8f Qz2ef Qz45c Qz45f Qz3e3 Qz318.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition frame_reset_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _ =>
bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_alloc" \/ f=strlit "frame_mem_release")|_=>false end.
Example no_frame_reset:forallb(excluded_entry frame_reset_site checked_preparation_members)(functions guestAst)=true /\
excludes_site frame_reset_site checked_preparation_members depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition cursor_keys:=map strlit ["frame_mem_ptr";"scratch_ptr"].
Lemma scratch_order_agrees cap g h:(forall k,List.In k cursor_keys ->FLOOKUP h k=FLOOKUP g k) ->
scratch_order cap g ->scratch_order cap h.
Proof. intros Eq (fp & sp & Fp & Sp & O);exists fp,sp;rewrite !Eq by(cbn[cursor_keys List.map List.In];auto);auto. Qed.
Definition before_depth_marks {F}(en:state 64 F) cap lower:=forall st shape tail,
reached depth_prepare en(DecCall mark_key shape(strlit "scratch_mark")[] tail)st ->
lower<clock st ->scratch_order cap(globals st).
Lemma depth_writer_order {F}(en:state 64 F) cap lower p s q u:code en=guest_table ->
before_depth_marks en cap lower ->reached depth_prepare en p s ->enters_arena_writer p s q u ->
global_post(scratch_order cap)lower q u.
Proof.
intros C Prior Site (f & args & ls & sh & In & Here & Enter & ->) r t Run Ok Low Ord.
pose proof(path_code _ _ C _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold all_writer_exits in Ex;rewrite D in Ex;pose proof(writer_exit_sound _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(scratch_order_agrees cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold exception_fields in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k arena_fields)by(right;exact K).
exact(before_exception_sound 8 k _ (All k A) (set_locals ls(dec_clock s)) t tag x Cs Run). }
assert(No:f<>strlit "mem_init" /\ f<>strlit "frame_mem_alloc" /\ f<>strlit "frame_mem_release").
{ destruct no_frame_reset as(Table & Root);pose proof(excluded_reach _ _ Table _ en _ _ C Root Site)as Clean.
clear - Here Clean. destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[frame_reset_site]in Clean;
assert(Bad:~(f=strlit "mem_init" \/ f=strlit "frame_mem_alloc" \/ f=strlit "frame_mem_release"))by
(intro Yes;apply (proj2(bool_decide_spec _))in Yes;congruence);tauto. }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try solve[exfalso;destruct No as(A & B & D0);first[exact(A eq_refl)|exact(B eq_refl)|exact(D0 eq_refl)]].
1,2:apply(scratch_order_agrees cap(globals s));try exact Ord;
intros k [<-|[<-|[]]];refine (routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look (set_locals ls(dec_clock s)) t _ Cs Run);vm_compute;reflexivity.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look)as(n & _ & N & ->).
destruct(scratch_sized_return n (set_locals ls(dec_clock s)) t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
destruct Ord as(fp & sp & Fg & Sg & O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as <-;rewrite Fg in Fp;injection Fp as <-;specialize(Room(proj1 O)).
exists fp,(scratch_base n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ Qz8f.release_lookup Look)as(w & -> & W & ->).
pose proof(reached_release_arg en s p args C Site Here)as ->.
destruct(released_checkpoint depth_prepare en s p _ ls sh w C (proj2(proj2 depth_release_check)) Site Here Enter W)
as(st & shape & tail & Mark & Earlier & Frame & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp & sp & Fg & Sg & O);rewrite Sg in Saved;injection Saved as <-.
destruct(release_result _ _ _ s t sp v Look Run)as(G & _).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)frame_ptr_key=Some(ValWord fp));rewrite Frame;exact Fg|auto].
Qed.
End Qzd0a.

Module Qzd0b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17b Qz5 Qz81 Qze1 Qze3 Qz31b Qz456 Qz458 Qzd0a Qz60f Qz2df Qz36d Qz318 Qz332 Qz459 Qz31e Qz45c.
Open Scope N_scope.
Definition depth_observer(p:prog 64):=match p with
|DecCall _ _ f _ _|Call _ f _=>existsb(fun g=>bool_decide(f=g))(map strlit ["scratch_mark";"compute_jumpdests";"decode_account_from_leaf"])
|_=>false end.
Example depth_observer_excluded:forallb(excluded_entry depth_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_locally_safe:directly_safe depth_prepare.
Proof. intros k [<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Section Within.
Context {F:Type}(en:state 64 F)(cap lower:N).
Hypothesis Code:code en=guest_table.
Hypothesis Prior:before_depth_marks en cap lower.
Lemma depth_post x:reached depth_prepare en(fst x)(snd x) ->directly_safe(fst x) ->global_post(scratch_order cap)lower(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(global_step_post arena_fields(scratch_order cap) _ lower p s (path_code _ _ Code _ _ Site) Safe _).
- intros g h Eq;apply scratch_order_agrees;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Safe)as[Child|Writer].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Child).
+ exact(depth_writer_order en cap lower _ _ _ _ Code Prior Site Writer).
Qed.
Lemma depth_child_post p s q u:reached depth_prepare en p s ->directly_safe p ->child_run p s q u ->global_post(scratch_order cap)lower q u.
Proof.
intros Site Safe Edge;destruct(arena_child_class p s q u Edge(path_code _ _ Code _ _ Site)Safe)as[Child|W].
- exact(depth_post(q,u)(reached_child _ _ _ _ _ _ Site Edge) Child).
- exact(depth_writer_order en cap lower _ _ _ _ Code Prior Site W).
Qed.
Lemma depth_child_order p s q u:reached depth_prepare en p s ->directly_safe p ->
scratch_order cap(globals s) ->child_run p s q u ->lower<=clock u ->scratch_order cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(depth_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as[->| ->];exact I) Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem depth_timed_observer: scratch_order cap(globals en) ->forall p s,reached depth_prepare en p s ->
depth_observer p=true ->lower<=clock s ->scratch_order cap(globals s).
Proof.
intros Init p s Path Mark Low.
assert(Track:(directly_safe p /\(lower<=clock s ->scratch_order cap(globals s))) \/excludes_site depth_observer arena_family p=true).
{ clear Mark Low;induction Path.
- left;split;[exact depth_locally_safe|auto].
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|intro L;apply(depth_child_order _ _ _ _ Path Safe (Range ltac:(pose proof(child_clock_bound _ _ _ _ H);lia)) H L)].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body depth_observer arena_family depth_observer_excluded _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step depth_observer arena_family depth_observer_excluded _ _ _ _ C H Closed). }
destruct Track as[(_ & V)|X];[exact(V Low)|].
pose proof(excluded_reach _ _ depth_observer_excluded p s p s(path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Within.
Theorem depth_reached_order {F}(en s:state 64 F) cap p:code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en p s ->depth_observer p=true ->scratch_order cap(globals s).
Proof.
intros C Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(depth_timed_observer en cap(clock s) C _ Init p s At Seen (N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st) _ st _ Visit eq_refl eq_refl).
pose proof(path_clock_bound _ _ _ _ Visit);lia.
Qed.
End Qzd0b.

Module Qzd0c.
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
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31d.
Import Qz456 Qz31e Qz31c Qz457 Qz63 Qz197 Qz2ef Qz2df.
Import Qz458 Qz332 Qz459.
Import Qz318.
Local Opaque guest_table guestAst evaluate.
Import Qz45b Qz316 Qz314.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:releases_from root start lower.
Lemma pre_release_writer_post p s q u:reached root start p s ->enters_arena_writer p s q u ->
global_post arena_globals (lower-1) q u.
Proof.
intros Site (f & args & ls & sh & In & Here & Enter & ->) r t E Ok Low Arena.
pose proof(path_code _ _ Code _ _ Site) as C;destruct Enter as (vs & A & L & Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f) in X;[|exact In];unfold all_writer_exits in X;rewrite D in X.
pose proof(writer_exit_sound _ false X _ _ _ E) as Exit.
pose proof(evaluate_clock _ _ _ _ E) as TimeAfter;change(clock t<=clock s-1) in TimeAfter.
refine(primitive_resume_arenas f vs body ls sh (dec_clock s)t r In Lookup C (eq_trans(path_base_address _ _ _ _ Site) Base) Arena
(Release p s f args body ls sh Site Here (ex_intro _ vs(conj A(conj L Time))) ltac:(lia) Arena) E _).
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.
Theorem pre_release_arena_post x:reached root start (fst x)(snd x) ->directly_safe(fst x) ->global_post arena_globals (lower-1)(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ Code _ _ Site) as C.
apply(global_step_post arena_fields arena_globals same_arena_globals (lower-1) p s C Normal).
intros q u Edge;destruct(arena_child_class p s q u Edge C Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(pre_release_writer_post _ _ _ _ Site W).
Qed.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower-1<=clock s ->guest_arenas s).
Let Closed p:=excludes_site heap_observer arena_family p=true.
Lemma pre_release_child_post p s q u:reached root start p s ->directly_safe p ->child_run p s q u ->
global_post arena_globals (lower-1) q u.
Proof.
intros Site Pure Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(pre_release_arena_post root start lower Code Base Releases (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(pre_release_writer_post root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma pre_release_child_range p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower-1<=clock u ->guest_arenas u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(pre_release_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.

End Reach.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(excluded_entry observer arena_family)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower-1<=clock s ->guest_arenas s).
Let Closed p:=excludes_site observer arena_family p=true.
Theorem observed_pre_release_range:guest_arenas start ->directly_safe root ->
forall p s,reached root start p s ->observer p=true ->lower-1<=clock s ->guest_arenas s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(arena_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(pre_release_child_range root start lower Code Base Releases _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observer arena_family Excluded _ _ _ _ _ _ C Enter (arena_writer_allowed f W)).
+ right;exact(exclusion_step observer arena_family Excluded _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observer arena_family Excluded p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Observed.








Local Opaque guestAst guest_table evaluate.
End Qzd0c.

Module Qzd0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qze3 Qz5 Qzd0b Qzd0a Qzd09 Qzd0c Qz45b Qz455 Qz81 Qz31e Qze1 Qz31b Qz1e Qz1 Qz18 Qz63 Qz2ef Qz36d Qz45f Qz45c Qz61c Qz318 Qz61d Qz76.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem depth_observed_arenas {F}(start en s:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start depth_prepare en ->guest_arenas en ->
reached depth_prepare en p s ->depth_observer p=true ->guest_arenas s.
Proof.
intros M B Root Init At Seen;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
remember(clock en-clock s)as n eqn:N;revert s p At Seen N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(observed_pre_release_range depth_observer depth_observer_excluded depth_prepare en (clock s+1) C
(eq_trans(path_base_address _ _ _ _ Root) B) _ Init depth_locally_safe p s At Seen ltac:(lia)).
intros q u f args b ls sh Visit Here Enter Later Arena hp fp sp w Ptr Word;split.
- intros ->;refine(source_release_marks start M B q u args b ls sh w (reached_trans _ _ _ _ _ _ Root Visit) _ (N.le_0_l _) Enter Word);destruct q;exact Here.
- split;intros ->.
+ destruct no_frame_reset as(Table & H);pose proof(excluded_reach _ _ Table _ en _ _ C H Visit)as Bad.
clear -Here Bad;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ pose proof(reached_release_arg en u q args C Visit Here) as ->.
refine(lexical_release_order depth_prepare en u q b ls sh w hp fp sp C (proj2(proj2 depth_release_check)) Visit Here Enter Word Ptr _).
intros st shape tail Mark Earlier;refine(IH(clock en-clock st) _ st _ Mark eq_refl eq_refl).
pose proof(path_clock_bound _ _ _ _ Mark);lia.
Qed.
End Qzd0d.

Module Qzd0e.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz60f Qz63.
Import Qz4cb Qz2bc Qz491 Qz48f Qz48e.
Definition dispatch_order {F}(en:state 64 F)(addr:word 64):=forall p s,reached dispatch_body en p s ->
depth_observer p=true ->scratch_order(w2n addr)(globals s) /\ guest_arenas s.
Lemma observe_call p f args:calls_here p f args ->(f=strlit "compute_jumpdests" \/ f=strlit "decode_account_from_leaf") ->
depth_observer p=true.
Proof. intros Here N;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];destruct N as[->| ->];reflexivity. Qed.
Lemma bitmap_order_frames_cell {F}(en:state 64 F)addr initial:mapped en ->dispatch_order en addr ->
forall site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr initial) site(strlit "compute_jumpdests")args.
Proof.
intros Map Ord site args Here s b ls rt r t At Prior Enter Run Flow.
pose proof(path_mapped _ en _ _ Map At)as M.
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock s)) t x (proj1 M) Run). }
destruct(bitmap_call_length s t args b ls rt v M Enter Run)as(len & -> & Len & Fit).
destruct(Ord _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))as[(fp & sp & Fp & Sp & Range) _].
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock s)) t len fp sp v (proj1 M) Len Fit Fp Sp (proj1 Range) Run)
as(bm & _ & _ & Ext & _ & Keep).
unfold tracked_word in *;rewrite Keep;[exact Prior|right;lia].
Qed.
End Qzd0e.

Module Qzd0f.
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
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Definition after_open_site:=Seq preparation prepared.
Import Qz32b Qz8aa Qz89b Qz771 Qz31b Qz8ae Qz5d5 Qz330 Qz18.
Import Parameters.
Theorem preparation_message_region {F}(start s:state 64 F) lower:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists msg,has_word s(strlit "msg")msg /\w2n msg+176<=scratchStart.
Proof.
intros M Base Prior Saved R Time;pose proof(proj1 M)as C.
destruct preparation_origins as(_ & B & D).
destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & A).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl)as(u & Ready & Step).
unfold after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
assert(T:lower<clock x).
{ match goal with R:evaluate(_,set_locals _ (dec_clock x))=(Some(panSem.Return _),?z) |- _=>
pose proof(evaluate_clock _ _ _ _ R)as Clock;change(clock z<=clock x-1)in Clock;change(lower<=clock z)in Time end.
match goal with H:Qz81.entry_call x _ _ _ _ _ |- _=>destruct H as(_ & _ & _ & Tick);lia end. }
destruct(timed_root_message start x m C Open Vmsg)as(proc & Eq & Visit & Ptr & _).
exists m;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|].
apply(process_message_extent start proc m (lower+1) M (paired_earlier_constructors start (lower+1) M Base Prior Saved) ltac:(lia) Visit Ptr).
Qed.
End Qzd0f.

Module Qzd10.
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
Import Qzcef Qz8d7 Qz600 Qz3b1 Qz3ac Qz333 Qz5bf.
Lemma witness_sole_parent {F} mark parent (wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)after_block_read=true ->
mark after_block_read=false ->collect_sites(immediate_mark mark)after_block_read=[] ->code wrapper=guest_table ->
reached after_block_read wrapper q u ->mark q=true ->
exists x,reached after_block_read wrapper parent x /\child_run parent x q u.
Proof.
intros ((D & P) & Only & _) Good Off Empty C At Mark.
destruct(reached_incoming mark _ _ D P after_block_read wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Visit Here)as I.
unfold guest_sites in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map (collect_decl(immediate_mark mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma witness_fresh_destination {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)after_block_read=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)after_block_read=true ->
mark after_block_read=false ->seqmark after_block_read=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qz3ad.writer_family)(functions guestAst)=true) ->
collect_sites(immediate_mark mark)after_block_read=[] ->collect_sites(immediate_mark seqmark)after_block_read=[] ->output_tail_floor_check after_block_read=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached after_block_read wrapper call caller ->
exists dst,has_word caller name dst /\w2n base<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(witness_sole_parent mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(witness_sole_parent seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
destruct(observed_output_floor allocmark after_block_read wrapper en bind (w2n base) Table C FloorCheck (ex_intro _ base (conj Base (conj (N.le_refl _) Limit))) Alloc Mark)as(hp & Pointer & Low & Hi).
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

Theorem hash_buffer_after_witness_entry {F}(wrapper caller:state 64 F)base:
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached after_block_read wrapper account_hash caller ->
exists dst,has_word caller(strlit "h")dst /\w2n base<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
apply(witness_fresh_destination wrapper caller base account_hash hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem decoded_account_after_witness_entry {F}(wrapper caller:state 64 F)base:
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached after_block_read wrapper decode_call caller ->
exists dst,has_word caller(strlit "a")dst /\w2n base<=w2n dst /\w2n dst+56<=w2n heap_limit.
Proof.
apply(witness_fresh_destination wrapper caller base decode_call decode_tail (strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
End Qzd10.

Module Qzd11.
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
Import Qz608 Qzab1 Qz329.
Import Qzab2 Qz698 Qz697 Qz414 Qz416 Qz378 Qz7 Qz491 Qz48e Qz48f Qz473.
Import list.
Import extra.
Import Qzab3 Qzcef Qz4a2 Qz382 Qz173 Qzd4 Qzab4 Qz479.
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

Import Qz4f Qzcf1 Qz3de Qzbcc Qz5d5 Qz330 Qzbce Qzcfc Qz630 Qzab1.
Import Qzd0e Qzd03 Qzaa6 Qz479 Qzab4 Qz4a2 Qz1da Qz23 Qzd0f Qz621 Qz63 Qz4a Qz159 Qz450.
Import SourceSemantics.
Import Qzaa9 Qzaa6 Qzab4 Qz479 Qz17c Qz321 Qzd4 Qz63 Qz473 Qze3 Qzaa2 Qzd06 Qz491 Qz31e Qz2ac.

Import Qzd10 Qz8d7.
Example only_witness_hash:forallb(excluded_entry other_dispatch_hash dispatch_member)(functions guestAst)=true /\excludes_site other_dispatch_hash dispatch_member after_block_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached after_block_read en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_witness_hash) _ _ _ _ C (proj2 only_witness_hash) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Theorem witness_hash_older_cell {F}(start en:state 64 F)base addr p args initial:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_block_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n addr+8<=w2n base ->
w2n sponge_frontier<=w2n addr ->calls_here p(strlit "keccak256")args ->
preserves_invocation after_block_read en (tracked_word addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=word_points_to addr initial).
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(witness_hash_site en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(hash_buffer_after_witness_entry en s base (path_code _ _ (proj1 M) _ _ Root) Hp HiBase At)as(out & Out & Fresh & Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
End Qzd11.

Module Qzd12.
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
Import Qz608 Qzab1 Qz329.
Import Qzab2 Qz698 Qz697 Qz414 Qz416 Qz378 Qz7 Qz491 Qz48e Qz48f Qz473.
Import list.
Import extra.
Import Qzab3 Qzcef Qz4a2 Qz382 Qz173 Qzd4 Qzab4 Qz479.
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

Import Qz4f Qzcf1 Qz3de Qzbcc Qz5d5 Qz330 Qzbce Qzcfc Qz630 Qzab1.
Import Qzd0e Qzd03 Qzaa6 Qz479 Qzab4 Qz4a2 Qz1da Qz23 Qzd0f Qz621 Qz63 Qz4a Qz159 Qz450.
Import SourceSemantics.
Import Qzaa9 Qzaa6 Qzab4 Qz479 Qz17c Qz321 Qzd4 Qz63 Qz473 Qze3 Qzaa2 Qzd06 Qz491 Qz31e Qz2ac.

Import Qz8d7 Qzd10 Qz600 Qz5bf Qz5f7 Qz630.
Theorem witness_decoder_output {F}(start wrapper s:state 64 F) base p args b ls rt:
code start=guest_table ->reached Qz1e.entry_call start after_block_read wrapper ->heap_ptr_at wrapper base ->w2n base<=w2n heap_limit ->reached after_block_read wrapper p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,has_word(set_locals ls(dec_clock s))(strlit "acct_out")dst /\ w2n base<=w2n dst /\ w2n dst+56<=w2n heap_limit.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(reached_trans _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:decode_site p=true) by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl C At Mark)as ->.
destruct(decoded_account_after_witness_entry wrapper s base (path_code _ _ C _ _ Wrapper) Hp Fit Within)as(dst & A & Low & End).
cbn[calls_here]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a"))) with (FLOOKUP(locals s)(strlit "a")) in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|auto].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal (fun opt=>match opt with Some (_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end)) in Lookup.
symmetry;exact Lookup.
Qed.

Theorem witness_decoder_arenas {F}(start wrapper s:state 64 F) base lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start after_block_read wrapper ->heap_ptr_at wrapper base ->w2n base<=w2n heap_limit ->
reached after_block_read wrapper decode_call s ->lower<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp /\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:guest_arenas s).
{ refine(paired_source_arena decode_site start s decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl (reached_trans _ _ _ _ _ _ Wrapper Within) Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(observed_output_floor decode_site after_block_read wrapper s decode_call (w2n base) decoder_call_allocations (path_code _ _ (proj1 M) _ _ Wrapper) ltac:(vm_compute;reflexivity) (ex_intro _ base (conj Hp (conj (N.le_refl _) Fit))) Within eq_refl)as(h & H & L & _).
destruct A as(hp & fp & sp & V & O);destruct V as(Ptr & Fp & Sp).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem witness_decoder_older_cell input ctxt s0 k (en last:state 64 _) base a lower result site args initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n a+8<=w2n base ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->
calls_here site(strlit "decode_account_from_leaf")args ->
preserves_invocation after_block_read en (tracked_word a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
destruct(witness_decoder_output start en u base site args b ls rt (proj1 M) Root Hp Hi Visit Here Enter)as(out & Out & Low & End).
assert(Mat:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mat)as ->.
pose proof(reached_exit_clock _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas start en u base lower M (declaration_base _ _ _ D) U P Root Hp Hi Visit ltac:(lia))as(h & fp & sc & Ptr & Ord & Floor).
assert(Cell:memory t a=memory u a).
{ refine(older_decoder_flow start u t decode_call args b ls rt r a out M (declaration_base _ _ _ D) All Here Enter (installed_root_constants input ctxt s0 k D) Out ltac:(lia) ltac:(pose proof(w2n_lt heap_limit);lia) _ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold tracked_word in *;rewrite Cell;exact Prior.
Qed.
End Qzd12.

Module Qzd13.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Theorem initialized_block_nibble input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->allocated_before_block st nibble_key 64.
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_nibble start _ _ _ M (declaration_base _ _ _ D) E Run).
Qed.
Theorem initialized_system_nibble_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Qzd13.

Module Qzd14.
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
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import SourceSemantics.
Import Qz173 Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qz8e9 Qzab6 Qzaac Qz2ac Qzaa6 Qzaa7 Qz3b7.
Import Qz5d5.

Import Qz8d7 Qzcee Qz8dd Qzd11 Qzd12 Qzd10 Qz8d8 Qz17c.
Lemma witness_key_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached after_block_read en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy dispatch_member (proj1 dispatch_key_arguments)
after_block_read en p s C ltac:(vm_compute;reflexivity) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma witness_nibble_frame {F}(en s:state 64 F) site args b ls rt buf addr:
code en=guest_table ->reached after_block_read en site s ->calls_here site(strlit "key_to_nibbles")args ->
Qz81.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)nibble_key=Some(ValWord buf) ->
w2n buf+64<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here (vs & A & L & Tick) Buf Floor;pose proof(witness_key_args en s site args C At Here)as ->.
change(FLOOKUP(globals s)nibble_buffer=Some(ValWord buf))in Buf.
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key:forallb(Qz17c.entry_ok nibble_key ws_member)(functions guestAst)=true /\keeps_key nibble_key ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst guest_table.
Theorem initialized_witness_word input ctxt s0 k en last base nib a lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n a+8<=w2n base ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->witness_word_sites en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
split.
- intros p f args Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+ exact(witness_hash_older_cell start en base a p args (memory en a) M (declaration_base _ _ _ D) Root Hp Limit Room Sponge Here).
+ exact(witness_decoder_older_cell input ctxt s0 k en last base a lower result p args (memory en a) D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as K.
apply(witness_nibble_frame en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
Theorem initialized_witness_code_row input ctxt s0 k en last base nib owner tab stop lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->code_row_at en owner tab stop ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n owner+48<=w2n base ->w2n tab+88<=w2n base ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n owner ->w2n nib+64<=w2n tab ->
w2n sponge_frontier<=w2n owner ->w2n sponge_frontier<=w2n tab ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->code_row_at last owner tab stop.
Proof.
intros D start Root Row Hp Limit O T Nib NO NT SO ST U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(code_row_through_witness en last owner tab stop result (path_mapped _ _ _ _ M Root) Row);[|exact Run].
intros a Where;apply(initialized_witness_word input ctxt s0 k en last base nib a lower result D Root Hp Limit);try assumption;
destruct Where as[->|(off & B & ->)];rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
Qed.
End Qzd14.

Module Qzd15.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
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
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import SourceSemantics.
Import Qz173 Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qz8e9 Qzab6 Qzaac Qz2ac Qzaa6 Qzaa7 Qz3b7.
Import Qz5d5.

Import Qz8d7 Qzcee Qz8dd Qzd11 Qzd12 Qzd10 Qz8d8 Qz17c.

Local Opaque guestAst guest_table.
Import Qzbfd Qzcbb Qzcbc Qzd14 Qzc54 Qz8eb.
Import Qzad2.
Import Qzd13 Qzce6 Qz8bd Qz8be Qz8e6 Qz6ad Qz8b9.
Theorem checked_target_before_block input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->has_word sys(strlit "target")ptr ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(incoming_target_binding true start sys ptr C Root Ptr)as(site & caller & scope & key & rest & Visit0 & Here & Good & Arg & G).
destruct scope;[discriminate Good|];pose proof(permitted_system_global true key Good)as Member.
assert(Target:FLOOKUP(globals sys)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe (eq_refl:before_cut tail_marker system_body_marker safe_before_init (function_body guestFn_process_checked_system_transaction)=false) Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_target input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(path_code _ _ C _ _ Visit)as Cs;destruct(system_target_frames key Member)as(Stable & _ & Kept & _).
rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From));exact B|exact Fit].
Qed.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Theorem checked_nibble_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->
reached (function_body guestFn_process_checked_system_transaction)sys p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe (eq_refl:before_cut tail_marker system_body_marker safe_before_init (function_body guestFn_process_checked_system_transaction)=false) Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Theorem checked_witness_heap_words input ctxt s0 k sys en t base bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->
reached (function_body guestFn_process_checked_system_transaction)sys after_block_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->block_read_layout en base bs tab ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,heap_ptr_at t stop /\w2n base<=w2n stop<=w2n heap_limit /\block_read_layout t stop bs tab /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Ce.
destruct(checked_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(witness_word_kept en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en t (w2n base) rv Ce eq_refl eq_refl eq_refl (ex_intro _ base(conj Hp(conj(N.le_refl _) Hi))) Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(block_read_layout_larger t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(block_read_owner_frame en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(run_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (after_block_read,en) Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (after_block_read,en) Ce eq_refl _ _ Run).
Qed.
End Qzd15.

Module Qzd16.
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
Import Qz8e6 Qz32a Qz8c7 Qz8e9 Qz8cb.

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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qz8f2.
Import Qzce6 Qzce7 Qz8f3.
Import Qzd15 Qzccc.
Theorem checked_fresh_storage_workspace {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_process_checked_system_transaction) sys ->
exists buf base,heap_ptr_at sys base /\w2n buf+64<=w2n base /\
forall p en,reached (function_body guestFn_process_checked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init (eq_refl:before_cut tail_marker system_body_marker safe_before_init (function_body guestFn_process_checked_system_transaction)=false) Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ Reach)as Cs.
destruct(initialized_tail_storage_key start st M B Reach)as(buf & Buf & Floor).
assert(At:reached initialized_attempt_tail st Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(observed_output_floor fresh_tx_site initialized_attempt_tail st sys Qz8c7.fresh_tx_call (w2n buf+64) fresh_tx_writers_exclusion Cs (proj1(proj2 initialized_tail_checked)) Floor At eq_refl)as(base & Ptr & Older & Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
Theorem checked_target_before_fresh_heap input ctxt s0 k sys key owner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->
has_word sys(strlit "target")key ->heap_ptr_at sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init (eq_refl:before_cut tail_marker system_body_marker safe_before_init (function_body guestFn_process_checked_system_transaction)=false) Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_storage_key_table input ctxt s0 k st D Visit)as(buf & Key & bs & tab & Bs & _ & _ & Gap & Fit & _).
destruct(checked_target_before_block input ctxt s0 k sys key D Root Target)as(b & B & Older).
destruct(checked_fresh_storage_workspace start sys M (declaration_base _ _ _ D) Root)as(h & base & H & Low & Stable).
pose proof(Stable _ _ (reached_root _ _))as Sk.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Safe & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From)),Bs in B;injection B as <-.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Qzd16.

Module Qzd17.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qz8dd Qz895 Qz8e9.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qzbfd Qzcbc.

Import Qz8f3 Qz44f.
Import Qzcbb Qzc01 Qzc05.
Import Qzce1 Qza9f Qzcdd Qzce0.
Lemma fresh_first_rows {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
exists owner hp src frontier, mapped after /\ 88<=w2n owner /\ w2n owner+72<=w2n src /\ w2n src+88<=w2n frontier /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\heap_ptr_at after hp /\
leaf_table_slot after owner 8 src /\live_heap_table after frontier src 20 24 /\
forall later,List.In later (List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,stored_record_table after owner tab stop later /\w2n frontier<=w2n tab /\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(ProofBatch0048.Qza9f.confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(mapped_preserved _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(ordered_row_member _ _ _ _ _ later Member More)as(tab & stop & Gap & Dst & Bound).
destruct(first_mark_keeps_later_row mark after owner hp src frontier tab stop (Build_record_table 8 20 24 32) later "addr" target
Map G H Low ltac:(lia) Gap (conj Bound(proj2 Limit)) Off Src Dst Key Mark)as(_ & Later).
exists tab,stop;auto.
Qed.
Lemma fresh_mark_globals {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(ProofBatch0048.Qza9f.confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
rewrite Gl;exact(f_equal (@globals 64 F) E).
Qed.
Lemma fresh_mark_block_frame {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

pose proof Root as At.
destruct(fresh_record_geometry start sys mid M B At New)as(base & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
rewrite Tx in Ts;injection Ts as <-.
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",mark) (proj1 Map) eq_refl _ _ Mark);reflexivity.
- apply(empty_account_mark_older_words mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
Theorem fresh_two_marks_frame {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
heap_ptr_at sys owner /\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
pose proof Root as At.
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(fresh_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
split;[exact Ptr|intro Floor].
pose proof(fresh_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame (state_frame mark)(state_frame after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(block_prefix_trans sys mid second base FreshKeep F1)).
destruct(fresh_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
apply(block_prefix_trans sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",second)(proj1 Me) eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End Qzd17.

Module Qzd18.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9 Qz44f.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qz8f3 Qzbfd.
Import Qz23 Qz450 Qzce5 Qzc03 Qzcc0 Qzce8 Qzce9.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzce1 Qzce0.
Import Qzd16 Qzce4 Qzd17 Qz8bd.
Theorem checked_invocation_lookup_prefix input ctxt s0 k sys wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->follows_route forward_path (function_body guestFn_process_checked_system_transaction)sys forward_site wrapper ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock wrapper ->
exists st fin rv lookup codefin cv ready (target owner tab ct ce cur:word 64),
reached Qz1e.entry_call start(function_body guestFn_process_checked_system_transaction)sys /\
reached (function_body guestFn_process_checked_system_transaction)sys block_lookup_tail st /\
reached (function_body guestFn_process_checked_system_transaction)sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached (function_body guestFn_process_checked_system_transaction)sys checked_after_code ready /\follows_route checked_after_code_path checked_after_code ready forward_site wrapper /\state_frame ready=state_frame codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
heap_ptr_at st cur /\aligned 3 cur /\w2n cur<=w2n heap_limit /\
has_word sys(strlit "target")target /\ has_word st(strlit "addr")target /\heap_ptr_at sys owner /\clock wrapper<=clock sys /\code_row_at st owner ct ce /\separated_address_row st owner tab cur ct ce /\
(forall h,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(code_row_at fin owner ct ce ->code_row_at lookup owner ct ce) /\
(forall h lim bs bt,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->w2n lim<=w2n h ->block_read_layout fin lim bs bt ->
exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\block_read_layout lookup lim bs bt) /\
forall h,heap_ptr_at fin h ->w2n cur<=w2n h<=w2n heap_limit ->separated_address_row fin owner tab cur ct ce ->exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\separated_address_row lookup owner tab cur ct ce.
Proof.
intros D start AtSys Route U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_invocation_code_entry start sys wrapper (proj1 M) AtSys Route)as(mid & ex & ef & target & ev & mark & after & Root & Path & New & ExFrame & _ & Target & Key & E & Mark & FirstVisit & result & value & Tail & Time & lookup & codefin & cv & Look & Code & CodeKey & (ready & AtReady & ReadyPath & ReadyFrame) & Credit & Slice & Mem & Carry).
assert(FreshAt:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_first_rows start sys mid mark after target M B FreshAt New E Key Mark)as(owner & hp & src & frontier & Map & Low & Before & Sh & Lim & G & Hp & Slot & Live & Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes (List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w & endp & (Field & WriteFit & ks & ns & ord & half & Lay & Head & Empty & _) & Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & rv & z & Ent & Ev & Fr & Loc).
unfold has_word;rewrite Loc;exact Key. }
assert(C:code after=guest_table).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(state_frame mark)=guest_table);rewrite E.
change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ New);exact(path_code _ _ (proj1 M) _ _ Root). }
destruct(second_mark_reached_lookup _ after after result owner w target value (reached_root _ _) C G Field Empty Key' Tail)as(second & done_ & fin & rv & K & Frame & Run & DoneVisit & Rest & FinalFrame).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:heap_ptr_at second hp)by(change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(lexical_clock _ _ _ _ _ Path).
destruct(fresh_two_marks_frame start sys mid mark after second done_ target lower owner hp M B FreshAt New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base & Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr (List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct & ce & Later & Gap & Bound').
assert(Row:stored_record_table done_ owner ct ce cr).
{ apply(live_mark_keeps_later_row second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold table_key_width;lia|cbv[cr record_offset];lia|change(leaf_table_slot(state_frame second)owner 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live|change(stored_record_table(state_frame second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(reached_fresh_tx_records start sys mid M B Fresh New)as(o & h & Tx & Hmid & Align & Size & Ordered).
pose proof(fresh_mark_globals start sys mid mark after target M B FreshAt New E Key Mark)as Globals.
unfold heap_ptr_at in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as <-.
destruct(fresh_tx_site_heap start sys Qz8c7.fresh_tx_call M B eq_refl Fresh)as(base & Ptr & Floor & _).
unfold heap_ptr_at in Ptr,Base;rewrite Ptr in Base;injection Base as <-.
assert(Older:w2n target+27<=w2n base)by(exact(checked_target_before_fresh_heap input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:leaf_table_slot second base 8 src)by(change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:live_heap_table second h src 20 24).
{ change(live_heap_table(state_frame second)h src 20 24);rewrite Frame;change(live_heap_table after h src 20 24).
destruct Live as(ks' & ns' & ord' & half' & pos' & next' & R & N & Count & Positive & Ak & An & Ao & End).
exists ks',ns',ord',half',pos',next';repeat first [exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(second_mark_live_table second done_ base src h target Ms Gs Slot2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Live2 Hs Align ltac:(lia) K ltac:(lia) Run)as(cur & Hcur & Al & Limit & Ts & Slot' & L).
assert(Ls:live_heap_table second frontier src 20 24)by(change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(second_mark_arrays_around_code second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia) Sh Gap Cf Bound' Ls Hs Align ltac:(lia) K ltac:(lia) Run)as(other & Hother & Own).
unfold heap_ptr_at in Hother,Hcur;rewrite Hcur in Hother;injection Hother as <-.
exists done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(inner_exit_after_outer _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+ destruct(returning_local_call second done_ None _ _ Run)as(pc & l & sh & r & z & Ent & Ev & Fr & Loc);unfold has_word;rewrite Loc;exact K.
+ assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,heap_ptr_at fin f ->w2n f<=w2n heap_limit ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))).
assert(Pr:heap_ptr_at result f)by(change(heap_ptr_at(state_frame result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n & Pn & FitsN & Tf & Df & Bf & Keep).
change(memaddrs lookup=memaddrs(state_frame fin) /\be lookup=be(state_frame fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(state_frame fin)a);rewrite <-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
* intro Rf;apply(Carry h base ct ce);[change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))|change(heap_ptr_at(state_frame ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(code_row_at(state_frame result)base ct ce);rewrite FinalFrame;exact Rf].
* split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++ change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root)).
++ change(heap_ptr_at(state_frame result)f);rewrite FinalFrame;exact Hf.
++ change(block_read_layout(state_frame result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))).
assert(Pr:heap_ptr_at result floorp)by(change(heap_ptr_at(state_frame result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr (proj2 Limits))as(next & Hn & OrderedEnd & Tsame & Dom & Byte & Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:separated_address_row result base src cur ct ce)by(change(separated_address_row(state_frame result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(separated_address_frame result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
End Qzd18.

Module Qzd19.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9 Qz44f.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qz8f3 Qzbfd.
Import Qz23 Qz450 Qzce5 Qzc03 Qzcc0 Qzce8 Qzce9.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzce1 Qzce0.
Import Qzcea Qz4ff Qzc01 Qzceb Qzc05 Qzce5 Qzcec Qzcdf.
Import Qzd16 Qzce4 Qzd18 Qz8bd Qzcd0 Qzcd1 Qzce2.
Lemma block_ownership_restrict {F}(s:state 64 F)hp bs tab (old small:word 64->N->Prop):
(forall b n,small b n ->old b n) ->owned_block_read_layout s hp bs tab old ->owned_block_read_layout s hp bs tab small.
Proof.
intros Sub(B & Slot & Low & Gap & Fit & Apart & Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[intros;apply Apart,Sub;assumption|]]]]]].
destruct Rows as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
- left;exists ks,ns,ord,half;repeat(split;[assumption|]);intros b n A;exact(Sep b n (Sub b n A)).
- right;exists ks,ns,ord,half,pos,next;split;[intros b n A;exact(Sep b n (Sub b n A))|repeat(split;[assumption|]);assumption].
Qed.
End Qzd19.

Module Qzd1a.
Import alist.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qzcd1 Qzce3 Qz8c7 Qz31b Qz5d5 Qz8b8.
Import Qzcd7 Qzd19 Qzce4 Qz8bd Qzcd0 Qzce2 Qzce1 Qzd16 Qzc01 Qzc02.
Definition checked_code_guard:=match checked_after_code with Seq p _=>p|_=>Skip end.
Definition checked_alloc:=match checked_after_code with Seq _ p=>p|_=>Skip end.
Definition checked_forward:=match checked_alloc with DecCall _ _ _ _ p=>p|_=>Skip end.
Example forward_site_shape:forward_site=checked_forward.
Proof. vm_compute;reflexivity. Qed.
Lemma falling_code_guard {F}(s t:state 64 F):evaluate(checked_code_guard,s)=(None,t) ->t=s.
Proof.
change checked_code_guard with (If(Cmp asm.Equal(RField 1(Var Local(strlit "code")))(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 70)))Skip:prog 64).
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];[destruct(FLOOKUP _ _);[destruct(_ && _)%bool|];discriminate|congruence].
Qed.
End Qzd1a.

Module Qzd1b.
Import alist.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qzcd1 Qzce2 Qzce3 Qz8c7 Qz31b Qz5d5 Qz8b8.
Definition history_ancestor_call:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[panLang.Const(n2w 1)].
Definition after_ancestor:=match after_history with Seq _ (Seq _ (Seq _ q))=>q|_=>Skip end.


Lemma skip_excluded_system_prefix {F}(s sys:state 64 F)p q:
Seq p q<>sysbody ->excludes_site system_body_marker outside_system p=true ->mapped s ->reached(Seq p q)s sysbody sys ->
exists mid,evaluate(p,s)=(None,mid) /\reached q mid sysbody sys /\reached(Seq p q)s q mid.
Proof.
intros Diff No M R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[congruence|].
inversion E;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (proj1 M) No Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[exact Rest|eapply reached_child;[constructor|exact E]]].
Qed.
End Qzd1b.

Module Qzd1c.
Import alist.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qzcd1 Qzce2 Qzce3 Qz8c7 Qz31b Qz5d5 Qz8b8.
Import Qz1c2 Qz1c7 Qz383 Qz1c Qz71f Qzf Qz10 Qzc.








Lemma transaction_trace_clock {F}(s t:state 64 F)ds js:block_transactions s t ds js ->clock t<=clock s.
Proof.
intro Trace;induction Trace;[lia|].
match goal with H:evaluate(tx_iteration,dec_clock s)=(None,u) |- _=>pose proof(evaluate_clock _ _ _ _ H)as C end.
cbn[dec_clock set_clock clock]in C;lia.
Qed.
End Qzd1c.

Module Qzd1d.
Import alist.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qzcd1 Qzce2 Qzce3 Qz8c7 Qz31b Qz5d5 Qz8b8.

Import Qzce3 Qzce2 Qzd1b Qzd1c Qz1c2 Qz3b8 Qz31b Qz5d5.
Definition withdrawal_stmt:prog 64:=panLang.Call(Some(None,None))(strlit "process_withdrawals")[Var Local(strlit "pl")].
Definition request_stmt:prog 64:=panLang.Call(Some(None,None))(strlit "process_general_purpose_requests")[].
Definition balance_index_write:=match tx_loop_tail with Seq p _=>p|_=>Skip end.
Definition after_request_stmt:=match tx_loop_tail with Seq _ (Seq _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>Skip end.
Definition request_site:=Seq request_stmt after_request_stmt.
Definition withdrawal_tables {F}(start:state 64 F)lower:=forall s t,
reached Qz1e.entry_call start withdrawal_stmt s ->evaluate(withdrawal_stmt,s)=(None,t) ->
lower<=clock t ->system_table_state s ->system_table_state t.




Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
End Qzd1d.

Module Qzd1e.
Import alist.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qzcd1 Qzce2 Qzce3 Qz8c7 Qz31b Qz5d5 Qz8b8.
Import Qzce4 Qz8bd Qzd1a Qzd1b.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qzd1d Qz63.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Definition request_loop:=match Qze7.declaration_named(strlit "i")request_body with
|Some(Dec _ _ _ (Seq p _))=>p|_=>Skip end.
Section RequestPath.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=Qz1e.entry_call.




Hypothesis M:mapped start.










End RequestPath.
End Qzd1e.

Module Qzd1f.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qz1c3 Qzc77.
Import Qzcb0 Qzcb9 Qz51 Qz50 Qz4a Qz74 Qzcc0 Qzd4 Qz184 Qzd1e.
Definition output_fields {F}(s:state 64 F) bo limit (fields:list(N*word 64)):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=limit /\allocated_through limit(globals s) /\
forall off v,List.In(off,v)fields ->off+8<=88 /\leaf_table_slot s bo off v.
Lemma output_fields_same {F}(s t:state 64 F)bo limit fields:
globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->output_fields s bo limit fields ->output_fields t bo limit fields.
Proof.
intros G W D (B & Gap & Floor & Fields);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros off v V;destruct(Fields _ _ V)as(Sz & Dom & Val);split;[exact Sz|split;[now rewrite D|unfold gas_cell;rewrite W;exact Val]].
Qed.
Lemma output_factory_fields {F} k(s t:state 64 F)args pc ls sh ret bo limit fields:
mapped s ->output_fields s bo limit fields ->Qz81.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->output_fields t bo limit fields.
Proof.
intros M(Bo & Gap & Floor & Fields) Ent Run.
destruct(block_factory_frame k s t args pc ls sh ret limit (prior_words limit(memory s)) M Ent Floor ltac:(auto) ltac:(intros a L;reflexivity) Run)as(New & W).
split;[rewrite(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Ent Run)by auto;exact Bo|split;[exact Gap|split;[exact New|]]].
intros off v V;destruct(Fields _ _ V)as(Sz & Dom & Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold gas_cell;rewrite W;[exact Val|destruct Floor as(h & Ptr & Lo & Hi);rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia].
Qed.
Lemma output_fields_store_scalar {F}(s t:state 64 F)bo limit fields off e v:
output_fields s bo limit fields ->eval s e=Some(ValWord v) ->off<88 ->
(forall k x,List.In(k,x)fields ->k<>off) ->
evaluate(Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->
output_fields t bo limit fields /\leaf_table_slot t bo off v.
Proof.
intros(Bo & Gap & Floor & Fields) V Bound Away Run;pose proof Floor as(h & Ptr & Lo & Hi).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ _ Bo) V Run)as(Dom & At & W).
destruct(store_keeps_bindings _ _ _ _ Run)as(_ & G);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[|split;[rewrite D;exact Dom|exact At]].
split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz & Dk & Val);split;[exact Sz|split;[now rewrite D|]].
unfold gas_cell;rewrite W;[exact Val|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);apply(Away k x X);lia].
Qed.
Lemma output_fields_store_above {F}(s t:state 64 F)bo limit fields off e:
mapped s ->output_fields s bo limit fields ->off<88 ->(forall k x,List.In(k,x)fields ->k<off) ->
evaluate(Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->output_fields t bo limit fields.
Proof.
intros M(Bo & Gap & Floor & Fields) Bound Above Run;pose proof Floor as(h & Ptr & Lo & Hi).
destruct(store_keeps_bindings _ _ _ _ Run)as(_ & G);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz & Dk & Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dk|]].
unfold gas_cell;rewrite(store_above s t (gas_addr(strlit "bo")off) e (bo+n2w off)%w (w2n bo+off) M (gas_address_eval _ _ _ _ Bo));[exact Val| |exact Run|].
all:rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);pose proof(Above k x X);lia.
Qed.
End Qzd1f.

Module Qzd20.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qz1c3 Qzc77.
Import Qz150 Qz8c Qzef Qzd1f Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Lemma output_binding_on_system_path {F} k key args q (s sys:state 64 F):
mapped s ->outside_system(block_factory_name k)=true ->
let p:=DecCall key One(block_factory_name k)args q in reached p s sysbody sys ->
exists pc ls sh value fin,let mid:=set_var key(ValWord value)(set_locals(locals s)fin) in
Qz81.entry_call s(block_factory_name k)args pc ls sh /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) /\
reached p s q mid /\reached q mid sysbody sys.
Proof.
intros M Allowed p R;unfold p in *;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & u & Edge & Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) H Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Rest)as Bad;discriminate Bad.
- match goal with H:shape_of ?v=One |- _=>destruct(shaped_one v H)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Rest]]].
Qed.
Definition output_pair_site key off (q:prog 64):=Seq(Store(gas_addr(strlit "bo")off)(Var Local key))q.
Lemma output_factory_pair {F}k key args off q(s sys:state 64 F)bo limit fields:
mapped s ->outside_system(block_factory_name k)=true ->off<88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
output_fields s bo limit fields ->
let body:=DecCall key One(block_factory_name k)args(output_pair_site key off q) in reached body s sysbody sys ->
exists mid value,reached body s q mid /\reached q mid sysbody sys /\output_fields mid bo limit fields /\leaf_table_slot mid bo off value.
Proof.
intros M Allow Bound Apart L body R.
destruct(output_binding_on_system_path k key args (output_pair_site key off q) s sys M Allow R)as(pc & ls & sh & value & fin & Ent & Call & At & Rest).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo limit fields)by(exact(output_factory_fields k s fin args pc ls sh (ValWord value) bo limit fields M L Ent Call)).
destruct(skip_excluded_system_prefix st sys (Store(gas_addr(strlit "bo")off)(Var Local key)) q ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M At) Rest)as(mid & StoreRun & Next & Visit).
destruct(output_fields_store_scalar st mid bo limit fields off (Var Local key) value Ls ltac:(apply bind_same) Bound Apart StoreRun)as(Kept & Slot).
exists mid,value;split;[eapply reached_trans;[exact At|exact Visit]|auto].
Qed.
Definition before_request_array:=match output_tail with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ q)))))=>q|_=>Skip end.
Lemma prepare_request_allocation {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo (w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists q,reached output_tail s before_request_array q /\reached before_request_array q sysbody sys /\output_fields q bo(w2n bo+88)[(64,n2w 0)].
Proof.
intros M Init R.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia) ltac:(intros j v [E|[]];apply (f_equal fst) in E;cbn in E;lia) Init R)as(a & _ & A & Ar & La & _).
destruct(output_factory_pair BlockAllocate (strlit "rcs") _ 32 _ a sys bo _ [(64,n2w 0)] (path_mapped _ _ _ _ M A) eq_refl ltac:(lia) ltac:(intros j v [E|[]];apply (f_equal fst) in E;cbn in E;lia) La Ar)as(b & _ & B & Br & Lb & _).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(64,n2w 0)] (path_mapped _ _ _ _ M AB) eq_refl ltac:(lia) ltac:(intros j v [E|[]];apply (f_equal fst) in E;cbn in E;lia) Lb Br)as(c & _ & C & Cr & Lc & _).
exists c;split;[eapply reached_trans;[exact AB|exact C]|auto].
Qed.
End Qzd20.

Module Qzd21.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qzcb8 Qzd1f Qzcb9 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Definition req_args: list(exp 64):=[Panop Mul[Const(n2w 8);Const(n2w 16)]].
Definition after_request_publish:=match before_request_array with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Local Abbreviation req_fields a:=[(56,a);(64,n2w 0)].
Lemma publish_request_array {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached before_request_array s sysbody sys ->
exists u arr,reached before_request_array s after_request_publish u /\reached after_request_publish u sysbody sys /\
w2n bo+88<=w2n arr /\output_fields u bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R;destruct(output_binding_on_system_path BlockAllocate (strlit "reqs") req_args (output_pair_site(strlit "reqs")56 after_request_publish) s sys M eq_refl R)as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockAllocate s fin req_args pc ls sh (ValWord value) bo _ _ M L Ent Run)as Kept.
destruct Ent as(vs & Args & Look & NZ);change(Some[ValWord(n2w 128)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M) in Look;change(block_factory_name BlockAllocate)with(strlit "alloc")in Look;rewrite alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en fin (n2w 128) (ValWord value)(proj1 M) eq_refl Run)as(hp & H & Grow & Hi & Eq & _ & G)end;injection Eq as <-.
assert(End:w2n bo+88<=w2n value /\w2n value<=w2n heap_limit).
{ destruct L as(_ & _ & (base & Ptr & Bound) & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord value))in H;rewrite H in Ptr;injection Ptr as <-;exact Bound. }
set(next:=heap_next value(n2w 128))in *;specialize(Grow(proj2 End));change(w2n value+128<=w2n next)in Grow.
set(st:=set_var(strlit "reqs")(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n value+128)[(64,n2w 0)]).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists next;split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord next));rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(skip_excluded_system_prefix st sys (Store(gas_addr(strlit "bo")56)(Var Local(strlit "reqs"))) after_request_publish ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M At) Rest)as(u & Write & Next & Visit).
destruct(output_fields_store_scalar st u bo _ _ 56 (Var Local(strlit "reqs")) value Ls ltac:(apply bind_same) ltac:(lia) ltac:(intros j x [E|[]];apply (f_equal fst) in E;cbn in E;lia) Write)as((Bo & Bound & Floor & Fields) & New).
exists u,value;split;[eapply reached_trans;[exact At|exact Visit]|split;[exact Next|split;[exact(proj1 End)|]]].
split;[exact Bo|split;[exact Bound|split;[exact Floor|]]];intros j x [Pair|Old];[injection Pair as <- <-;split;[lia|exact New]|exact(Fields j x Old)].
Qed.
Lemma request_array_reaches_builder {F}(s sys:state 64 F)bo arr:
mapped s ->output_fields s bo(w2n arr+128)(req_fields arr) ->reached after_request_publish s sysbody sys ->
exists t,reached after_request_publish s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\output_fields t bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R.
set(tail:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(output_factory_pair BlockList (strlit "rls") _ 72 tail s sys bo _ (req_fields arr) M eq_refl ltac:(lia) ltac:(intros j x [E|[E|[]]];apply (f_equal fst) in E;cbn in E;lia) L R)as(u & _ & A & Rest & Lu & _).
destruct(skip_excluded_system_prefix u sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx"))) bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M A) Rest)as(t & StoreRun & Next & Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(output_fields_store_above u t bo _ _ 80 _ (path_mapped _ _ _ _ M A) Lu ltac:(lia) ltac:(intros j x [E|[E|[]]];apply (f_equal fst) in E;cbn in E;lia) StoreRun).
Qed.
End Qzd21.

Module Qzd22.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qzcb3.
Import Qzae5 Qz1c6 Qzcb8 Qz1c3 Qzd1f.
Definition outside_block_execution f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example builder_spine_checked:forallb(excluded_entry(before_call "bal_init")outside_block_execution)(functions guestAst)=true /\
checked_spine(before_call "bal_init")outside_block_execution output_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma same_builder_initialization {F}(s a b:state 64 F):code s=guest_table ->
reached output_tail s bal_initialization_site a ->reached output_tail s bal_initialization_site b ->a=b.
Proof. intros C A B;exact(spine_site_unique _ _ (proj1 builder_spine_checked) output_tail s a b bal_initialization_site (proj2 builder_spine_checked) C eq_refl A B). Qed.
End Qzd22.

Module Qzd23.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qz3b8 Qzc72.
Import Qz6a3 Qz6aa Qzcaf Qzcb0 Qzcb7 Qzcac Qz1c2 Qzc60 Qz63 Qzc76 Qzc75 Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Import Qzcb8 Qzd1f.
Lemma returning_bal_fields {F}(s t:state 64 F)bo limit fields:
mapped s ->guest_arenas s ->output_fields s bo limit fields ->evaluate(bal_call,s)=(None,t) ->output_fields t bo limit fields.
Proof.
intros M (hp & fp & sp & P & O) (Bo & Low & (floor & Ptr & End & Hi) & Fields) Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(builder_initialization en mid hp rv M (proj1 P)(proj1 O) Hi (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)as(buf & stop & Stop & Al & Lo & _ & Space & _ & _ & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,en) (proj1 M) _ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
intros off v V;destruct(Fields off v V)as(Sz & Dom & Word);split;[exact Sz|split;[change(memaddrs mid (bo+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom|]].
change(memory mid(bo+n2w off)%w=panSem.Word v);rewrite Mem;[exact Word|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qzd23.

Module Qzd24.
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
Import Qz791 Qz16d Qz9e.
Import Qz794 Qz790 Qz78f.
Import Qz1f0 Qzd4 Qz7ca Qzbf0.
Import GasLimit.
End Qzd24.

Module Qzd25.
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
Import Qz7e3 Qz791 Qz840 Qz83f.
Import Qz988 Qz989 Qz815 Qz2ac.
Import lemmas.
Lemma withdrawal_pointer_store {F}(s t:state 64 F)pl payload off n out:
has_word s(strlit "pl")pl ->has_word s(strlit "p")payload ->has_word s(strlit "o_wd")off ->
has_word s(strlit "nwd")n ->w2n pl+136<dimword 64 ->
evaluate(after_fixed_count,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 48)%w=panSem.Word(payload+off)%w.
Proof.
intros P Buf Off Count Fit Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & Write & Next).
assert(V:eval s(Op Add[loc "p";loc "o_wd"])=Some(ValWord(payload+off)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Buf,Off;change(Some(ValWord(payload+(off+n2w 0))%w)=Some(ValWord(payload+off)%w));now rewrite(proj1 WORD_ADD_0)).
destruct(stored_word s u _ _ _ _ (increment_eval _ _ _ _ P)V Write)as(_ & Word & _).
pose proof(proj1(store_keeps_bindings _ _ _ _ Write))as L.
assert(Keep:payload_suffix_frame 56 (match after_fixed_count with Seq _ q=>q|_=>panLang.Skip end)).
{ repeat first[apply payload_suffix_store;[lia|first[apply payload_scalar_op|apply payload_scalar_withdrawals]|]|apply payload_suffix_return]. }
assert(Pu:has_word u(strlit "pl")pl)by(unfold has_word;rewrite L;exact P).
assert(Nu:has_word u(strlit "nwd")n)by(unfold has_word;rewrite L;exact Count).
destruct(Keep F u t pl n out Pu Nu Fit Next)as(_ & _ & Frame);rewrite Frame;[exact Word|left;rewrite frame_slot_offset by lia;lia].
Qed.
Theorem decoded_withdrawal_span {F}(s t:state 64 F)pl payload len bal wd out:
code s=guest_table ->has_word s(strlit "pl")pl ->has_word s(strlit "p")payload ->has_word s(strlit "len")len ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->
w2n payload+w2n len<dimword 64 ->w2n pl+136<dimword 64 ->
evaluate(payload_nwd_call,s)=(Some(panSem.Return out),t) ->
exists rows count,memory t(pl+n2w 48)%w=panSem.Word rows /\memory t(pl+n2w 56)%w=panSem.Word count /\
w2n payload<=w2n rows /\w2n rows+44*w2n count<=w2n payload+w2n len.
Proof.
intros C P Buf L B W Ord Room Fit Run.
destruct(payload_withdrawal_result s t pl len bal wd out C P L B W Fit Run)as(_ & _ & Cnt & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Next & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as <-.
rewrite C in Look;destruct(payload_withdrawal_lookup _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(fixed_list_count_answer st z (bal-wd)%w 44 val C eq_refl eq_refl ltac:(lia) Call)as Ans end.
subst val;lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(K:forall k x,k<>strlit "nwd" ->has_word s k x ->has_word b k x)by(intros k x Ne H;unfold b;apply bind_other;[congruence|exact H]).
exists (payload+wd)%w,(n2w(w2n(bal-wd)%w/44));split.
- exact(withdrawal_pointer_store b last pl payload wd (n2w(w2n(bal-wd)%w/44)) out (K (strlit "pl") _ ltac:(discriminate) P)(K (strlit "p") _ ltac:(discriminate) Buf)(K (strlit "o_wd") _ ltac:(discriminate) W) ltac:(unfold b;apply bind_same) Fit Next).
- split;[exact Cnt|];rewrite word_sub_w2n by(apply WORD_LS;lia).
rewrite w2n_n2w,N.mod_small by(pose proof(N.div_le_upper_bound (w2n bal-w2n wd)44 (w2n bal-w2n wd)ltac:(lia)ltac:(lia));lia).
assert(Sum:w2n(payload+wd)%w=w2n payload+w2n wd)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia).
rewrite Sum;pose proof(N.mul_div_le (w2n bal-w2n wd)44 ltac:(lia));lia.
Qed.
End Qzd25.

Module Qzd26.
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
Import Qzd25.
Definition withdrawal_slice (mem:word 64->word_lab 64)(pl base len:word 64):=exists rows count,
mem(pl+n2w 48)%w=panSem.Word rows /\mem(pl+n2w 56)%w=panSem.Word count /\w2n base<=w2n rows /\w2n rows+44*w2n count<=w2n base+w2n len.
Theorem split_withdrawal_slice {F}(s t:state 64 F) pl hp base lo wd bal len out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n pl+136<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
w2n base+w2n len<dimword 64 ->evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
withdrawal_slice(memory t)pl base len.
Proof.
intros M H Hi Room P Base Lo W B L O1 O2 Cap NoWrap E.
destruct(payload_split_result s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia) E)
as(arr & n & b & last & Small & Sizes & Where & (top & Top & Space) & Tx & Local & Mb & Frame & Run & Mem & Gl).
assert(Fit:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
assert(Pl:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr) by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(payload_transaction_fields b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia) Sizes Run)
as(u & Ptr & Count & Lens & Untouched & LocU & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w) by(intros k w Ne;unfold has_word;rewrite LocU,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End) as C1;pose proof(evaluate_code_invariant _ _ _ _ Run) as C2.
assert(C:code u=guest_table) by(rewrite <-C1,C2;exact(proj1 Mb)).
unfold withdrawal_slice;rewrite <-Mem;apply(decoded_withdrawal_span u last pl base len bal wd out C).
all:first[exact(Inherit (strlit "pl") pl ltac:(discriminate) P)|exact(Inherit (strlit "p") base ltac:(discriminate) Base)|exact(Inherit (strlit "len") len ltac:(discriminate) L)|exact(Inherit (strlit "o_bal") bal ltac:(discriminate) B)|exact(Inherit (strlit "o_wd") wd ltac:(discriminate) W)|assumption].
Qed.
End Qzd26.

Module Qzd27.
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
Import Qz98c Qz98d Qz98e Qzd26.
Lemma checked_tail_withdrawals {F}(start s t:state 64 F) hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached Qz1e.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->withdrawal_slice(memory t)pl base len.
Proof.
intros Ms M Site H Hi Room P Base X Lo W B L A C D Cap NoWrap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
apply(split_withdrawal_slice z t pl hp base lo wd bal len out (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Room (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C D Cap NoWrap Run).
Qed.
Definition withdrawal_stage_result keys(p:prog 64):=forall F(start s t:state 64 F) hp scratch pl base len out,
mapped start ->mapped s ->reached Qz1e.entry_call start p s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "len")len ->
w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->offset_locals_ready s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->withdrawal_slice(memory t)pl base len.
Lemma offset_withdrawal_result:withdrawal_stage_result payload_offset_names payload_offset_stage.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
set(v:=payload_word s);pose proof(ready_offset s payload_offset_names Vars) as Ready.
destruct(reached_payload_offsets start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
refine(checked_tail_withdrawals start u t hp pl base (v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold heap_ptr_at;rewrite Gl;exact H) Hi Room (T _ _ P)(T _ _ Base) _ _ _ _ (T _ _ L) A B (conj C D) Cap NoWrap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma declare_withdrawal_offset keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
withdrawal_stage_result(key::keys)p ->withdrawal_stage_result keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & V & Tail & ->);destruct(op_returns_word _ _ _ _ V) as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s) in *.
assert(R:reached Qz1e.entry_call start p b) by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:offset_locals_ready b(key::keys)).
{ intros nm [<-|K];[exists w;apply bind_same|];destruct(decide(key=nm)) as[->|Ne];[exists w;apply bind_same|].
destruct(Vars nm K) as(old & W);exists old;apply bind_other;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Room Sc Fit
(bind_other _ _ _ _ _ Npl P)(bind_other _ _ _ _ _ Np Base)(bind_other _ _ _ _ _ Nlen L) Cap NoWrap New Tail).
Qed.
Theorem withdrawal_offset_decls:withdrawal_stage_result [] payload_offset_decls.
Proof.
do 4 (apply declare_withdrawal_offset;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
apply(offset_withdrawal_result F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap);[|exact E].
intros k K;apply Vars;cbn [payload_offset_names List.In] in *;tauto.
Qed.

Import Qz98c.
Import Qz98d Qz175.

Lemma withdrawal_setup_store a e p:withdrawal_stage_result [] p ->withdrawal_stage_result [](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap _ E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run);destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached Qz1e.entry_call start p u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms (mapped_preserved _ _ _ _ Put M) R ltac:(unfold heap_ptr_at;rewrite Gl;exact H)
Hi Room ltac:(rewrite Gl;exact Sc) Fit (T _ _ P)(T _ _ Base)(T _ _ L) Cap NoWrap ltac:(intros k Bad;contradiction) Run).
Qed.
Lemma installed_withdrawal_setup:withdrawal_stage_result [] payload_record_setup.
Proof. apply withdrawal_setup_store,withdrawal_setup_store,withdrawal_offset_decls. Qed.
Theorem installed_withdrawal_slice {F}(start s t:state 64 F) hp scratch base len out:
mapped start ->mapped s ->reached Qz1e.entry_call start payload_body s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->
evaluate(payload_body,s)=(Some(panSem.Return out),t) ->withdrawal_slice(memory t)hp base len.
Proof.
intros Ms M Site H Hi Sc Fit P L Cap NoWrap E.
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
apply(installed_withdrawal_setup F start b last top scratch hp base len out Ms (mapped_preserved _ _ _ _ Call M) Rb);
[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact L]|exact Cap|exact NoWrap|intros k Bad;contradiction|exact Run].
Qed.
End Qzd27.

Module Qzd28.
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
Import GasLimit.
Import Qz990 Qzd24 Qz7aa Qz7b1 Qz7b3 Qz1f0 Qzd4.
Import Qzd27 Qzd26.
Theorem binding_withdrawal_slice {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz1e.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->w2n raw+w2n n<dimword 64 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
withdrawal_slice(memory t)pl raw n.
Proof.
intros M Site Si H Sc Low Room Hi Cap NoWrap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(installed_withdrawal_slice start entry z pl scratch raw n val M Ms Visit H Hi Sc ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap NoWrap Call)as Slice.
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
assert(Ru:reached Qz1e.entry_call start input_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:has_word u(strlit "si")si) by(unfold has_word;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sz).
assert(Hu:heap_ptr_at u hp) by(unfold heap_ptr_at;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout)) as PlRoom.
assert(Keep:forall off,off+8<=136 ->memory last(pl+n2w off)%w=memory z(pl+n2w off)%w).
{ intros off In;set(cell:=(pl+n2w off)%w);assert(Acell:w2n cell=w2n pl+off)by(unfold cell;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
change(memory last cell=memory z cell);transitivity(memory u cell);[|exact(Rest cell ltac:(intro Eq;apply(f_equal w2n)in Eq;lia))].
apply(input_fields_frame F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
destruct Slice as(rows & count & X & Y & Span);exists rows,count;change(memory last(pl+n2w 48)%w=panSem.Word rows /\memory last(pl+n2w 56)%w=panSem.Word count /\w2n raw<=w2n rows /\w2n rows+44*w2n count<=w2n raw+w2n n).
rewrite !Keep by lia;auto.
Qed.
End Qzd28.

Module Qzd29.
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
Import Qz64 Qz7a2.
Import Qz7c7 Qz1f1 Qz1f0 Qz8c Qz4c Qz50.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qz7c9 Qz23 Qza Qz278.
Import Qz7ca Qz7c8 Qz1f7 Qz7e1 Qz7e2 Qz844 Qz51 Qz4f.
Import Qz845 Qzbef Qz79b Qze0 Qz788 Qz8c Qz2e9 Qz79d Qz9e Qz7c6 Qze1 Qzf7 Qz2ac.
Local Opaque guestAst evaluate_decls.

Import Qzd28 Qzd26.
Definition allocated_withdrawal_slice (mem:word 64->word_lab 64) (pl:word 64):=exists rows count,
mem(pl+n2w 48)%w=panSem.Word rows /\mem(pl+n2w 56)%w=panSem.Word count /\
sourceBase<=w2n rows /\w2n rows+44*w2n count<=w2n pl.
Theorem request_withdrawal_slice input start final base scratch:
mapped start ->request_decoder_view input start final base scratch ->sourceBase<=w2n base<=w2n heap_limit ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in allocated_withdrawal_slice(memory final)(heap_next si(n2w 96)).
Proof.
intros M (s & t & len & ret & Site & Run & Last & Np & Len & Si & Sc & Hp & Room & Away & Sep & Cap & Bytes) BaseLo si.
set(np:=(base+n2w 18)%w) in *;set(pl:=heap_next si(n2w 96)) in *;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap |- *.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site Run) as(v0 & t0 & V0 & R0 & E0 & Mem0).
destruct(op_returns_word _ _ _ _ V0) as(lo & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R0 E0) as(v1 & t1 & V1 & R1 & E1 & Mem1);destruct(op_returns_word _ _ _ _ V1) as(vh & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 E1) as(v2 & t2 & V2 & R2 & E2 & Mem2);destruct(op_returns_word _ _ _ _ V2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(C:mapped b) by exact(path_mapped _ _ _ _ M R2).
assert(L:has_word b(strlit "o_pl")lo) by(unfold b;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(V:has_word b(strlit "o_vh")vh) by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(Q:has_word b(strlit "nlen")len) by(unfold b;repeat(apply bind_other;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64) by(pose proof(w2n_lt pl);lia).
destruct(checked_request_frame start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply bind_same) Q E2)
as(c & Rc & Ec & Lc & Gc & A & B & D & Keep).
destruct(checked_prefix_path _ _ _ _ payload_after_offset_check _ _ _ _ _ R2 E2) as(after & last & Path & _ & _ & _).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & _).
destruct(checked_request_payload b pre scratch lo vh rq len np si (proj1 C) Sc L V ltac:(apply bind_same) Q ltac:(lia) Room Cut) as(-> & Sl).
assert(Len44:44<=w2n len) by(change(w2n(n2w 44:word 64)) with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw) by(unfold np,raw;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w) in *.
assert(Args:extra.OPT_MMAP(eval c)payload_args=Some[ValWord raw;ValWord n]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:has_word b(strlit "np")np) by(unfold b;repeat(apply bind_other;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44) by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44) by(rewrite <-Plus;apply frame_slot_offset;pose proof(w2n_lt si);lia).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc;change(has_word b(strlit "si")si);unfold b;repeat(apply bind_other;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite Gc;exact Sc).
assert(Hc:heap_ptr_at c pl) by(unfold heap_ptr_at;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32) by(change(w2n pl<=2952790016) in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
destruct(binding_withdrawal_slice start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia) Sep Cap Size ltac:(pose proof(w2n_lt pl);lia) Args Ec)as(rows & count & Ptr & Num & Low & End).
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in BaseLo;change(dimword 64)with 18446744073709551616;lia. }
exists rows,count;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);repeat split;try assumption;lia.
Qed.
Import Qzba5 Qz63 Qz450.
Theorem installed_withdrawal_inputs input ctxt s0 k s t base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->heap_ptr_at s base ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in allocated_withdrawal_slice(memory t)(heap_next si(n2w 96)).
Proof.
intros D At Run H;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run)as(b & scratch & Hb & Bytes).
unfold heap_ptr_at in H,Hb;rewrite H in Hb;injection Hb as <-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(installed_input_arenas (set_clock k s0)s M (declaration_base _ _ _ D) At)as(hp & fp & sp & (Hp & _) & Low & High & _).
rewrite H in Hp;injection Hp as <-.
exact(request_withdrawal_slice input (set_clock k s0)t base scratch M (proj2(decoded_request_view input (set_clock k s0)t base scratch M Bytes))(conj Low High)).
Qed.
End Qzd29.

Module Qzd2a.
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
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qzbac Qz8e8 Qz17c Qz1c6.
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb.
Import Qzd29.
Lemma withdrawal_slice_transfer m1 m2 pl:
allocated_withdrawal_slice m1 pl ->(forall off,off=48 \/off=56 ->m2(pl+n2w off)%w=m1(pl+n2w off)%w) ->allocated_withdrawal_slice m2 pl.
Proof. intros(rows & count & Ptr & Num & Limits)Frame;exists rows,count;rewrite !Frame by auto;auto. Qed.
Import Qzbe8 Qz625.
Definition digit_workspace_before {F}(start:state 64 F)(si:word 64) :=
forall ws,heap_ptr_at(startup_mpt_state start)ws ->w2n ws+640<=w2n si.
Theorem setup_withdrawal_workspace input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,digit_workspace_before start si /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_withdrawal_slice(memory b)pl /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qz450.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split.
{ intros ws Hw;destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)as(w & Hd & _ & lim & Hlim & Fits).
unfold heap_ptr_at in Hw,Hd;rewrite Hw in Hd;injection Hd as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(installed_withdrawal_inputs input ctxt s0 k d c base D At Dec Hp)as Slice;apply(withdrawal_slice_transfer (memory c)(memory b)pl Slice).
intros off [->| ->];rewrite MemB;apply Saved;rewrite frame_slot_offset by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+ destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.

Qed.
End Qzd2a.

Module Qzd2b.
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
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz320 Qze0 Qz41a Qz63 Qz76.

Import Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6 Qz3ab.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.
Import Qz173 Qz8f Qz7 Qz8c Qzbf4 Qz883 Qzbf7 Qz600 Qz5bf Qz8df Qzbf8 Qz876 Qz88f Qzbc6 Qz88e.
Example state_init_checks_floor:output_tail_floor_check(function_body guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_record_after_floor {F}(s t:state 64 F)low rv:
mapped s ->allocated_through low(globals s) ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return rv),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs.
Proof.
intros M Floor Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t rv (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
destruct(observed_output_floor block_allocation_mark root s u block_creation low (proj2 block_record_floor_checks) (proj1 M) state_init_checks_floor Floor At eq_refl)as(bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last rv eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return rv),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|exact Before].
Qed.
Theorem setup_block_above_floor {F}(s u:state 64 F)high:
mapped s ->allocated_through high(globals s) ->reached code_database_tail s initialized_attempt_tail u ->
exists bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\high<=w2n bs.
Proof.
intros M Floor Path;rewrite state_setup_shape in Path.
destruct(setup_suffix (panLang.Call(Some(None,None))(strlit "state_init")state_setup_args) after_state_setup s initialized_attempt_tail u eq_refl (proj1 M) eq_refl Path eq_refl)as(z & Init & Rest).
pose proof(setup_tail_state z u (proj1(mapped_preserved _ _ _ _ Init M))Rest)as <-.
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(initialized_record_after_floor (set_locals ls(dec_clock s))mid high val M Floor Call).
Qed.
End Qzd2b.

Module Qzd2c.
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
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qzbac Qz8e8 Qz17c Qz1c6.
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb.
Import Qzbe9 Qzbed Qzbec Qzbf6 Qzbf7 Qzbf8 Qz88f Qz6ad Qz881.
Import Qzd29 Qzd2a Qzd2b.
Theorem initialized_setup_withdrawal_workspace input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
exists si pl (fin bs:word 64),digit_workspace_before start si /\has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\allocated_through(w2n fin)(globals u) /\allocated_withdrawal_slice(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_withdrawal_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(withdrawal_slice_transfer (memory b)(memory u)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
End Qzd2c.

Module Qzd2d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qzc46 Qzbbf Qzc48 Qzc49 Qz6ad Qzc47.
Import Qzd2a Qz927 Qzd29 Qzd2c.
Theorem initialized_header_inputs input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr si pl key bs arr n,digit_workspace_before start si /\reached Qz1e.entry_call start header_binding h /\
reached header_binding h (function_body guestFn_process_unchecked_system_transaction) sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_withdrawal_slice(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold has_word in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(system_scan_validates_header_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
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
End Qzd2d.

Module Qzd2e.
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
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz9e9 Qz957 Qz9e8 Qz8f3 Qz2ac Qz23 Qz1e Qz3ab Qz450 Qz924 Qz966.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz9f0 Qz890 Qz8f Qz2d8 Qz173.
Import Qz9f5 Qz9f3 Qz9e7 Qz9b1 Qz9b5 Qz978 Qz1c Qz64.
Local Opaque guestAst guest_table evaluate.
Import Qza1f Qza1e Qz5d5 Qz9f6.

Import Qzb61 Qzb63 Qzb65 Qzaff Qzb53 Qzb5b Qz9f2 Qz954 Qzb55 Qz9e8.
Import Qz9f7 Qzb54 Qz389 Qzb62 Qzb9a Qzb66.
Definition exact_pair (first second:word 64) : DescriptorPairCheck :=
{| accept_pair := fun _ p n => p=first /\ n=second |}.
Definition remembered_pair {F}(s:state 64 F)(slot first second:word 64):=
memory s slot=Word first /\memory s(slot+n2w 8)%w=Word second.
Lemma remember_as_descriptor {F}(s:state 64 F)slot h first second:
remembered_pair s slot first second <->
@tracked_indexed_descriptor_values (exact_pair first second) F s slot h 1.
Proof.
split.
- intros (P & N) j J;assert(j=0)by lia;subst j;exists first,second.
change(memory s(slot+n2w 0)%w=Word first /\memory s(slot+n2w 8)%w=Word second /\first=first /\second=second).
rewrite(proj1 WORD_ADD_0);auto.
- intros V;destruct(V 0 ltac:(lia))as(p & n & P & N & -> & ->).
change(memory s(slot+n2w 0)%w=Word first)in P;rewrite(proj1 WORD_ADD_0)in P;exact(conj P N).
Qed.
Lemma index_encoder_keeps_pair {F}(row st:state 64 F)key i slot first second:
code row=guest_table ->has_word row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n slot ->w2n slot+16<=dimword 64 ->remembered_pair row slot first second ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->remembered_pair st slot first second.
Proof.
intros C Ix Key Low Room (P & N) (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord key;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")key) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z key i val C D0 W ltac:(pose proof(w2n_lt slot);lia) Run)as(width & Limit & _ & G & Mem).
split.
- change(memory z slot=Word first);rewrite Mem by(right;lia);exact P.
- change(memory z(slot+n2w 8)%w=Word second);rewrite Mem by(right;rewrite frame_slot_offset by lia;lia);exact N.
Qed.
Theorem index_row_keeps_pair input ctxt s0 k hdr lower row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start trie_row row ->table_and_tree row hdr h ->indexed_root_fields row h ->
has_word row(strlit "slice_arr")arr ->has_word row(strlit "n")(n2w n) ->has_word row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->
w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->remembered_pair row slot first second ->
evaluate(trie_row,row)=(None,t) ->lower<=clock t ->remembered_pair t slot first second.
Proof.
intros D start Seen (Graph & Tr & Hr) Fields Ar Count Ix LT Bound Low Room Values Key Safe Before Fits W Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
pose proof(block_table_at_row_setter input ctxt s0 k row st hdr (n2w i) D Seen Ix Tr Path)as T.
pose proof(indexed_setter_hash_order input ctxt s0 k row st (n2w i) D Seen Ix Path)as Order.
destruct(paths_at_set_call start row st h (n2w i) M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:Qz81.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz1e.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path (path_code _ _(proj1 M)_ _ Seen) Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:has_word st(strlit "slice_arr")arr)by(unfold has_word;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:has_word st(strlit "i")(n2w i))by(unfold has_word;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key (n2w i)n (path_code _ _(proj1 M)_ _ Seen) Ix Key Safe Room Values
(join_indexed_root_fields row h Graph Fields) Path)as(Fst & Vst & Gl).
destruct(after_startup_index_hash_order start row trie_row M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Wst:remembered_pair st slot first second)by(apply(index_encoder_keeps_pair row st key (n2w i) slot first second (path_code _ _(proj1 M)_ _ Seen) Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(indexed_setter_value st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
pose proof(tracked_positive_descriptor_setter (pair_check:=exact_pair first second) start lower M Base)as Effect.
destruct(Effect (set_locals ls(dec_clock st)) mid h hdr slot 1 ptr len v Visit Hin (join_indexed_root_fields st h Owned Fst) Ptr Len Good
(proj1(remember_as_descriptor st slot h first second)Wst) ltac:(lia) Low Ord Order T Call Time)as(_ & After).
exact(proj2(remember_as_descriptor mid slot h first second)After).
Qed.
End Qzd2e.

Module Qzd2f.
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
Import Qz2ef Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qzae2 Qz908 Qzae3 Qzae6 Qz957 Qz630 Qz8f6 Qz8ea Qz362 Qz8f5.
Import Qzb15.
Import Qzaea Qzb19 Qz8b8.
Import Qzb1b Qzaf5.
Definition after_request_encoding:=match after_withdrawal_trie with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem request_encoding_prefix {F}(s t:state 64 F) (hdr:word 64) ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->evaluate(after_withdrawal_trie,s)=(Some(panSem.Return ret),t) ->
exists base top n u last,reached after_withdrawal_trie s after_request_encoding u /\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5 /\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
heap_ptr_at u top /\w2n hdr<=w2n base /\w2n base+80<=w2n top<=w2n heap_limit /\request_prefix u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Proof.
intros M (base & Hp & Low & Limit) E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(framed_request_array en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros a B;apply Older;lia.
Qed.
End Qzd2f.

Module Qzd30.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.

Import Parameters.
Import Qzb3a Qzb50 Qzb39 Qzb4f Qzb24 Qzb11 Qz9d5 Qz41a Qz9b9 Qz2b5 ProtectedGlobal Qz9d9 Qz8fb Qzb0e Qz2ac Qz63 Qz8f3 Qz5f7 Qz5d5 Qz9d4 Qz81.
Import Qzb52 Qz9d1 Qz6e3.
Definition encoding_prefix_frame {F}(s t:state 64 F) (hdr:word 64):=
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Theorem indexed_fill_prefix_frame {F}(s t:state 64 F)h hp hdr live kinds node ret:
mapped s ->guest_arenas s ->split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->
has_word s(strlit "node")node ->w2n hdr<=w2n h ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Lay Run.
destruct(indexed_walk_start s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)
as(fr & head & post & next & At & Loop & Stack & Frames & Grow & PH & DH & AH & Older & Exit).
pose proof(returning_indexed_encoding_loop head post h next hdr fr [fr] live kinds
(path_mapped _ _ _ _ M At) AH Stack PH DH Frames Low (reached_fill_sponge s head _ (proj1 M) At Lay) Loop)as Keep.
intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_ & _ & _ & _ & _ & _ & Room & _);lia.
Qed.
Theorem node_rlp_prefix_frame {F}root(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start(function_body guestFn_node_rlp)s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low (Runtime & Arena) At Pool Typed In Nd E.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
pose proof Pool as(_ & _ & _ & Hp & _);destruct(Runtime s hp At Hp)as(Cap & Lay).
destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- intros a _ _;rewrite Mem;reflexivity.
- assert(K:encoding_prefix_frame en z hdr).
{ apply(indexed_fill_prefix_frame en z h hp hdr live kinds node rv (path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
intros a A B;rewrite Mem,K by assumption;rewrite Same;reflexivity.
Qed.
End Qzd30.

Module Qzd31.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import list.
Import Qzb09 Qz8f3 Qz159 Qz4d Qz8f.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].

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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qz8f3 Qz41a Qz698 Qze0 ProtectedGlobal Qz2b5 Qz1c4 Qz8f.
Definition header_keccak_args:list(exp 64):=[header_load(strlit "pl")64;header_load(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).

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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb1c Qz41a Qz8f3 Qz159.
Import Qzd30 Qzc4f Qzb0a.
Theorem header_request_hash_prefix {F}(s t:state 64 F) base hp n dst hdr:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->w2n sponge_frontier<=w2n hdr ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\encoding_prefix_frame s t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Active E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Before:w2n sponge_frontier<=w2n base)by lia.
Ltac param st := unfold st,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(request_hash_frame entry z base hp n dst hdr rv M SG H Cap ltac:(param entry) ltac:(param entry) ltac:(param entry)
Small Before Room ltac:(lia) Floor Fit Prefix Run)as(G & W).
split;[exact G|intros a A B;apply W;split;assumption].
Qed.
Theorem header_final_keccak_prefix {F}(s t:state 64 F) hdr dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
encoding_prefix_frame s t hdr.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Low Fit E.
destruct(returning_sequence (discard "keccak256" header_keccak_args) _ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(header_load(strlit "pl")72)=Some(ValWord n)).
{ destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(header_load(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(header_load(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(scalar_load_word s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
intros a Above Before;change(memory u a=memory s a);eapply(keccak_preserves_low_cell s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n a (proj1 M) St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
Theorem header_hash_suffix_prefix {F}(s t:state 64 F) base hp n rh bh hdr ret:
mapped s ->sha_globals s sha_state_address sha_pad_address ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->w2n sponge_frontier<=w2n hdr ->
evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->
encoding_prefix_frame s t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Active E.
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak _ _ _ eq_refl E)as(u & Hash & End).
destruct(header_request_hash_prefix s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Active Hash)as(G & Tu).
pose proof(discard_call_locals _ _ _ _ Hash)as L.
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite L;exact B).
assert(LayoutU:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
pose proof(header_final_keccak_prefix u t hdr bh ret (mapped_preserved _ _ _ _ Hash M) LayoutU Bu Blow Bfit End)as K.
intros a A Bound;rewrite(K a A Bound);apply Tu;assumption.
Qed.
End Qzd31.

Module Qzd32.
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
Import Qz9f7 Qza20 Qza1e Qz5d5.

Import Qzb1e Qz450 Qz23 Qz159 Qze0 Qzb54 Qzb5c Qzb5e Qzb55 Qzb5b Qzaff Qzb24 Qzae1 Qz955 Qz973 Qz2.
Import Qzd2e Qzb61 Qzb66 Qzb9a.
Theorem index_loop_keeps_pair input ctxt s0 k head t hdr mark lower arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start index_loop head ->table_and_tree head hdr mark ->indexed_root_fields head mark ->
has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->indexed_descriptor_values head arr mark n ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->(0<n ->descriptor_order start hdr arr) ->w2n hdr<=w2n mark ->
remembered_pair head slot first second ->w2n slot+16<=w2n mark ->descriptor_order start hdr slot ->
evaluate(index_loop,head)=(None,t) ->lower<=clock t ->remembered_pair t slot first second.
Proof.
intros D start Prior Saved Site Inv Typed0 Arr Count V Bound Room Order Low Initial SlotFit SlotOrder Loop End.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(internal_updates_closed start mark hdr lower M(declaration_base _ _ _ D)Low Prior Saved)as Writes.
pose proof(descriptor_rows_via_setter input ctxt s0 k hdr lower D (positive_descriptor_setter start lower M (declaration_base _ _ _ D)))as RowResult.
assert(All:forall fuel s,clock s=fuel ->reached index_loop head index_loop s ->table_and_tree s hdr mark ->
indexed_root_fields s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->indexed_descriptor_values s arr mark n ->
remembered_pair s slot first second ->evaluate(index_loop,s)=(None,t) ->remembered_pair t slot first second).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values Pair E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Pair].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(trie_row,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(byte_flow_sound trie_row eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:has_word s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult (dec_clock s) u mark arr n (w2n ix) Row Tree Typed A N Iw Lt Bound Low Room Values (descriptor_after_row_key input ctxt s0 k (dec_clock s) hdr arr D M (declaration_base _ _ _ D) Row (proj1(proj2 Tree)) (Order ltac:(lia))) B ltac:(lia))as(Tu & Vu).
destruct(descriptor_after_row_key input ctxt s0 k (dec_clock s) hdr arr D M (declaration_base _ _ _ D) Row (proj1(proj2 Tree)) (Order ltac:(lia)))as(key & K & Safe).
destruct(descriptor_after_row_key input ctxt s0 k (dec_clock s) hdr slot D M (declaration_base _ _ _ D) Row (proj1(proj2 Tree)) SlotOrder)as(key' & K' & Safe');rewrite K in K';injection K' as <-.
pose proof(index_row_keeps_pair input ctxt s0 k hdr lower (dec_clock s) u mark arr n (w2n ix) key slot first second D Row Tree Typed A N Iw Lt Bound Low Room Values K Safe Safe' SlotFit Pair B ltac:(lia))as PairU.
destruct Tree as(Graph & Tab & Hm);pose proof(timed_index_row_return input ctxt s0 k (dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia) u eq_refl (reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) TreeU Tu);try assumption.
+ unfold has_word;rewrite(framed_sound (strlit "slice_arr") trie_row eq_refl _ _ _ B Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "n") trie_row eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _) Inv Typed0 Arr Count V Initial Loop).
Qed.
End Qzd32.

Module Qzd33.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz425 Qz4a Qz3ab Qz934 Qz927.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Opaque guestAst guest_table evaluate.
Import Qz2ef Qz159 Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0 Qz7ab.
Import Qz173 Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.

Import Qzb51 Qzb24 Qzb11 Qz63 Qz9d5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Opaque guestAst guest_table evaluate.
Definition allocate_root_digest:=match node_hash_uncached with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Import Qzd30 Qzb52 Qz9d1 Qz6e3.
Theorem publish_digest_prefix_frame {F}(s t:state 64 F)hdr node dst len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
encoding_prefix_frame s t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Node Dst Len Low Base Fit E.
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

intros a S H;change(memory v a=memory s a);rewrite Away by(intro Eq;subst a;lia).
exact(keccak_preserves_low_cell s u (RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h")) _ _ dst len a C St Pad Dst Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Fit Hash).
Qed.

Theorem allocate_digest_prefix_frame {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Hp Bound Node Pair Low Base E.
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
pose proof(publish_digest_prefix_frame en fin hdr node hp len ret (eq_trans Cz C) Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt heap_limit);lia) Tail)as K.
intros addr Lo Top;change(memory fin addr=memory s addr);rewrite (K addr Lo Top);change(memory z addr=memory s addr);rewrite Mem;reflexivity.
Qed.

Theorem uncached_digest_prefix_frame {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start node_hash_uncached s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
sponge_block_table s hdr ->evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(node_rlp_prefix_frame root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
destruct(typed_node_rlp_table root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite frame_slot_offset;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(allocate_digest_prefix_frame after last hdr node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite (K addr Lo Top);apply First;assumption.
Qed.
End Qzd33.

Module Qzd34.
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
Import Qz96f Qz9b1 Qz9b9 Qz6e3.
Import Qz9d6 Qz9d7 Qz890 Qz4f6 Qz8f Qz9d3 Qz173 Qz968 Qz282.

Import Qz7ab Qzb52 Qz9cd Qz9cf Qzb24 Qz930 Qz9d2.
Import Qzd33 Qzd30 Qzb53.
Theorem node_hash_prefix_frame {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start(function_body guestFn_node_hash)s ->split_path_pool s h hp live kinds ->
indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(encoding_prefix_frame en last hdr);apply(uncached_digest_prefix_frame root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;intros a _ _;reflexivity.
Qed.
Definition digest_output_frame {F}(s t:state 64 F)(hdr dst:word 64):=
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->
(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Theorem nonempty_root_output_frame {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start nonempty_root_hash s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "root")node ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:encoding_prefix_frame en z hdr).
{ exact(node_hash_prefix_frame root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(returning_sequence copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(encoding_return u last (panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:has_word after(strlit "out")dst)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(path_code _ _(proj1 M)_ _ Site)as C.
pose proof(Qz414.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.


Theorem index_root_output_frame {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start(function_body guestFn_mpt_root)s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At (hp & root & live & kinds & Pool & Data & Cell & Valid) H O Fit T E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G & Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Stored & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:has_word en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(take_false _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(nonempty_root_output_frame origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit T Run).
Qed.


Theorem index_tail_output_frame {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start index_root_tail s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit T E.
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
pose proof(index_root_output_frame origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit T Call)as Tmid.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ t ret eq_refl Rest)as(released & Release & End).
destruct(release_mark_effect (set_locals(locals s)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released t (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End Qzd34.

Module Qzd35.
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
Import Qz2ef Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d5 Qz9d6 Qz9d8.
Import Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.


Import Qzb54 Qzb53 Qzb52 Qz5f7 Qz9d4 Qz5d5 Qz630.
Import Qzd2e Qzd32 Qzd34 Qzd30 Qzb55 Qzb5c Qzb1e Qzb61 Qzb9b Qzb9c Qzb9a.
Theorem indexed_builder_keeps_separate_pair input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
indexed_descriptor_call s initial arr n ->(0<n ->descriptor_order start hdr arr) ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n initial ->remembered_pair s slot first second ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->has_word s(strlit "out")dst ->
(w2n slot+16<=w2n dst \/w2n dst+32<=w2n slot) ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->remembered_pair t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair (mark & Hp & Low & Fit) Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(reached_indexed_empty_layout start u M B (reached_trans _ _ _ _ _ _ At Init))as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Tu:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(index_loop,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(byte_flow_sound index_loop eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:table_and_tree head hdr mark).
{ split;[exact(empty_index_path_graph u mark Owned)|split;[exact Tu|unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(function_body guestFn_build_mpt_indexed)s index_loop head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached Qz1e.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(initialized_index_loop_closed input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph & Tpost & Handle).
assert(O:has_word head(strlit "out")dst)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word head(strlit "mark")mark)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word head(strlit "i")(n2w 0))by(injection Read as <-;unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key [<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(Hi & Arr0 & N0 & Bound & Size & V0).
unfold heap_ptr_at in Hi;rewrite Hp in Hi;injection Hi as <-.
assert(Call:indexed_descriptor_call s mark arr n)by(unfold indexed_descriptor_call;auto 8).
destruct(matched_descriptor_entry s head mark arr n Call Keys Old)as(Ah & Nh & Vh).
assert(Phead:remembered_pair head slot first second).
{ destruct Pair as(P1 & P2);split;rewrite Old;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia));lia. }
pose proof(index_loop_keeps_pair input ctxt s0 k head post hdr mark lower arr n slot first second D Prior Saved Head Inv
(empty_index_root_fields head mark Owned) Ah Nh Vh Bound Size Order Low Phead ltac:(lia) SlotOrder Loop Clk)as Ppost.
pose proof(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved s mark arr n At Call Order)as Fill.
assert(TabMark:sponge_block_table post mark)by(apply(sponge_block_table_frame post post hdr mark Tpost Low);auto).
assert(EndFrame:digest_output_frame post final mark dst).
{ apply(index_tail_output_frame index_root_tail post post final mark mark dst mark ret (path_mapped _ _ _ _ M Post) (N.le_refl _) (timed_typed_root_runtime start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (join_indexed_root_fields post mark Graph (Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk)) Handle);try assumption.
- unfold has_word;rewrite(framed_sound (strlit "out") index_loop eq_refl head post None Loop Logic.I);exact O.
- unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mark. }
change(remembered_pair final slot first second);destruct Ppost as(P1 & P2);split;rewrite EndFrame;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia));lia.
Qed.
Theorem indexed_builder_keeps_pair input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
indexed_descriptor_call s initial arr n ->(0<n ->descriptor_order start hdr arr) ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair s slot first second ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->remembered_pair t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair Alloc Tab Out Dest Fit E Time.
destruct Alloc as(mark & Hp & Low & Cap).
destruct Call as(Initial & Rest);unfold heap_ptr_at in Initial,Hp;rewrite Hp in Initial;injection Initial as <-.
eapply(indexed_builder_keeps_separate_pair input ctxt s0 k s t hdr dst lower ret mark arr n slot first second D At Prior Saved);
try eassumption;try lia.
- exact(conj Hp Rest).
- exists mark;auto.
Qed.
End Qzd35.

Module Qzd36.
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
Import Qz2ef Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qz9d7 Qzae2 Qz908 Qzae3 Qzae6 Qz957 Qz630 Qz8f6 Qz8ea Qz362 Qz8f5.
Import Qz8b8.
Import Qzb1e Qzb5e Qzb55 Qzb5c Qzb5b.
Import Qzd35 Qzd2e Qzb9b.
Theorem transaction_trie_keeps_pair input ctxt s0 k pre last hdr dst wd arr (n:N) mark ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->has_word pre(strlit "wr")wd ->
heap_ptr_at pre mark ->eval pre(header_load(strlit "pl")32)=Some(ValWord arr) ->eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->descriptor_order start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values pre arr mark n ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair pre slot first second ->lower<=clock last ->exists b,reached indexed_transactions pre after_header_trie b /\
evaluate(after_header_trie,b)=(Some(panSem.Return ret),last) /\has_word b(strlit "wr")wd /\allocated_through(w2n hdr)(globals b) /\locals b=locals pre /\sponge_block_table b hdr /\remembered_pair b slot first second.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
rewrite index_transactions_call in Run.
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args) after_header_trie pre last ret eq_refl Run)as(b & Call & Tail).
assert(Next:reached indexed_transactions pre after_header_trie b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:has_word b(strlit "wr")wd)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(indexed_call_heap_floor pre b header_trie_args (w2n hdr) C Floor Call)|]]]].
split;[exact(discard_call_locals _ _ _ _ Call)|].
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:indexed_descriptor_call entry mark arr n).
{ split;[exact Hp|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(typed_returning_indexed_builder_table input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved (validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order) Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(indexed_builder_keeps_pair input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qzd36.

Module Qzd37.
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
Import Qz2ef Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qz9d7 Qzae2 Qz908 Qzae3 Qzae6 Qz957 Qz630 Qz8f6 Qz8ea Qz362 Qz8f5.
Import Qz4f Qz67.
Import Qz1c5 Qzae7.
Import Qzae8 Qzae9.
Import Qzaea Qzb18 Qzb15 Qz8b8.
Import Qzb1e Qzb55 Qzb5c Qzb5d.
Import Qzd2e Qzd35.
Theorem withdrawals_trie_keeps_pair input ctxt s0 k s t hdr wd (n:N) ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair s slot first second ->evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\remembered_pair u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved SlotOrder Front FitSlot Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_withdrawal_descriptor_frame s t hdr wd n ret (path_mapped _ _ _ _ M At) Floor W Count CountBound E)
as(base & top & b & last & Hit & Phase & Arr & Nn & Wb & Hp & Before & Range & Limit & Prefix & Old & Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")args) after_withdrawal_trie b last ret eq_refl Phase)as(u & Call & Tail).
assert(Next:reached after_header_trie s after_withdrawal_trie u) by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(reached_exit_clock _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:allocated_through(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(indexed_call_heap_floor b u args (w2n hdr)(proj1 Mb) Credit Call)|]]].
specialize(Table Tab).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")wd)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:indexed_descriptor_call entry top base n).
{ split;[exact Hp|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(withdrawal_descriptor_values b base top n Prefix);[destruct Tab as(bs & tab & _ & _ & L & Lo & Hi & _);lia|exact Limit]. }
assert(Pb:remembered_pair b slot first second).
{ destruct Pair as(P1 & P2);split;rewrite Old;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia));lia. }
eapply(indexed_builder_keeps_pair input ctxt s0 k entry mid hdr wd lower rv top base n slot first second D Enter Prior Saved Fields (fun _=>or_introl Before) SlotOrder Front FitSlot Pb Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End Qzd37.

Module Qzd38.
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
Import Qz2ef Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qz9d7 Qzae2 Qz908 Qzae3 Qzae6 Qz957 Qz630 Qz8f6 Qz8ea Qz362 Qz8f5.
Import Qz4f Qz67.
Import Qz1c5 Qzae7.
Import Qzae8 Qzae9.
Import Qzaea Qzb18 Qzb15 Qz8b8.
Import Qzb1e Qzb55 Qzb5c Qzb5d.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry ->indexed_descriptor_call entry mark arr n ->(0<n ->descriptor_order start hdr arr) ->matched_builder_result entry hdr lower.
Import Qzb9f Qzb18 Qzb9c.
Import Qzd37 Qzd2e Qzb1e.
Theorem returning_withdrawals_pair input ctxt s0 k s t hdr wd ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair s slot first second ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\remembered_pair u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved SlotOrder Front Size Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(header_withdrawal_builder_state s t hdr wd ret Ms Floor W E)as(base & top & count & b & last & Hit & Phase & Read & Arr & Nn & Wb & Hp & Range & Limit & _).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")args) after_withdrawal_trie b last ret eq_refl Phase)as(u & Call & Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Args:has_word entry(strlit "slice_arr")base /\has_word entry(strlit "n")count).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(returning_indexed_builder_count entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(withdrawals_trie_keeps_pair input ctxt s0 k s t hdr wd (w2n count) ret lower slot first second D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End Qzd38.

Module Qzd39.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz450 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzd36 Qzd2e Qze0 Qzd4 Qz1 Qzd29 Qzd37 Qzd38.
Theorem returning_header_trie_pairs input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->remembered_pair en slot first second ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->
descriptor_order start hdr slot ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre b last,reached payload_header_body en indexed_transactions pre /\reached indexed_transactions pre after_withdrawal_trie b /\evaluate(after_withdrawal_trie,b)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals b) /\remembered_pair b slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V (Row0 & Num0) SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(payload_header_scratch_layout start en M(declaration_base _ _ _ D)Site)as Layout.
destruct(payload_copy_older_words en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p & z & At & Tail & Key & Row & Mem1).
pose proof(header_copy_heap_floor en p (w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(older_words_at_indexed_transactions p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T & Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(transaction_digest_at_reached_call en fin pre hdr ret Me Hp Cap Run To)as(dst & Dest & Low & Fit).
destruct(withdrawal_digest_at_reached_transaction_trie en fin pre hdr ret Me Hp Cap Run To)as(wd & W & L & B).
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(header_trie_payload_slot en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
destruct(returning_trie_descriptor_loads pre last pl arr n ret Pl A N End)as(ReadA & ReadN).
destruct Credit as(mark & HpM & Grow);assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(V j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len ltac:(lia) Range)Nz))). }
pose proof(reached_return_time _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
assert(Pair:remembered_pair pre slot first second).
{ split;rewrite Keep;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia));lia. }
destruct(transaction_trie_keeps_pair input ctxt s0 k pre last hdr dst wd arr n mark ret lower slot first second D Here End ltac:(exists mark;auto) T Dest Low Fit W HpM ReadA ReadN (fun H=>proj2(Ord H)) Bound ltac:(lia) Vpre Prior Saved SlotOrder SlotLo SlotHi Pair ltac:(lia))
as(b & Path & Rest & Out & CreditB & Loc & Tab & PairB).
pose proof(reached_trans _ _ _ _ _ _ Here Path)as Hb.
destruct(returning_withdrawals_pair input ctxt s0 k b last hdr wd ret lower slot first second D Hb CreditB Out L ltac:(pose proof(w2n_lt heap_limit);lia) Tab Prior Saved SlotOrder SlotLo SlotHi PairB Rest ltac:(lia))
as(u & last' & More & Finish & Fl & Pu).
exists pre,u,last';split;[exact To|split;[exact(reached_trans _ _ _ _ _ _ Path More)|auto]].
Qed.
End Qzd39.

Module Qzd3a.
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
Import Qzae4.
Import Qzb01 Qzae6.
Import Qz957 Qz5d5 Qz1c4 Qzb00 Qzb19 Qzb15 Qzb1c Qzc4c Qzc4d Qzc4e Qzc50 Qzc51 Qzae5 Qz320 Qz8b8 Qz9b9 Qze0.
Import Qzb1e Qzb5b Qzd2e Qzd2f Qzd31 Qzd29 Qzd2a Qzd39.
Theorem returning_header_pair input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->remembered_pair en slot first second ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->
descriptor_order start hdr slot ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
remembered_pair fin slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(returning_header_trie_pairs input ctxt s0 k en fin hdr si pl arr n ret lower slot first second D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time)
as(pre & b & lastb & To & Hit & Phase & Fb & After).
pose proof(reached_trans _ _ _ _ _ _ To Hit)as PB.
pose proof(reached_trans _ _ _ _ _ _ Site PB)as Bs.
destruct(request_encoding_prefix b lastb hdr ret (path_mapped _ _ _ _ M Bs) Fb Phase)
as(base & hp & m & u & lastu & HitU & U & SmallN & Reqs & Hu & LowBase & Space & Prefix & _ & Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _ Hit HitU)as PU.
pose proof(header_hash_caller_slots pre u (path_mapped _ _ _ _ Me To) PU)as Slots.
destruct(late_digest_at_transaction_trie true en fin pre hdr ret Me Hp Cap Run To)as(rh & R & RL & RF).
destruct(late_digest_at_transaction_trie false en fin pre hdr ret Me Hp Cap Run To)as(bh & BH & BL & BF).
assert(Ru:has_word u(strlit "rh")rh)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact R).
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact BH).
pose proof(header_hash_suffix_prefix u lastu base hp m rh bh hdr ret (path_mapped _ _ _ _ M Us)
(request_hash_sha_globals start u M (declaration_base _ _ _ D) Us)(request_hash_keccak_layout start u M (declaration_base _ _ _ D) Us)
Hu (proj2 Space) Reqs Ru Bu SmallN LowBase (proj1 Space) RL ltac:(pose proof(w2n_lt heap_limit);lia) BL ltac:(pose proof(w2n_lt heap_limit);lia) Prefix ltac:(lia) U)as Out.
destruct header_hash_spine as(Closed & Spine & _).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed payload_header_body Spine en u after_request_encoding (proj1 Me) (reached_trans _ _ _ _ _ _ To PU) eq_refl)as Path.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold memory_globals in Data;injection Data as Mem G.
destruct After as(P & N);split;rewrite Mem,Out,Keep;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia));lia.
Qed.
End Qzd3a.

Module Qzd3b.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qzc46 Qzbbf Qzc48 Qz6ad Qzc47.
Import Qzd2a Qz927 Qzd29 Qzd2c.
Import Qz56 Qz8f2 Qzc0b Qz3b8 Qz4fa Qzfc Qz2e9 Qzc49.
Definition header_scan_route:=[seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second].
Definition header_bind_mark (p:prog 64):=match p with DecCall key _ name _ _=>bool_decide(key=strlit "hdr" /\name=strlit "payload_header")|_=>false end.
Example header_scan_checked:
unique_route header_scan_route header_bind_mark initialized_attempt_tail header_binding /\
spine_check header_scan_route header_bind_mark header_bind_mark initialized_attempt_tail=true /\
Qz55.read_only no_reads (before_mark header_bind_mark initialized_attempt_tail)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_header_block_tables input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->
exists bs hp,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\heap_ptr_at h hp /\
w2n(block_key_address bs)+64<=w2n hp /\initial_block_tables h bs.
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct header_scan_checked as(U & Check & Read).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(initialized_attempt_block_tables input ctxt s0 k st D Origin)as(bs & hp & G & H & Bound & Layout).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Route))as(t & Run & Mg).
pose proof(read_only_sound _ (@no_reads_sound _) _ Read _ _ _ (proj1 Ms) Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
exists bs,hp;split;[rewrite Gl;exact G|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Bound|]]].
apply(initial_block_tables_frame st h bs Layout);[rewrite(proj2(path_mapped _ _ _ _ M Site));symmetry;exact(proj2 Ms)|intros;rewrite Mem;reflexivity].
Qed.
End Qzd3b.

Module Qzd3c.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzd2a Qzd2d Qzd3a Qzd29 Qzd2e.
Import Qzd3b Qzc0b Qz8f2.
Theorem initialized_header_group_frame input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists h hdr ret fin si pl bs,digit_workspace_before start si /\reached Qz1e.entry_call start header_binding h /\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin) in
reached Qz1e.entry_call start constructor_tail out /\reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\
allocated_through(w2n hdr)(globals out) /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\sponge_block_table out hdr /\memory out si=Word pl /\allocated_withdrawal_slice(memory out)pl /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables out bs.
Proof.
intros D start Root Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_header_inputs input ctxt s0 k sys D Root)
as(h & hp & si & pl & key & bs & arr & n & Digit & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).

destruct(reached_header_block_tables input ctxt s0 k h D Site)as(bs' & hp' & B' & H' & KeyEnd & Layout).
rewrite Bs in B';injection B' as <-;unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h (function_body guestFn_process_unchecked_system_transaction) sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body (set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction) sys (proj1 Mh) (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run;exists h,hp,rv,last,si,pl,bs end.
assert(At:reached Qz1e.entry_call start payload_header_body entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:has_word entry(strlit "si")si)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail) as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
change(clock sys<=clock fin)in Cl.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+16<=w2n hp ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:descriptor_order start hp a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as <-;lia).
exact(proj1(returning_header_pair input ctxt s0 k entry fin hp si pl arr n ret lower a first second D At H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V ltac:(split;[exact A|exact B]) ltac:(lia) Top OrdA Prior Saved Run ltac:(lia))). }
split;[exact Digit|];split;[exact Site|split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]]].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[lia|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]].
split;[exact(returning_payload_header_floor entry fin (w2n hp) ret (proj1 Mh) ltac:(exists hp;split;[exact H|lia]) Run)|].
split;[change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,entry)(proj1 Mh) eq_refl _ _ Run);exact Bs|].
split;[exact(returning_validated_header_table input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|].
split;[change(memory fin si=Word pl);rewrite Keep by lia;exact Obj|].
split;[apply(withdrawal_slice_transfer (memory h)(memory fin)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset;pose proof(w2n_lt hp);lia|].
split;[exact KeyEnd|]. apply(initial_block_tables_frame h _ bs Layout).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros a Lo Top;apply Keep;lia.
Qed.
End Qzd3c.

Module Qzd3d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzd3c Qzd2a Qzd29.
Definition withdrawal_objects {F}(s:state 64 F)(si pl:word 64) :=
memory s si=Word pl /\allocated_withdrawal_slice(memory s)pl.
Lemma withdrawal_objects_frame {F}(s t:state 64 F) si pl (hi:word 64):
withdrawal_objects s si pl ->w2n si+96<=w2n pl ->w2n pl+64<=w2n hi ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->withdrawal_objects t si pl.
Proof.
intros (Obj & Slice) Gap End Keep;split;[rewrite Keep by lia;exact Obj|].
apply(withdrawal_slice_transfer (memory s)(memory t)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset;pose proof(w2n_lt hi);lia.
Qed.
Import Qzc0b Qz8f2.
Theorem initialized_validation_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists s hdr si pl bs,reached Qz1e.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr /\has_word s(strlit "si")si /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\digit_workspace_before start si /\
w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\withdrawal_objects s si pl /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables s bs.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_header_group_frame input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(h & hdr & ret & fin & si & pl & bs & Digit & Bind & At & End & Si & Front & Gap & PlHi & BsHi & Floor & Bs & Tab & Obj & Slice & KeyEnd & Group).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) constructor_tail out _ sys (proj1(path_mapped _ _ _ _ M At)) eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip block_hash_allocation)out (function_body guestFn_process_unchecked_system_transaction)sys)in End.
destruct(system_scan_sequence panLang.Skip block_hash_allocation out sys eq_refl eq_refl (proj1(path_mapped _ _ _ _ M At)) End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(system_versioned_table_frame start out sys hdr lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit) Next Floor Tab Prior Saved Cut)
as(v & Visit & Rest & Av & Fv & Sv & Kv & Tv).
destruct(system_validation_table_frame start v sys hdr M Visit Rest Av Fv Tv)
as(last & Reach & Tail & Al & Fl & Sl & Kl & Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite <-(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) validation_site last _ sys (proj1(path_mapped _ _ _ _ M Reach)) eq_refl Tail));exact Bsys. }
exists last,hdr,si,pl,bs;split;[exact Reach|split;[exact Tail|split;[exact Al|split;[exact Fl|split;[exact Tl|]]]]].
split;[unfold has_word;rewrite Sl,Sv;exact Si|split;[exact Bend|split;[exact Digit|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]]].
split.
- apply(withdrawal_objects_frame out last si pl hdr (conj Obj Slice) Gap ltac:(lia));intros a A Top;rewrite Kl,Kv;try reflexivity;lia.
- split;[exact KeyEnd|];apply(initial_block_tables_frame out last bs Group).
+ rewrite(proj2(path_mapped _ _ _ _ M Reach));symmetry;exact(proj2(path_mapped _ _ _ _ M At)).
+ intros a Lo Top;rewrite Kl,Kv;try reflexivity;lia.
Qed.
End Qzd3d.

Module Qzd3e.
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
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz924 Qz44f Qz41a.
Import Qz7c1 Qz935 Qz2f0 Qz31a.
Import Qz953.
Import Qzb6a Qz7c2.
Import Qzbc4 Qz625 Qz624 Qzbe7.
Import Qz6ad.
Import Qzc77 Qz8ea.
Example validation_before_workspace_exclusion:
List.forallb(excluded_entry (before_call "validate_header") after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_validation_workspace {F} a b(s u:state 64 F)p:code s=guest_table ->
before_call "validate_header" (Seq a b)=false ->excludes_site (before_call "validate_header") after_init_name a=true ->
before_call "validate_header" p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off Ex K Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ validation_before_workspace_exclusion _ _ _ _ C Ex Rest);congruence|eauto].
Qed.
Theorem reached_validator_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
before_call "validate_header" p=true ->reached Qz1e.entry_call start p u ->
exists ws,heap_ptr_at(startup_mpt_state start)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_validation_workspace first_initializer _ entry u p (proj1 M0) eq_refl eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_validation_workspace sha_start _ a u p (proj1 Ma) eq_refl eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_validation_workspace sponge_start _ b u p (proj1 Mb) eq_refl eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_validation_workspace mpt_ssz_start _ c u p (proj1 Mc) eq_refl eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_validation_workspace mpt_start _ d u p (proj1 Md) eq_refl eq_refl Mark T4) as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
change(reached(Seq workspace_start after_workspace)e p u)in T5.
destruct(before_validation_workspace workspace_start _ e u p (proj1 Me) eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e))by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(before_workspace_arenas _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws (proj1 Me) H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- exact(Stable p u T6).
Qed.
End Qzd3e.

Module Qzd3f.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qz625 Qzd3d Qzd3e Qzcaa Qzd2a.
Import Qzc0b Qz8f2.
Theorem initialized_environment_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists out hdr si pl bs,reached Qz1e.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr /\has_word out(strlit "si")si /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\withdrawal_objects out si pl /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables out bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_validation_group input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & (hp & fp & sp & P & O) & (floor & Ptr & Low & High) & T & Si & B & Digit & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)
as(ws & HpW & W).
specialize(Digit ws HpW).

pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz1e.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
assert(Writes:header_digit_words en ws)by(exact(validator_division_frame start en ws M At W)).
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
destruct(returning_validation_table en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia) T Writes Body)as(_ & Tout).
exists (set_locals(locals s)mid),hdr,si,pl,bs;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact Floor|split;[exact Tout|]]]].
split;[exact Si|split].
+ change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(header_body,en)(proj1 Ms) eq_refl _ _ Body);exact B.
+ split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]].
split;[|split;[exact KeyEnd|]].
* apply(withdrawal_objects_frame s (set_locals(locals s)mid) si pl hdr Obj Gap ltac:(lia));intros a A Top;apply Keep;lia.
* apply(initial_block_tables_frame s _ bs Group);[exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a Lo Top;apply Keep;lia].
Qed.
End Qzd3f.

Module Qzd40.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qz63 Qz17c.
Import Qz334 Qz87 Qz335.
Import Qz1c5 Qzd3d Qzd3f Qzc49.
Import Qzc0b Qz8f2.
Theorem initialized_execute_suffix_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists t hdr si pl bs,reached Qz1e.entry_call start execute_suffix t /\reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr /\has_word t(strlit "si")si /\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\withdrawal_objects t si pl /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_environment_group input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Site & Next & (floor & Ptr & Low & High) & Table & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & SlotCheck);destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-(f_equal snd Mg:globals last=globals t);exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms) eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists t,hdr,si,pl,bs;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))]. }
split.
- apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[unfold has_word;rewrite SiT;exact Si|split;[rewrite Gbs;exact Bs|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]].
split;[|split;[exact KeyEnd|]].
+ apply(withdrawal_objects_frame s t si pl hdr Obj Gap ltac:(lia));intros;apply Keep;lia.
+ apply(initial_block_tables_frame s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
Qed.
End Qzd40.

Module Qzd41.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1 Qzd4.
Open Scope N_scope.

Definition withdrawal_inputs {F}(s:state 64 F)pl rows n bs:=
has_word s(strlit "pl")pl /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl /\w2n pl+64<=w2n bs /\
sourceBase<=w2n rows /\w2n rows+44*w2n n<=w2n bs /\gas_cell s pl 48=panSem.Word rows /\gas_cell s pl 56=panSem.Word n.
End Qzd41.

Module Qzd42.
Import Qz8b8 Qz54 Qz150 Qze7.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qz450 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzd40 Qzd3d Qz1c5 Qz362 Qz40 Qz4d Qzd29 Qzd41 Qz1c3 Qzc47 Qzb1d Qze0 Qzd4.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F) si pl bs:
has_word entry(strlit "si")si ->withdrawal_objects entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->
w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached block_body entry(function_body guestFn_process_unchecked_system_transaction)sys ->
exists s rows n,reached block_body entry output_init s /\reached output_init s(function_body guestFn_process_unchecked_system_transaction)sys /\
state_frame s=state_frame entry /\withdrawal_inputs s pl rows n bs.
Proof.
intros Si (Obj & rows & n & Rslot & Nslot & Rlow & End) Bs Gap Size Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v |- _=>
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W);
unfold has_word in X;rewrite Si in X;injection X as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply bind_other;[discriminate|apply bind_same]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qzc0b Qz8f2.
Theorem initialized_output_block_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists s hdr pl rows n bs,reached Qz1e.entry_call start output_init s /\reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr /\w2n bs<=w2n hdr /\withdrawal_inputs s pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables s bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_execute_suffix_group input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & Floor & T & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with has_word ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:has_word entry(strlit "si")si)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached Qz1e.entry_call start block_body entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out & rows & n & R & Rsys & Eq & W).
exists out,hdr,pl,rows,n,bs;split;[exact(reached_trans _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(initial_block_tables(state_frame out)bs);rewrite Eq;exact Group]]]]]]].
+ change(allocated_through(w2n hdr)(globals(state_frame out)));rewrite Eq;exact Floor.
+ change(sponge_block_table (state_frame out) hdr);rewrite Eq;exact T.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qzd42.

Module Qzd43.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qz1c3 Qzc77.
Import Qzcb0 Qzd41 Qzcae Qz378 Qzcaf Qz150 Qz51 Qz74.
Lemma old_input_frame {F}(s t:state 64 F)pl rows n bs:
withdrawal_inputs s pl rows n bs ->
FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n bs -> memory t a=memory s a) ->withdrawal_inputs t pl rows n bs.
Proof.
intros (P & B & Lo & Hi & R & N & X & Y) L G W;split;[unfold has_word;rewrite L;exact P|split;[rewrite G;exact B|]].
split;[exact Lo|split;[exact Hi|split;[exact R|split;[exact N|]]]].
unfold gas_cell in *;rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt bs);lia);exact(conj X Y).
Qed.
Definition header_prefix_frame {F}(s t:state 64 F)(hdr:word 64):=
FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall a,w2n a+8<=w2n hdr ->memory t a=memory s a.
Lemma header_prefix_trans {F}(s u t:state 64 F)hdr:
header_prefix_frame s u hdr ->header_prefix_frame u t hdr ->header_prefix_frame s t hdr.
Proof. intros (P & B & M)(Q & C & N);split;[congruence|split;[congruence|intros;rewrite N,M by assumption;reflexivity]]. Qed.
Definition output_prefix_route(p:prog 64):=forall F(s sys:state 64 F) hdr bo,
mapped s ->block_output_layout s hdr bo ->reached p s sysbody sys ->
exists t,reached p s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\block_output_layout t hdr bo /\header_prefix_frame s t hdr.
Lemma prefix_route_stop:output_prefix_route bal_initialization_site.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|split;[exact R|split;[exact L|repeat split;reflexivity]]]. Qed.
Lemma prefix_route_store off value q:off<88 ->output_prefix_route q ->output_prefix_route(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) (Store(gas_addr(strlit "bo")off)value) _ _ _ (proj1 M) eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,?st) |- _=>pose proof E as Run;pose proof(output_store_layout _ _ _ _ _ _ M Layout Small E)as Kept;pose proof(mapped_preserved _ _ _ _ E M)as Map;set(after:=st)in * end.
assert(Wt:header_prefix_frame s after hdr).
{ destruct Layout as(Bo & Low & (hp & H & End & Cap) & Tab);destruct(store_keeps_bindings _ _ _ _ Run)as(L & G).
split;[rewrite L;reflexivity|split;[rewrite G;reflexivity|]].
intros a Size;apply(store_above s after (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Run|lia]. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t & At & Reach & LayoutT & Last).
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(header_prefix_trans _ _ _ _ Wt Last)))].
Qed.
Lemma prefix_route_factory k key sh args q:outside_system(block_factory_name k)=true ->key<>strlit "pl" ->output_prefix_route q ->
output_prefix_route(DecCall key sh (block_factory_name k)args q).
Proof.
intros Allowed Different Next F s sys hdr bo M Layout R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);discriminate.
- lazymatch goal with C:Qz81.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(factory_output_layout k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(mapped_preserved _ _ _ _ E M)as Map;pose proof(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) C E)as G;
destruct(block_factory_frame k _ _ _ _ _ _ _ (w2n bo+88)(prior_words (w2n bo+88)(memory s)) M C (proj1(proj2(proj2 Layout))) ltac:(auto) ltac:(intros a A;reflexivity) E)as(_ & Mem) end.
lazymatch type of Tail with reached _ ?entry _ _=>set(after:=entry)in * end.
assert(Wt:header_prefix_frame s after hdr).
{ split;[unfold after,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[apply G;auto|]].
intros a Size;apply Mem;pose proof(proj1(proj2 Layout));lia. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t & At & Reach & LayoutT & Last).
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(header_prefix_trans _ _ _ _ Wt Last)))].
Qed.
Theorem prefix_crosses_factories:output_prefix_route output_tail.
Proof. repeat first[apply prefix_route_stop|apply prefix_route_store;[vm_compute;reflexivity|]|apply(prefix_route_factory BlockAllocate);[reflexivity|discriminate|]|apply(prefix_route_factory BlockList);[reflexivity|discriminate|]]. Qed.
End Qzd43.

Module Qzd44.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz44f Qz8eb.
Import Qz8f3.
Import Qz1c3 Qzc5e Qz1bf Qzac4 Qz63 Qz41a.
Import Qzd41 Qz4a Qz54 Qz1c5.
Import Qzd43.
Lemma initialized_output_prefix_frame {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
evaluate(allocate_output,s)=(None,a) ->evaluate(clear_output,a)=(None,t) ->header_prefix_frame s t hdr.
Proof.
intros M P O Low Alloc Clear.
destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B & Pa & Oa & Room).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Ma.
destruct(allocate_global_layout s a (strlit "bo") 88 hp (proj1 M)(proj1 P)(proj1(proj2 O)) ltac:(vm_compute;reflexivity) Alloc)as(_ & _ & _ & G).
pose proof(allocation_memory s a(strlit "bo")88 (proj1 M) Alloc)as Mem.
assert(La:locals a=locals s)by exact(global_call_locals _ _ _ _ _ Alloc).
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & rt & rv & mid & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity) eq_refl (proj1 Ma) L (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next hp(n2w 88)));lia) Body)as(Globals & Words).
split;[cbn[set_locals locals];rewrite La;reflexivity|].
split;[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity|].
intros addr Size;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
Lemma output_initialize_withdrawals {F}(s a t:state 64 F)pl rows n bs hp fp sp:
mapped s -> arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n bs<=w2n hp ->
withdrawal_inputs s pl rows n bs ->
evaluate(allocate_output,s)=(None,a) -> evaluate(clear_output,a)=(None,t) ->
withdrawal_inputs t pl rows n bs.
Proof.
intros M P O Low W Alloc Clear;destruct(initialized_output_prefix_frame s a t bs hp fp sp M P O Low Alloc Clear)as(Pl & Bs & Keep).
exact(old_input_frame s t pl rows n bs W Pl Bs Keep).
Qed.
End Qzd44.

Module Qzd45.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb1 Qzcb2 Qz1c3 Qzcac Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Import Qzd42 Qzd44 Qzd41.
Import Qz1bf Qza1 Qz1c1 Qz2f5 Qz4a Qz4f Qzc5e Qz184.
Import alignment.
Import Qzcb9.


Import Qzc0b Qz8f2.
Theorem initialized_cleared_block_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists t hdr bo hp fp sp pl rows n bs,reached Qz1e.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\w2n bs<=w2n hdr /\withdrawal_inputs t pl rows n bs /\leaf_table_slot t bo 64(n2w 0) /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_output_block_group input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & pl & rows & n & bs & At & R2 & Floor & T & Below & W & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
pose proof(output_initialize_withdrawals _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia) W A B)as Wt;destruct(initialized_output_prefix_frame _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep) end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(heap_next bo(n2w 88)));lia).
assert(Z:gas_cell t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(allocate_output,s)=(None,?allocated),Clear:evaluate(clear_output,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(output_request_count_zero allocated t bo (proj1(mapped_preserved _ _ _ _ A Ms)) G Al Range Clear)end. }
assert(Word:leaf_table_slot t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;lia).
apply heap_word_access;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:initial_block_tables t bs).
{ apply(initial_block_tables_frame s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End Qzd45.

Module Qzd46.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qz3b8 Qzc72.
Import Qz6a3 Qz6aa Qzcaf Qzcb0 Qzcb7 Qzcac Qz1c2 Qzc60 Qz63 Qzc76 Qzc75 Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Import Qzcb8 Qzd43 Qzd41.
Import alignment.
Definition installed_builder_regions {F}(s:state 64 F)(floor:N):=
exists lo buf stop, floor<=w2n lo /\heap_ptr_at s stop /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables s lo buf builder_rows.
Lemma returning_builder_regions {F}(s t:state 64 F)floor:
mapped s ->guest_arenas s ->allocated_through floor(globals s) ->evaluate(bal_call,s)=(None,t) ->
installed_builder_regions t floor /\exists lo,floor<=w2n lo /\header_prefix_frame s t lo.
Proof.
intros M (hp & fp & sp & P & O) (old & Ptr & End & Hi) Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(builder_initialization en mid hp rv M (proj1 P)(proj1 O) Hi (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)as(buf & stop & Stop & Al & Lo & BufAl & Space & Buf & Tables & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,en) (proj1 M) _ _ _ Body);vm_compute;reflexivity. }
split.
- exists hp,buf,stop;exact(conj End(conj Stop(conj BufAl(conj Space(conj Buf Tables))))).
- exists hp;split;[exact End|split;[reflexivity|split;[apply Keys;auto|exact Mem]]].
Qed.
End Qzd46.

Module Qzd47.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz5fd Qz7 Qz5d9 Qz16a Qz86 Qz8f Qze6 Qz2b6 Qz414.
Definition append_copy source length:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];source;length].
Theorem appended_copy_range {F}(s t:state 64 F) blob len source length:
mapped s ->has_word s(strlit "blob")blob ->eval s length=Some(ValWord len) ->w2n blob<=scratchStart ->
evaluate((append_copy source length),s)=(None,t) ->
w2n len<=heapEnd+31 /\locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1) by(apply frame_slot_offset;change scratchStart with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w)) by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ copy_globals_env (append_copy source length) eq_refl s t _ (proj1 M) Run)).
assert(L:locals t=locals s)by(exact(discard_call_locals _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];source;length]=Some vs) in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(source))as[v|] in Args;[injection Args as <-|discriminate].
rewrite(proj1 M)in Look;destruct(lookup_copy_parameters _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(memcpy_unsigned_limit en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite <-Pos;apply(Qz414.copy_call_range s t (Op asm.Add[loc "blob";Const(n2w 1)]) (source) length (blob+n2w 1)%w (w2n len) (proj1 M) A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31) with 33806089735 in Bound;change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qzd47.

Module Qzd48.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz95a Qz95b Qz95e Qz4f Qz159 Qz40 Qz1c.
Import Qz8f Qzd47 Qzaf0 Qz1c6 Qz4a Qz81 Qzce2 Qzcd1 Qzc02 Qzcd7 Qz1.
Local Abbreviation append_body:=(function_body guestFn_requests_append).
Definition append_size:exp 64:=Op asm.Add[loc "n";Const(n2w 8)].
Definition append_publish:=match append_body with DecCall _ _ _ _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Definition append_payload:=Seq(StoreByte(loc "blob")(loc "type_byte"))(Seq(append_copy(loc "data")(loc "n"))append_publish).
Lemma put_byte_never_returns {F}(s t:state 64 F)dst src rv:evaluate(StoreByte dst src,s)<>(Some(panSem.Return rv),t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s dst)as[[[a]| |]|],(eval s src)as[[[w]| |]|];try discriminate;destruct(mem_store_byte _ _ _ _ _);discriminate. Qed.
Theorem appended_payload_frame {F}(s t:state 64 F) hp len ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")len ->
evaluate(append_body,s)=(Some(panSem.Return ret),t) ->
exists (pub fin:state 64 F)(next:word 64), evaluate(append_publish,pub)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\globals t=globals fin /\globals pub=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs pub=memaddrs s /\be pub=be s /\
has_word pub(strlit "blob")hp /\has_word pub(strlit "n")len /\
w2n hp+w2n len+8<=w2n next /\w2n next<=w2n heap_limit /\
forall a,w2n a+8<=w2n hp ->memory pub a=memory s a.
Proof.
intros M H Hi Len Run;set(size:=(len+n2w 8)%w).
assert(V:eval s append_size=Some(ValWord(n2w(w2n size))))by(rewrite n2w_w2n;exact(increment_eval s _ _ (n2w 8) Len)).
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[append_size]append_payload,s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Payload & ->).
cbn[extra.OPT_MMAP]in Args;rewrite V,n2w_w2n in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z size val (proj1 M) eq_refl Call)as(p & Ptr & Bound & Limit & -> & Mem & Gb) end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bound Hi)as Room.
set(b:=set_var(strlit "blob")(ValWord hp)(set_locals(locals s)z))in *.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(Lb:locals b=locals s |+(strlit "blob",ValWord hp))by reflexivity.
assert(Bb:be b=be s)by(exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Call))))).
change(memory b=memory s)in Mem.
change(globals b=globals s |+(strlit "heap_ptr",ValWord(heap_next hp size)))in Gb.
destruct(seq_return_after (StoreByte(loc "blob")(loc "type_byte")) _ _ _ _ (fun a b w=>put_byte_never_returns a b _ _ w) Payload)as(u & Tag & More).
destruct(returning_sequence (append_copy(loc "data")(loc "n")) _ _ _ _ eq_refl More)as(pub & Copy & End).
assert(Blob:has_word b(strlit "blob")hp)by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (loc "blob")(loc "type_byte") b u hp (w2n hp) 1 Blob ltac:(lia) Tag)as(Lu & Gu & TagFrame).
assert(Bu:has_word u(strlit "blob")hp)by(unfold has_word;rewrite Lu;exact Blob).
assert(Nu:has_word u(strlit "n")len)by(unfold has_word;rewrite Lu,Lb,FLOOKUP_UPDATE;exact Len).
destruct(appended_copy_range u pub hp len (loc "data")(loc "n")(mapped_preserved _ _ _ _ Tag Mb) Bu Nu Hi Copy)as(Small & Lp & Gp & CopyFrame).
assert(Exact:w2n size=w2n len+8)by(unfold size;apply frame_slot_offset;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
exists pub,fin,(heap_next hp size);split;[exact End|split;[reflexivity|split;[reflexivity|split;[rewrite Gp,Gu;exact Gb|]]]].
assert(Dom:memaddrs pub=memaddrs s)by(exact(eq_trans(proj2(mapped_preserved _ _ _ _ Copy (mapped_preserved _ _ _ _ Tag Mb)))(eq_sym(proj2 M)))).
assert(Byte:be pub=be s)by(rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Tag))));exact Bb).
split;[exact Dom|split;[exact Byte|split;[unfold has_word;rewrite Lp;exact Bu|split;[unfold has_word;rewrite Lp;exact Nu|split;[lia|split;[exact Limit|]]]]]].
intros a Old;rewrite CopyFrame by(left;lia);rewrite TagFrame by(left;lia);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qzd48.

Module Qzd49.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz95d Qz95b Qz51 Qz50 Qz1c.
Import Qz4d Qz150 Qzd48 Qz184 Qz6a5 Qz874 Qz8c Qz2ac Qz54 Qz40 Qz4a Qz8f Qzd4.
Lemma output_field_read {F}(s:state 64 F)bo off w:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo off w ->
eval s(gas_load(strlit "bo")off)=Some(ValWord w).
Proof.
intros B(D & W);unfold gas_load;cbn[eval];rewrite(gas_address_eval _ _ _ _ B);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[_|Bad];[|contradiction];change(Some(Val(gas_cell s bo off))=Some(ValWord w));rewrite W;reflexivity.
Qed.
Definition append_index_address (extra:bool):exp 64:=Op asm.Add
([gas_load(strlit "bo")56;Panop Mul[loc "k";Const(n2w 16)]]++if extra then [Const(n2w 8)] else []).
Lemma append_index_eval {F}(s:state 64 F)bo base idx extra:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo 56 base ->has_word s(strlit "k")idx ->
let slot:=(base+idx*n2w 16)%w in
eval s(append_index_address extra)=Some(ValWord(if extra then (slot+n2w 8)%w else slot)).
Proof.
intros B Field Id;pose proof(output_field_read _ _ _ _ B Field)as LoadedValue;destruct extra;cbn[loc append_index_address List.app eval extra.OPT_MMAP];
rewrite LoadedValue,Id.
- change(Some(ValWord(base+(idx*n2w 16+n2w 8))%w)=Some(ValWord((base+idx*n2w 16)+n2w 8)%w));rewrite WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(base+(idx*n2w 16+n2w 0))%w)=Some(ValWord(base+idx*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem appended_descriptor_frame {F}(s t:state 64 F)bo base idx blob bytes rv:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 56 base ->leaf_table_slot s bo 64 idx ->has_word s(strlit "blob")blob ->has_word s(strlit "n")bytes ->
let slot:=(base+idx*n2w 16)%w in (bo+n2w 56)%w<>slot ->
evaluate(append_publish,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros B Array Count Blob Nn slot Apart Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & Writes & ->).
change(eval s(gas_load(strlit "bo")64)=Some v)in Read;rewrite(output_field_read _ _ _ _ B Count)in Read;injection Read as <-.
set(b:=set_var(strlit "k")(ValWord idx)s)in *.
assert(Id:has_word b(strlit "k")idx)by apply bind_same.
destruct(return_after_store _ _ _ _ _ _ Writes)as(u & S0 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(z & S8 & More).
destruct(return_after_store _ _ _ _ _ _ More)as(last & SN & End).
destruct(store_keeps_bindings _ _ _ _ S0)as(Lu & Gu);destruct(store_keeps_bindings _ _ _ _ S8)as(Lz & Gz);destruct(store_keeps_bindings _ _ _ _ SN)as(Lw & Gw).
assert(BlobB:has_word b(strlit "blob")blob)by(apply bind_other;[discriminate|exact Blob]).
destruct(stored_word _ _ _ (loc "blob") _ _ (append_index_eval b bo base idx false B Array Id) BlobB S0)as(_ & W0 & F0).
assert(Au:leaf_table_slot u bo 56 base).
{ destruct Array as(D & W);split;[rewrite(proj1(evaluate_invariants _ _ _ _ S0));exact D|unfold gas_cell;rewrite F0 by exact Apart;exact W]. }
assert(Nu:has_word u(strlit "n")bytes)by(unfold has_word;rewrite Lu;apply bind_other;[discriminate|exact Nn]).
destruct(stored_word _ _ _ _ _ _ (append_index_eval u bo base idx true ltac:(rewrite Gu;exact B) Au ltac:(unfold has_word;rewrite Lu;exact Id)) (increment_eval u _ _ (n2w 1) Nu) S8)as(_ & W8 & F8).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval z _ bo 64 ltac:(rewrite Gz,Gu;exact B)) (increment_eval z _ _ (n2w 1) ltac:(unfold has_word;rewrite Lz,Lu;exact Id)) SN)as(_ & Wn & Fn).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
split;[exact(eq_trans Gw(eq_trans Gz Gu))|split;[exact Wn|]].
intros a X Y Z;change(memory last a=memory s a);rewrite Fn by exact Z;rewrite F8 by exact Y;rewrite F0 by exact X;reflexivity.
Qed.
End Qzd49.

Module Qzd4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Theorem owned_block_segments_frame {F}(s t:state 64 F)cap bs tab (owns:word 64->N->Prop):
owned_block_read_layout s cap bs tab owns ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n cap ->
(forall base bytes,owns base bytes ->segment_apart base bytes b n) ->
forall a,contained_word b n a ->memory t a=memory s a) ->
owned_block_read_layout t cap bs tab owns.
Proof.
intros(Bs & (D & S) & Floor & Gap & Fit & Outside & Rows) Gl Dom Byte Keep.
assert(BLo:88<=w2n bs)by(assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
split;[rewrite Gl;exact Bs|split;[split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite <-S;apply(Keep bs 80 BLo ltac:(lia) ltac:(lia) Outside);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt cap);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Rows as[Empty|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
- left;pose proof Empty as(ks & ns & ord & half & _ & _ & _ & _ & _ & _ & _ & _ & Sep).
apply(empty_header_transport s t cap cap tab _ _ _ Empty (N.le_refl _) Dom);intros i I;unfold gas_cell;apply(Keep tab 88 ltac:(lia) ltac:(lia) Fit (fun base bytes Own=>proj1(Sep base bytes Own)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt cap);lia);lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Range) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
pose proof Ready as((Lay & _) & _);pose proof Lay as((NF & NE & _) & KF & KE & _).
intros b n a Member Cell;apply(Keep b n);try exact Cell.
+ destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+ destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+ exact(table_segments_fit s tab ks ns ord pos 20 24 (2*half) cap Lay End b n Member).
+ intros base bytes Own;destruct(Sep base bytes Own)as(HT & HK & HN & HO);destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
End Qzd4a.

Module Qzd4b.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9 Qz44f.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qz8f3 Qzbfd.
Import Qz23 Qz450 Qzce5 Qzc03 Qzcc0 Qzce8 Qzce9.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzce1 Qzce0.
Import Qzcea Qz4ff Qzc01 Qzceb Qzc05 Qzce5 Qzcec Qzcdf.
Import Qzd16 Qzce4 Qzd18 Qz8bd Qzcd0 Qzcd1 Qzce2.
Import Qzcd7 Qz4a Qzd4 Qz8c Qz670 Qzd49 Qzd48 Qzd4a Qz3ad.
Theorem returning_append_owned {F}(s t:state 64 F) hp bo arr idx bs tab (owns:word 64->N->Prop) len rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")len ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo 56 arr ->leaf_table_slot s bo 64 idx ->
w2n bo+72<=w2n arr ->w2n arr+128<=w2n hp ->w2n idx<8 ->owns bo 72 ->owns arr 128 ->
owned_block_read_layout s hp bs tab owns -> evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
exists next,heap_ptr_at t next /\w2n hp+w2n len+8<=w2n next<=w2n heap_limit /\
globals t=globals s |+(strlit "heap_ptr",ValWord next) /\leaf_table_slot t bo 64 (idx+n2w 1)%w /\
leaf_table_slot t bo 56 arr /\owned_block_read_layout t next bs tab owns.
Proof.
intros M H Hi Len Bo A K Sp Fit Ix Out Arr Rows Run.
destruct(appended_payload_frame s t hp len rv M H Hi Len Run)as(pub & fin & next & Publish & Mt & Gt & Gp & Dom & Byte & Blob & Nn & Room & Limit & Keep).
assert(Fields:forall off w,off+8<=72 ->leaf_table_slot s bo off w ->leaf_table_slot pub bo off w).
{ intros off w Inside(D & W);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(appended_descriptor_frame pub fin bo arr idx hp len rv Bp (Fields 56 arr ltac:(lia) A)(Fields 64 idx ltac:(lia) K) Blob Nn Ne Publish)as(G & Count & Mem).
assert(Gl:globals t=globals s |+(strlit "heap_ptr",ValWord next))by(now rewrite Gt,G,Gp).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Prior:forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a).
{ intros a Low X Y Z;rewrite Mt,Mem by assumption;exact(Keep a Low). }
exists next;split;[unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Gl|split]]].
- split;[rewrite D;exact(proj1 K)|unfold gas_cell;rewrite Mt;exact Count].
- split.
+ split;[rewrite D;exact(proj1 A)|unfold gas_cell;rewrite Prior;[exact(proj2 A)|rewrite Off by lia;lia|exact Ne| |]].
all:intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
+ apply(enlarge_block_cap t hp next bs tab owns);[|lia].
apply(owned_block_segments_frame s t hp bs tab owns Rows ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity) D B).
intros b n _ _ Stop Apart a [Lo End].
destruct(Apart bo 72 Out)as[O|O];destruct(Apart arr 128 Arr)as[Away|Away];apply Prior;try lia;
intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
Qed.
End Qzd4b.

Module Qzd4c.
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
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import SourceSemantics.
Import Qz173 Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qz8e9 Qzab6 Qzaac Qz2ac Qzaa6 Qzaa7 Qz3b7.
Import Qz5d5.

Import Qz8d7 Qzcee Qz8dd Qzd11 Qzd12 Qzd10 Qz8d8 Qz17c.

Local Opaque guestAst guest_table.
Import Qzd13 Qzbfd Qzcbb Qzcbc Qzd14 Qzc54 Qz6ad Qz8eb.
Theorem witness_return_block_slice input ctxt s0 k sys en t base limit bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n limit<=w2n base ->block_read_layout en limit bs tab ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,heap_ptr_at t stop /\w2n base<=w2n stop<=w2n heap_limit /\block_read_layout t limit bs tab.
Proof.
intros D start Sys Site Hp Hi Within L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Ce.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
destruct(returning_marked_heap_floor after_block_read en t (w2n base) rv Ce eq_refl eq_refl eq_refl (ex_intro _ base(conj Hp(conj(N.le_refl _) Hi))) Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(block_read_owner_frame en t limit bs tab L);[|exact Dom|exact Byte|].
- exact(run_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (after_block_read,en) Ce eq_refl _ _ Run).
- intros a Above Below;apply(witness_word_kept en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi ltac:(lia) Nib);try assumption;lia.
Qed.
End Qzd4c.

Module Qzd4d.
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
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import SourceSemantics.
Import Qz173 Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qz8e9 Qzab6 Qzaac Qz2ac Qzaa6 Qzaa7 Qz3b7.
Import Qz5d5.

Import Qz8d7 Qzcee Qz8dd Qzd11 Qzd12 Qzd10 Qz8d8 Qz17c.

Local Opaque guestAst guest_table.
Import Qzd13 Qzbfd Qzcbb Qzcbc Qzd14 Qzc54 Qz6ad Qz8eb.
Import Qzad2.
Theorem returned_witness_heap_words input ctxt s0 k sys en t base bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->block_read_layout en base bs tab ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,heap_ptr_at t stop /\w2n base<=w2n stop<=w2n heap_limit /\block_read_layout t stop bs tab /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Ce.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(witness_word_kept en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en t (w2n base) rv Ce eq_refl eq_refl eq_refl (ex_intro _ base(conj Hp(conj(N.le_refl _) Hi))) Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(block_read_layout_larger t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(block_read_owner_frame en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(run_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (after_block_read,en) Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (after_block_read,en) Ce eq_refl _ _ Run).
Qed.
End Qzd4d.

Module Qzd4e.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9 Qz44f.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qzbfd.
Import Qz450 Qz23 Qze1 Qz8b8 Qzcbc.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import Qz4a Qzd4c Qzd14 Qzd13 Qzcc9 Qzbfe Qz8f3.
Import Qzc01 Qzc02 Qzc00 Qzcd7 Qzc05 Qzd4d Qzcd6 Qzce6 Qz6ad Qz17c Qzc74.
Import Qzd15.
Definition request_system_body (checked:bool):=if checked then function_body guestFn_process_checked_system_transaction else function_body guestFn_process_unchecked_system_transaction.
Theorem request_system_owned_lookup (checked:bool) input ctxt s0 k sys st t key rv lower cap hp bs tab owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(request_system_body checked)sys ->
reached(request_system_body checked)sys block_lookup_tail st ->
has_word sys(strlit "target")key ->has_word st(strlit "addr")key ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
owned_block_read_layout st cap bs tab owns ->w2n cap+24<=w2n hp ->
heap_ptr_at st hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\owned_block_read_layout t stop bs tab owns /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals st)(strlit "ts") /\
forall a,w2n cap<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Site)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail st st t key rv (reached_root _ _) (proj1 Ms) Key Run)as[Frame|(en & fin & before & last & v & At & Frame & KeyE & Mark & Next & _ & After & End & Exit)].
- exists hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Frame;exact Hp|split;[lia|split]].
+ change(owned_block_read_layout(state_frame t)hp bs tab owns);rewrite Frame;exact(enlarge_block_cap st cap hp bs tab owns Rows ltac:(lia)).
+ split;[change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals(state_frame st))(strlit "ts"));rewrite Frame;reflexivity|intros a _ _;change(memory(state_frame t)a=memory(state_frame st)a);rewrite Frame;reflexivity].
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact Ms).
assert(Re:owned_block_read_layout en cap bs tab owns)by(change(owned_block_read_layout(state_frame en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs & Slot & Low & Gap & Fit & _).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(checked_target_before_block input ctxt s0 k sys key D Root Target)|exact(initialized_system_target_before_block input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner & Bo & Older).
pose proof(reached_trans _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")after_init_name(request_system_body checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc74.block_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) C MarkSite)),Bo in Bs;injection Bs as <-.
destruct(record_owned_block_read en fin hp owner tab key v owns Me (enlarge_block_cap en cap hp owner tab owns Re ltac:(lia)) He Al Hi Bounds KeyE (older_block_key en hp tab key ltac:(lia) ltac:(lia)) Mark)as(markhp & Hm & Am & Span & Rm).
pose proof(proj1(block_mark_dispatch_words en fin cap owner tab hp v Me (owned_block_layout_forget _ _ _ _ _ Re) He Hi Room Mark))as KeepMark.
assert(Rb:owned_block_read_layout before markhp owner tab owns)by(change(owned_block_read_layout(state_frame before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:heap_ptr_at before markhp)by(change(heap_ptr_at(state_frame before)markhp);rewrite Next;exact Hm).
pose proof(reached_return_time _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(checked_witness_heap_words input ctxt s0 k sys before last markhp owner tab lower rv D Root (reached_trans _ _ _ _ _ _ Site After) Hb (proj2 Span) (owned_block_layout_forget _ _ _ _ _ Rb) U P End ltac:(lia))|exact(returned_witness_heap_words input ctxt s0 k sys before last markhp owner tab lower rv D Root (reached_trans _ _ _ _ _ _ Site After) Hb (proj2 Span) (owned_block_layout_forget _ _ _ _ _ Rb) U P End ltac:(lia))]):exists stop,heap_ptr_at last stop /\ w2n markhp<=w2n stop<=w2n heap_limit /\block_read_layout last stop owner tab /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop & H & Lim & L & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
assert(Rl:owned_block_read_layout last markhp owner tab owns)by(apply(block_middle_frame before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact H|split;[lia|split]].
+ change(owned_block_read_layout(state_frame t)stop owner tab owns);rewrite Exit;exact(enlarge_block_cap last markhp stop owner tab owns Rl (proj1 Lim)).
+ split.
* change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals(state_frame st))(strlit "ts"));rewrite Exit,<-Frame.
change(FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Ts.
change(FLOOKUP(globals(state_frame before))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Next.
exact(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (function_body guestFn_record_pre_state_read,en)(proj1 Me) (proj2(block_read_keys _ (or_introl eq_refl))) _ _ Mark).
* intros a Lo Top;change(memory(state_frame t)a=memory(state_frame st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by lia;change(memory(state_frame before)a=memory en a);rewrite Next;exact(KeepMark a Lo Top).
Qed.
End Qzd4e.

Module Qzd4f.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz95a Qz95b Qz95e Qz4f Qz159 Qz40 Qz1c.
Import Qzd47 Qzaf0 Qz1c6 Qz4a Qzce2 Qzc02 Qzcd7 Qz1.
Import Qz173 Qzd48 Qz184 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzc01 Qzcd0 Qzcd1 Qz1e Qz81 Qze1 Qz8f Qz890 Qz2ac Qzd4e.
Local Abbreviation append_body:=(function_body guestFn_requests_append).
Definition request_output_regions buf bo arr b n:=
system_key_region buf b n \/ (b=bo /\n=72) \/ (b=arr /\n=128).


Lemma append_returns_scalar_length {F}(s t:state 64 F) rv:
evaluate(append_body,s)=(Some(panSem.Return rv),t) ->exists n,has_word s(strlit "n")n.
Proof.
intro Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & _).
change(extra.OPT_MMAP(eval s)[append_size]=Some vs)in Args.
cbn[extra.OPT_MMAP append_size loc eval]in Args.
destruct(FLOOKUP(locals s)(strlit "n"))as[[[n]| |]|]eqn:N in Args;try discriminate Args;exists n;exact N.
Qed.
End Qzd4f.

Module Qzd50.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcc4 Qzcc1 Qzcb8 Qzcaf.
Import Qzcc2 Qzcc3 Qz54.
Import Qzcd0 Qzc01 Qzc05 Qzccc Qzcca Qz8f2.
Import Qzd4f Qzd1f.
Definition request_output_state {F}(s:state 64 F) bo arr idx :=
exists hp buf bs tab,heap_ptr_at s hp /\ FLOOKUP(globals s)sk_key=Some(ValWord buf) /\
88<=w2n buf /\w2n bo+88<=w2n arr /\output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] /\
owned_block_read_layout s hp bs tab (request_output_regions buf bo arr).
End Qzd50.

Module Qzd51.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1c3 Qz17c Qz318 Qz32a Qz3ad Qz6ad Qz876 Qz18 Qze1 Qz81 Qze3 Qz1e Qz6ac Qz600 Qz8e6 Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Example output_init_after_tail:
forallb(cut_entry tail_marker alloc_output_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker alloc_output_mark safe_before_init Qz1e.entry_call=true /\
before_cut tail_marker alloc_output_mark safe_before_init output_init=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_init_observer:
forallb(excluded_entry alloc_output_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_key_before_output {F}(start s:state 64 F) hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init s ->heap_ptr_at s hp ->
exists key,w2n key+64<=w2n hp /\forall p u,reached output_init s p u ->FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(initialized_tail_storage_key start st M Base Reach)as(key & Buf & Floor).
destruct(observed_output_floor alloc_output_mark initialized_attempt_tail st s output_init (w2n key+64)
output_init_observer C (proj1(proj2 initialized_tail_checked)) Floor Sub eq_refl)as(old & Ptr & Bound & Hi).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists key;split;[exact Bound|intros p u R];destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ C Stable (reached_trans _ _ _ _ _ _ Sub R)));exact Buf.
Qed.
End Qzd51.

Module Qzd52.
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
Import Qz6aa Qz877 Qz8ed Qz41a Qz6ac Qz18 Qz159.
Definition journal_capacity:N:=524288.
Definition journal_bytes:N:=journal_capacity*32.
Definition journal_globals g (buf log stop:word 64):=
FLOOKUP g(strlit "sk_buf")=Some(ValWord buf) /\FLOOKUP g(strlit "journal")=Some(ValWord log) /\
FLOOKUP g(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP g(strlit "heap_ptr")=Some(ValWord stop).
Lemma journal_tail_layout {F}(s t:state 64 F)buf ret:
mapped s ->heap_ptr_at s buf ->w2n buf<=w2n heap_limit ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->
exists log stop,journal_globals(globals t)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
Proof.
intros M H Hi Run;destruct(returning_sequence sk_alloc after_key_alloc s t ret eq_refl Run)as(a & Key & Rest).
set(log:=heap_next buf(n2w 64));destruct(allocate_global_layout s a (strlit "sk_buf")64 buf (proj1 M)H Hi eq_refl Key)as(Gap & Limit & _ & Ga);fold log in Gap,Limit,Ga.
destruct(returning_sequence (Assign Global(strlit "journal_cap")(Const(n2w journal_capacity))) _ a t ret eq_refl Rest)as(b & AssignCap & More).
change(evaluate(Assign Global(strlit "journal_cap")(Const(n2w journal_capacity)),a)=(None,b))in AssignCap.
rewrite evaluate_eqn in AssignCap;cbn[evaluate_body eval]in AssignCap;destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
set(b:=set_global(strlit "journal_cap")(ValWord(n2w journal_capacity))a)in *.
destruct(returning_sequence (allocated_global "journal"(Panop panLang.Mul[Var Global(strlit "journal_cap");Const(n2w 32)])) _ b t ret eq_refl More)as(c & Alloc & End).
assert(Cap:FLOOKUP(globals b)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(unfold b;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gl:globals b=(globals a |+ (strlit "journal_cap",ValWord(n2w journal_capacity))))by reflexivity.
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord log))by(rewrite Gl,Ga;repeat rewrite FLOOKUP_UPDATE;reflexivity).
assert(ConstAlloc:evaluate(allocate_global_bytes(strlit "journal")journal_bytes,b)=(None,c)).
{ unfold allocated_global in Alloc;unfold allocate_global_bytes;rewrite evaluate_eqn;rewrite evaluate_eqn in Alloc;cbn[evaluate_body extra.OPT_MMAP eval]in Alloc|-*;rewrite Cap in Alloc;exact Alloc. }
set(stop:=heap_next log(n2w journal_bytes));destruct(allocate_global_layout b c (strlit "journal")journal_bytes log (eq_trans(evaluate_code_invariant _ _ _ _ Key)(proj1 M)) Hb Limit eq_refl ConstAlloc)as(Span & Bound & _ & Gc);fold stop in Span,Bound,Gc.
destruct(returning_sequence (Assign Global(strlit "journal_n")(Const(n2w 0))) _ c t ret eq_refl End)as(d & N & Tail).
destruct(returning_sequence (Assign Global(strlit "ts")(Const(n2w 0))) _ d t ret eq_refl Tail)as(e & T & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _ <-.
rewrite evaluate_eqn in T,N;cbn[evaluate_body eval]in T,N;destruct(is_valid_value _ _ _ _)in T;[injection T as <-|discriminate T];destruct(is_valid_value _ _ _ _)in N;[injection N as <-|discriminate N].
exists log,stop;split;[|exact(conj Gap(conj Span Bound))].
unfold journal_globals;cbn[empty_locals set_locals set_global set_globals globals];rewrite Gc,Gl,Ga;repeat rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
End Qzd52.

Module Qzd53.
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
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz6ac Qz6ab Qz3ad Qze0 Qz320 Qz6aa Qz5ba Qz4f Qz159 Qz3ab Qz55 Qz17c Qz2f2 Qze1 Qz329 Qz2ac Qza1 Qz1c6 Qz609 Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd52 Qz877.
Theorem returned_initializer_journal {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf log stop,journal_globals(globals t)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
Proof.
intros M Base Site Run.
destruct(checked_prefix_path _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u & last & Path & At & _ & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(final & E & Eq).
rewrite Run in E;injection E as <-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached Qz1e.entry_call start sk_alloc u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(source_selected_heap sk_alloc_mark (proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u sk_alloc M Base (buffer_alloc_selected _ _) Here)
as(hp & H & _ & Lim & _).
destruct(journal_tail_layout u last hp ret (path_mapped _ _ _ _ M At) H Lim Body)as(log & stop & Facts).
exists hp,log,stop;exact Facts.
Qed.
End Qzd53.

Module Qzd54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c3 Qz3 Qz17c Qz32a Qz6ad Qzd52 Qz876 Qz18 Qze1 Qz81 Qz88f Qz3ab Qz330 Qzd53 Qz32b Qze3 Qz5 Qz1e Qzd51 Qz6ac Qz600 Qz890 Qz159 Qz173 Qz8f Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Theorem initialized_tail_journal {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start initialized_attempt_tail st ->
exists buf log stop,journal_globals(globals st)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(returned_initializer_journal start _ last v M Base E Run).
Qed.
Definition fixed_journal_global key:=keeps_key key after_init_name initialized_attempt_tail=true /\
forallb(Qz17c.entry_ok key after_init_name)(functions guestAst)=true.
Example journal_globals_fixed:fixed_journal_global(strlit "journal") /\fixed_journal_global(strlit "journal_cap").
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem journal_before_block_output {F}(start s:state 64 F) hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init s ->heap_ptr_at s hp ->
exists buf log,w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n hp /\
forall p u,reached output_init s p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals u)sk_key=Some(ValWord buf).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(initialized_tail_journal start st M Base Reach)as(buf & log & stop & (Sk & J & Cap & Ptr) & Gap & Low & Limit).
assert(Floor:allocated_through(w2n log+journal_bytes)(globals st))by(exists stop;auto).
destruct(observed_output_floor alloc_output_mark initialized_attempt_tail st s output_init (w2n log+journal_bytes)
output_init_observer C (proj1(proj2 initialized_tail_checked)) Floor Sub eq_refl)as(old & P & Bound & Hi).
unfold heap_ptr_at in H;rewrite H in P;injection P as <-.
exists buf,log;split;[exact Gap|split;[exact Bound|]];intros p u R.
pose proof(reached_trans _ _ _ _ _ _ Sub R)as Here.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals u)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ C Stable Here)). }
destruct journal_globals_fixed as[J0 Cap0];rewrite(Keep _ J0),(Keep _ Cap0).
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _);rewrite(Keep sk_key(conj Stable Table));auto.
Qed.
End Qzd54.

Module Qzd55.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb1 Qzcb2 Qz1c3 Qzcac Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Import Qz1bf Qza1 Qz1c1 Qz2f5 Qz4a Qz4f Qzc5e Qz184.
Import alignment.


Import Qzd51 Qzd22 Qzccc.
Example output_tail_keeps_record:
forallb(Qz17c.entry_ok (strlit "bo") outside_block_execution)(functions guestAst)=true /\
keeps_key(strlit "bo")outside_block_execution output_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_key_before_block_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists key bo bs,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n bo /\FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached Qz1e.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
destruct(storage_key_before_output start s bo M (declaration_base _ _ _ D) At (proj1 P))as(key & Order & Stable).
destruct Tab as(bs & tab & Bs & Slot & Lo & Fit & Top & Rest).
exists key,bo,bs;split;[exact(Stable _ _ R2)|].
assert(Ct:code t=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) E3) E4)).
split;[|split;[exact Order|split;[|lia]]].
- rewrite(proj2(reached_keeps_key _ _ (proj1 output_tail_keeps_record) _ _ _ _ Ct (proj2 output_tail_keeps_record) R4));exact Bo.
- rewrite(proj2(reached_keeps_key _ _ (proj1 Qzccc.block_pointer_after_init) _ _ _ _ Ct (eq_refl:keeps_key(strlit "bs")after_init_name output_tail=true) R4));exact Bs.
Qed.
End Qzd55.

Module Qzd56.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb1 Qzcb2 Qz1c3 Qzcac Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Import Qz1bf Qza1 Qz1c1 Qz2f5 Qz4a Qz4f Qzc5e Qz184.
Import alignment.


Import Qzd51 Qzd22 Qzccc.
Import Qzd54 Qzd52 Qzd55.
Theorem initialized_journal_before_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists key log bo,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals sys)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached Qz1e.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
destruct(journal_before_block_output start s bo M (declaration_base _ _ _ D) At (proj1 P))as(key & log & Order & Bound & Stable).
destruct(Stable _ _ R2)as(J & Cap & Sk).
assert(Ct:code t=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) E3) E4)).
exists key,log,bo;split;[exact Sk|split;[exact J|split;[exact Cap|split;[|exact(conj Order Bound)]]]].
rewrite(proj2(reached_keeps_key _ _ (proj1 output_tail_keeps_record) _ _ _ _ Ct (proj2 output_tail_keeps_record) R4));exact Bo.
Qed.
End Qzd56.

Module Qzd57.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcc4 Qzcc1 Qzcb8 Qzcaf.
Import Qzcc2 Qzcc3 Qz54.
Import Qzcd0 Qzc01 Qzc05 Qzccc Qzcca Qz8f2.
Import Qzd4f Qzd1f.
Import Qzd19 Qzd50 Qzd56 Qzd52.
Definition journal_output_regions key log bo arr b n:=request_output_regions key bo arr b n \/ (b=log /\n=journal_bytes).
Definition journal_output_state {F}(s:state 64 F)bo arr idx:=
exists hp key log bs tab,heap_ptr_at s hp /\FLOOKUP(globals s)sk_key=Some(ValWord key) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
88<=w2n key /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\
output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] /\owned_block_read_layout s hp bs tab (journal_output_regions key log bo arr).
Lemma journal_output_forget {F}(s:state 64 F)bo arr idx:journal_output_state s bo arr idx ->request_output_state s bo arr idx.
Proof.
intros(hp & key & log & bs & tab & H & Sk & J & Cap & Low & Before & End & Gap & Out & Rows).
exists hp,key,bs,tab;split;[exact H|split;[exact Sk|split;[exact Low|split;[exact Gap|split;[exact Out|]]]]].
exact(block_ownership_restrict _ _ _ _ _ _ (fun b n P=>or_introl P) Rows).
Qed.
Theorem beacon_journal_from_layout input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall b hdr bo arr,reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
block_output_layout b hdr bo ->w2n bo+88<=w2n arr ->output_fields b bo(w2n arr+128)[(56,arr);(64,n2w 0)] ->
exists first,reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\journal_output_state first bo arr(n2w 0).
Proof.
intros D start Cut U P b hdr bo arr Visit Next Layout Gap Out.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(direct_system_entry beacon_args after_beacon b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & Frame & Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:block_output_layout first hdr bo)by(change(block_output_layout(state_frame first)hdr bo);rewrite Frame;exact Layout).
assert(O:output_fields first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(output_fields(state_frame first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog & Low & Floor & Table).
destruct(initialized_system_key_address input ctxt s0 k first _ first D Root (reached_root _ _))as(bs & B & K).
pose proof Table as(q & tab & G & Slot & Sp & TabGap & Fit & _ & Tight & Empty);rewrite B in G;injection G as <-.
set(key:=block_key_address bs)in *.
assert(Initial:sponge_block_table first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp & H & Fits & High).
destruct(initialized_journal_before_output input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v & m & u & R & _ & Eq & _ & Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(path_clock_bound _ _ _ _ Reach);lia]) U P)as(key0 & log & bo0 & Sk & J & Cap & Bo0 & Before & Past).
rewrite K in Sk;injection Sk as <-;rewrite Bog in Bo0;injection Bo0 as <-.
assert(Own:exists bs' tab',owned_block_read_layout first hp bs' tab'(journal_output_regions key log bo arr)).
{ destruct(N.le_ge_cases(w2n key)(w2n hdr))as[Le|Le].
- apply(older_empty_block_owned first key hp _ Initial ltac:(lia));intros u n [[[-> _]|[[-> _]|[-> _]]]|[-> _]];lia.
- apply(older_empty_block_owned first hdr hp _ Table ltac:(lia));intros u n [[[-> _]|[[-> _]|[-> _]]]|[-> _]];lia. }
destruct Own as(q & t & Rows);pose proof(proj1 Rows)as Bq;rewrite B in Bq;injection Bq as <-.
exists first;split;[exact At|split;[exact Frame|split;[exact Which|]]].
assert(KeyLow:88<=w2n key)by lia.
exists hp,key,log,bs,t;exact(conj H(conj K(conj J(conj Cap(conj KeyLow(conj Before(conj Past(conj Gap(conj O Rows))))))))).
Qed.
End Qzd57.

Module Qzd58.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzc0b Qz8f2.
Theorem initialized_beacon_table_groups input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b hdr bo arr pl rows n bs,reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo /\w2n bo+88<=w2n arr /\output_fields b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables b bs /\installed_builder_regions b (w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_cleared_block_group input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & pl & rows & n & bs & At & From & Bo & Low & Room & P & O & Tab & Below & W & Zero & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(prepare_request_allocation s sys bo Ms F0 From)as(u & First & Ru & Fu).
destruct(publish_request_array u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v & arr & Second & Rv & Gap & Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(request_array_reaches_builder v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb & Third & Rb & Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(prefix_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(old_input_frame s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:initial_block_tables b bs).
{ apply(initial_block_tables_frame s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(same_builder_initialization s b bb (proj1 Ms) B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout;pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(returning_builder_regions _ _ _ Mb A (proj1(proj2(proj2 Fb))) H)as(Builder & lo & Limit & Pt & Bt & Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with installed_builder_regions ?st _=>set(post:=st)in * end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(old_input_frame b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:initial_block_tables post bs)by(apply(initial_block_tables_frame b post bs Gb Dom);intros;apply Kt;lia).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qzd58.

Module Qzd59.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Theorem first_beacon_table_groups input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b first (hdr:word 64) bo arr pl rows n bs,reached Qz1e.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\w2n hdr<=w2n bo /\initial_block_tables first bs /\installed_builder_regions first (w2n arr+128).
Proof.
intros D start Sys Cut U P.
destruct(initialized_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)as(b & hdr & bo & arr & pl & rows & n & bs & Visit & Next & Layout & Gap & Out & W & KeyEnd & Group & Builder).
destruct(beacon_journal_from_layout input ctxt s0 k sys lower D Cut U P b hdr bo arr Visit Next Layout Gap Out)as(first & At & Frame & Which & J).
exists b,first,hdr,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact KeyEnd|split;[exact(proj1(proj2 Layout))|]]]]]]]].
change(initial_block_tables(state_frame first)bs /\installed_builder_regions(state_frame first)(w2n arr+128));rewrite Frame;exact(conj Group Builder).
Qed.
End Qzd59.

Module Qzd5a.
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
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz515 Qz676.


Import Qzcb4 Qz6a5 Qz6a6 Qz8c5 Qz6a4 Qz385 Qz63.
Import Qz693 Qz5ba.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Import Qz6aa Qz1c6 Qz4d Qz9f.
Import Qzcb5 Qzcb6 Qz17c Qz6a3.
Import Qzcb7 Qz5ac.
Lemma builder_extent {F}(s:state 64 F) rows buf:
forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rs IH];intros lo H;[exact H|destruct H as(hi & _ & R & _ & H);specialize(IH hi H);lia]. Qed.
Lemma builder_table_at {F}(s:state 64 F)lo buf rows row:
initialized_builder_tables s lo buf rows ->List.In row rows ->
exists tab last,FLOOKUP(globals s)(builder_name row)=Some(ValWord tab) /\w2n lo<=w2n tab /\w2n tab+88<=w2n last<=w2n buf /\
empty_owned_table s last tab(builder_size row)(builder_stride row)no_segments.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Init In;[contradiction|].
destruct Init as(hi & Root & Room & New & More).
destruct In as[<-|In].
- exists lo,hi;split;[exact Root|split;[lia|split;[pose proof(builder_extent s rs buf hi More);lia|exact New]]].
- destruct(IH hi More In) as(tab & last & R & L & Bound & E).
exists tab,last;split;[exact R|split;[lia|auto]].
Qed.
Definition with_builder_buffer (regions:word 64->N->Prop)(buf b:word 64)n:=regions b n \/(b=buf /\n=64).


Lemma builder_query_covered regions buf size:
size<=60 ->aligned 3 buf ->w2n buf+64<=dimword 64 ->
forall a,query_words buf size a ->exists b n,with_builder_buffer regions buf b n /\contained_word b n a.
Proof.
intros Limit A Fits a (j & J & ->);exists buf,64;split;[right;auto|].
unfold contained_word;rewrite(query_cell_address buf size j ltac:(lia) J).
apply aligned_w2n in A;change(w2n buf mod 8=0) in A.
pose proof(N.div_mod (w2n buf) 8 ltac:(discriminate));lia.
Qed.
End Qzd5a.

Module Qzd5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz16b Qz158 Qz672 Qz189 Qz184.
Import Qzc06.
Import Qzc07.
Import Qzc01 Qz6a5 Qz676.
Import Qzc08 Qzc09.
Lemma same_table_members {F}(s:state 64 F) hp owns xs ys:
(forall r,List.In r ys ->List.In r xs) ->instance_group s hp owns xs ->instance_group s hp owns ys.
Proof. intros In (A & B);split;[intros r I;exact(A _ (In _ I))|intros r q I J;exact(B _ _ (In _ I)(In _ J))]. Qed.
Lemma group_data_frame {F}(s t:state 64 F) hp stop owns rows:
instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
instance_group t stop owns rows.
Proof.
intros(Items & Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(table_contents_frame s t hp stop _ _ _ (table_lanes r)_ Rep Grow Width eq_refl Dom Byte (fun b n a=>W r b n a In)).
Qed.
Lemma group_older_frame {F}(s t:state 64 F)hp stop owns rows:
instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall b n,owns b n ->~(w2n b<=w2n a<w2n b+n)) ->memory t a=memory s a) ->
instance_group t stop owns rows.
Proof.
intros Gr Grow D B W;apply(group_data_frame s t hp stop owns rows Gr Grow D B);intros r seg bytes a In S [Lo Hi].
destruct(proj1 Gr r In)as(Ready & Away);destruct(instance_span s hp r seg bytes Ready S)as(_ & End).
apply W;[lia|intros b n O;destruct(Away b n seg bytes O S);lia].
Qed.
End Qzd5b.

Module Qzd5c.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma ordered_addresses_distinct {F}(s:state 64 F)hi items:forall lo,
ordered_instances s lo hi items ->List.NoDup(map table_address items).
Proof.
induction items as[|r rs IH];intros lo H;[constructor|];destruct H as(stop & Low & End & Ready & More).
constructor;[|exact(IH stop More)];intro InR;apply in_map_iff in InR as(q & Same & Q).
destruct(ordered_instance_range _ _ _ _ q More Q)as(limit & Bound & _);rewrite Same in Bound;lia.
Qed.
Lemma transaction_addresses_distinct {F}(s t:state 64 F)hp stop owns old fresh:
instance_group s hp owns old ->List.NoDup(map table_address old) ->
w2n hp<=w2n(heap_next hp(n2w 72)) ->ordered_instances t (heap_next hp(n2w 72)) stop fresh ->
List.NoDup(map table_address(old++fresh)).
Proof.
intros G ND Next R;rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(ordered_addresses_distinct _ _ _ _ R).
intros addr InO InN;apply in_map_iff in InO as(p & <- & P);apply in_map_iff in InN as(q & Eq & Q).
destruct(ordered_instance_range _ _ _ _ q R Q)as(limit & Bound & _);rewrite Eq in Bound.
pose proof(proj1(proj1 G p P))as Ready.
assert(Seg:instance_segments p(table_address p)88)by(left;auto).
destruct(instance_span s hp p _ _ Ready Seg);lia.
Qed.
End Qzd5c.

Module Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.
Import Qz8b7.
Definition withdrawal_block_regions (bs pl rows n log bo arr:word 64)(region:builder_region)(hp b:word 64)(len:N):Prop:=
(b=bs /\len=80) \/(b=pl /\len=64) \/(b=rows /\len=44*w2n n /\0<w2n n) \/
journal_output_regions(block_key_address bs)log bo arr b len \/(b=builder_base region /\len=w2n(builder_end region hp)-w2n(builder_base region)) \/(b=n2w 88 /\len=w2n bs+80-88).
Definition prepared_block_tables {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log builder buf items,heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
initialized_builder_tables s builder buf builder_rows /\w2n arr+128<=w2n builder /\w2n buf+64<=w2n hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr builder hp)items /\
List.NoDup(map table_address items) /\forall b len,withdrawal_block_regions bs pl rows n log bo arr builder hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Theorem prepare_block_instances {F}(caller s:state 64 F)(hdr:word 64) bs pl rows n bo arr:
state_frame s=state_frame caller ->withdrawal_inputs caller pl rows n bs ->initial_block_tables s bs ->
w2n(block_key_address bs)+64<=w2n hdr ->w2n hdr<=w2n bo ->
Qzcca.installed_key_address s ->journal_output_state s bo arr(n2w 0) ->installed_builder_regions s(w2n arr+128) ->
prepared_block_tables s bs pl rows n bo arr.
Proof.
intros Frame (_ & Bs & Pl0 & PlHi & Rows0 & RowsHi & _) (Start & RecEnd & Records) Room Hdr
(owner & G & K) (hp & key & log & owner' & tab & H & Sk & J & Cap & KeyLow & KeyLog & LogBo & BoArr & Fields & Table)
(builder & buf & stop & ArrBuilder & Stop & Al & Space & Buf & Builders).
change(FLOOKUP(globals(state_frame s))(strlit "bs")=Some(ValWord owner))in G;rewrite Frame in G;
change(FLOOKUP(globals caller)(strlit "bs")=Some(ValWord owner))in G;rewrite Bs in G;injection G as <-.
rewrite K in Sk;injection Sk as <-. unfold heap_ptr_at in Stop;rewrite H in Stop;injection Stop as <-.
assert(Base:sourceBase<=w2n bs)by lia.
destruct(record_instances s bs (block_key_address bs) (block_rows++[account_index_table]) (heap_next bs(n2w 80)) ltac:(lia) block_row_compatible Records)
as(items & Rep & Layout).
pose proof(builder_extent s builder_rows buf builder Builders)as BuilderEnd.
exists hp,log,builder,buf,items;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Builders|split;[exact ArrBuilder|split;[lia|split;[exact Rep|]]]]]]].
split.
- apply(ordered_instance_group s (heap_next bs(n2w 80)) (block_key_address bs) hp items _ Layout ltac:(lia)).
intros b len [(-> & ->)|[(-> & ->)|[(-> & -> & _)|[Region|[(-> & ->)|(-> & ->)]]]]];change (w2n(n2w 88:word 64)) with 88 in *;cbn[builder_base builder_end] in *;try(left;lia);try(right;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold journal_bytes,journal_capacity in *;intuition lia.
- split;[exact(ordered_addresses_distinct _ _ _ _ Layout)|]. intros b len [(-> & ->)|[(-> & ->)|[(-> & -> & Pos)|[Region|[(-> & ->)|(-> & ->)]]]]];change (w2n(n2w 88:word 64)) with 88 in *;cbn[builder_base builder_end] in *;try(unfold sourceBase in *;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold journal_bytes,journal_capacity in *;intuition lia.
Qed.
End Qzd5d.

Module Qzd5e.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Definition plus_tx_record (owns:word 64->N->Prop) (tx b:word 64)(n:N):Prop:=owns b n \/(b=tx /\n=72).
Theorem extend_by_transaction {F}(s t:state 64 F) hp stop owns old fresh:
instance_group s hp owns old ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
w2n hp+72<=w2n(heap_next hp(n2w 72)) ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
ordered_instances t (heap_next hp(n2w 72)) stop fresh ->
instance_group t stop(plus_tx_record owns hp)(old++fresh).
Proof.
intros G Limit Step Grow Dom Byte Mem Rows.
assert(Old:instance_group t stop owns old).
{ apply(group_data_frame s t hp stop owns old G Grow Dom Byte);intros r b n a InR Seg [A E].
destruct(proj1 G r InR)as(Ready & Sep);destruct Ready as(Base & W & Wide & Contents).
destruct(table_contents_segments _ _ _ _ _ _ Contents Base Wide b n Seg)as(Low & _ & High);apply Mem;lia. }
assert(Span:forall r b n,List.In r old ->instance_segments r b n ->w2n b+n<=w2n hp).
{ intros r b n InR Seg;exact(proj2(instance_span s hp r b n (proj1(proj1 G r InR)) Seg)). }
assert(New:instance_group t stop(plus_tx_record owns hp)fresh).
{ apply(ordered_instance_group t (heap_next hp(n2w 72)) stop stop fresh _ Rows (N.le_refl _)).
intros b n [O|(-> & ->)];left;[specialize(Limit b n O);lia|exact Step]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->apart_from(instance_segments r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(ordered_instance_range _ _ _ _ q Rows J)as(top & Low & End & Ready);
pose proof(proj1(instance_span t top q c k Ready Y));left;lia. }
split.
- intros r InR;apply in_app_or in InR as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready & Sep);split;[exact Ready|].
intros b n c k [O|(-> & ->)] Seg;[exact(Sep _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
- intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
+ exact(proj2 Old r q I J Ne).
+ exact(apart_instances r q (Cross r q I J)).
+ exact(Cross q r J I).
+ exact(proj2 New r q I J Ne).
Qed.
End Qzd5e.

Module Qzd5f.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Theorem set_group_member {F}(s t:state 64 F)hp owns prefix r suffix key value ret:
instance_group s hp owns(prefix++r::suffix) ->List.NoDup(map table_address (prefix++r::suffix)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns (prefix++suffix) b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(prefix++replace_arrays r new::suffix) /\
forall b n a,other_segments owns (prefix++suffix) b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros G Unique Bounds Query Fit H Al High M T K V Run.
assert(Front:instance_group s hp owns(r::prefix++suffix)).
{ apply(same_table_members s hp owns (prefix++r::suffix));[intros q X;apply middle_members;exact X|exact G]. }
assert(Ne:forall q,List.In q(prefix++suffix) ->table_address r<>table_address q).
{ intros q Q Eq;rewrite map_app in Unique;cbn[map] in Unique.
pose proof(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique)as N.
apply N;rewrite <-map_app,Eq;apply in_map;exact Q. }
destruct(insert_in_table_group s t hp owns r (prefix++suffix) key value ret Front Ne Bounds Query Fit H Al High M T K V Run)
as(stop & new & P & A & Span & Group & Frame).
exists stop,new;split;[exact P|split;[exact A|split;[exact Span|split;[|exact Frame]]]].
apply(same_table_members t stop owns(replace_arrays r new::prefix++suffix));[intros q Q;apply middle_members;exact Q|exact Group].
Qed.
End Qzd5f.

Module Qzd60.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Definition table_bindings_frame {F}(s t:state 64 F) base width:=
memaddrs t=memaddrs s /\forall a,contained_word base width a ->memory t a=memory s a.
Lemma transfer_table_bindings {F}(s t:state 64 F)base rows items width:
w2n base+width<=dimword 64 ->(forall row,List.In row rows ->record_offset row+8<=width) ->
table_bindings_frame s t base width ->List.Forall2(represents_block_row s base)rows items ->
List.Forall2(represents_block_row t base)rows items.
Proof.
intros Fit Sizes (Dom & Keep) B;induction B as[|row item more tail Entry Rest IH];[constructor|constructor].
- destruct Entry as((D & W) & Len & Str);split;[split;[rewrite Dom;exact D|]|exact(conj Len Str)].
unfold gas_cell;rewrite Keep;[exact W|unfold contained_word;specialize(Sizes row(or_introl eq_refl));rewrite frame_slot_offset;lia].
- apply IH;intros r I;apply Sizes;now right.
Qed.
Lemma preblock_query_covered bs pl rows n log bo arr builder tx key width:
96<=w2n key ->w2n key+width<=w2n bs ->w2n bs+80<=dimword 64 ->
forall a,query_words key width a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a.
Proof.
intros Low End Fit cell(j & J & ->);exists(n2w 88),(w2n bs+80-88);split.
- left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;rewrite(query_cell_address key width j)by lia;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma row_binding_member {F}(s:state 64 F) base specs items row:
List.Forall2(represents_block_row s base)specs items ->List.In row specs ->
exists pre r post,items=pre++r::post /\represents_block_row s base row r.
Proof.
intros H;induction H as[|q item rs tail B H IH];intros InR;[contradiction|].
destruct InR as[<-|InR];[exists [],item,tail;auto|].
destruct(IH InR)as(pre & r & post & -> & K);exists(item::pre),r,post;auto.
Qed.
Lemma updated_row_bindings {F}(s:state 64 F)base specs pre r post a:
List.Forall2(represents_block_row s base)specs(pre++r::post) ->
List.Forall2(represents_block_row s base)specs(pre++replace_arrays r a::post).
Proof.
revert specs;induction pre as[|item ps IH];intros specs B;inversion B;subst;constructor;auto.
Qed.
End Qzd60.

Module Qzd61.
Import Qz150.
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
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import extra.
Import Qzacc Qz6a4 Qz64a Qz54 Qz4f9.
Import alignment.
Import Qzacd Qz677 Qz6a5 Qz184 Qz159 Qz67 Qz631 Qz676.
Definition warm_final_fields:=match warm_storage_binding with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route system_route_mark warm_final_fields.
Lemma storage_constructor_shape:warm_storage_binding=DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)warm_final_fields /\warm_storage_steps=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.

Import Qz5d5 Qz330 Qz31b.
Import SourceSemantics.
Import Qzace Qz676.
Lemma warm_storage_pair {F}(s last:state 64 F)msg tab ak:
warm_owner s msg tab ak ->sourceBase<=w2n tab ->follows_route warm_storage_steps warm_storage_binding s system_route last ->
exists u stop,created_table u ak stop 52 56 /\empty_owned_table u ak tab 20 24 no_segments /\
has_word u(strlit "ak")ak /\has_word u(strlit "m")msg /\follows_route warm_final_steps warm_final_fields u system_route last.
Proof.
intros Own Low Route;pose proof Own as(M & Msg & Field & Before & Heap & Al & Room & Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q & u & [= <-] & Edge & Rest).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(returned_record_constructor ent fin ak 52 56 4 _ M Heap ltac:(lia) (proj2 Room) Al eq_refl eq_refl eq_refl B)as(-> & stop & H & Align & Range & New);
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[exact(conj H(conj Align(conj Range New)))|split;[|split;[apply bind_same|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact Rest]]]];
apply(empty_header_transport s u ak ak tab 20 24 no_segments Empty (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ B)));
intros off Fit;unfold gas_cell;exact(fresh_table_keeps_cell ent fin ak _ (tab+n2w off)%w M Heap (proj2 Room) ltac:(pose proof(proj1 Room);rewrite frame_slot_offset by(pose proof(w2n_lt ak);lia);lia) B) end end end.
Qed.
Lemma warm_pair_at_wrapper {F}(s last:state 64 F)msg tab ak stop:
created_table s ak stop 52 56 ->empty_owned_table s ak tab 20 24 no_segments ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->
has_word s(strlit "ak")ak ->has_word s(strlit "m")msg ->follows_route warm_final_steps warm_final_fields s system_route last ->
created_table last ak stop 52 56 /\empty_owned_table last ak tab 20 24 no_segments.
Proof.
intros (H & Al & Room & New) Old Low Gap Ak Msg Route.
rewrite(proj1 warm_final_shape),(proj2 warm_final_shape)in Route.
destruct Route as(q & u & [= <-] & E & q2 & z & [= <-] & Sk & _ & <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(store_keeps_bindings _ _ _ _ W)as(L & G).
destruct(stored_scalar s _ _ (Var Local(strlit "ak")) _ (panSem.Word ak)(increment_eval s _ msg(n2w 160)Msg) Ak W)as(Access & Written & Same).
assert(Keep:forall base, w2n msg+176<=w2n base ->w2n base+88<=w2n stop ->forall off,off<=80 ->gas_cell u base off=gas_cell s base off).
{ intros base BTop End off Size;unfold gas_cell;apply Same;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia. }
split;[split;[unfold heap_ptr_at;rewrite G;exact H|split;[exact Al|split;[exact Room|]]]|].
- apply(empty_header_transport s u stop stop ak 52 56 no_segments New (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
- apply(empty_header_transport s u ak ak tab 20 24 no_segments Old (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
Qed.
Theorem initialized_warm_pair input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start system_route last ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock last ->has_word last(strlit "m")msg ->
exists tab ak stop,leaf_table_slot last msg 152 tab /\leaf_table_slot last msg 160 ak /\sourceBase<=w2n tab /\
w2n msg+176<=w2n tab /\w2n tab+88<=w2n ak /\empty_owned_table last ak tab 20 24 no_segments /\created_table last ak stop 52 56.
Proof.
intros D start Site U P Time Msg.
destruct(published_system_warm_table last msg (reached_system_warm_table input ctxt s0 k last msg lower D Site U P Time Msg) Msg)
as(s & tab & ak & M & W & Slot & Base & Low & New & Route).
assert(Init:warm_owner s msg tab ak)by(exact(conj M(conj W(conj Slot(conj Low New))))).
destruct(warm_storage_pair s last msg tab ak Init Base Route)as(z & stop & Storage & Old & Ak & Zmsg & Rest).
assert(Gap:w2n tab+88<=w2n ak)by exact(proj1(proj1(proj2(proj2 New)))).
destruct(warm_pair_at_wrapper z last msg tab ak stop Storage Old Low Gap Ak Zmsg Rest)as(Final & Other).
destruct(warm_owner_after_storage s last msg tab ak Init Base Route)as(u & bound & Own & Key & Ext & End).
destruct(warm_owner_at_wrapper u last msg tab bound ak Own Key End)as((_ & _ & Field & _) & Pub).
exists tab,ak,stop;exact(conj Field(conj Pub(conj Base(conj Low(conj Gap(conj Other Final)))))).
Qed.
End Qzd61.

Module Qzd62.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Definition add_interval (owns:word 64->N->Prop)(lo hi b:word 64)n:=owns b n \/(b=lo /\n=w2n hi-w2n lo).
Lemma extend_ordered_tables {F}(s t:state 64 F)hp first stop owns old fresh:
instance_group s hp owns old ->List.NoDup(map table_address old) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
w2n hp<=w2n first ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->ordered_instances t first stop fresh ->
instance_group t stop(add_interval owns hp first)(old++fresh) /\List.NoDup(map table_address(old++fresh)).
Proof.
intros G ND Bound Lo Dom Byte Mem Rows;pose proof(ordered_extent _ _ _ _ Rows)as End.
assert(Span:forall r b n,List.In r old ->instance_segments r b n ->w2n b+n<=w2n hp)
by(intros r b n I Sg;exact(proj2(instance_span s hp r b n (proj1(proj1 G r I))Sg))).
assert(Old:instance_group t stop owns old).
{ apply(group_data_frame s t hp stop owns old G ltac:(lia) Dom Byte);intros r b n a I Seg [L E];specialize(Span r b n I Seg);apply Mem;lia. }
assert(New:instance_group t stop(add_interval owns hp first)fresh).
{ apply(ordered_instance_group t first stop stop fresh _ Rows (N.le_refl _)).
intros b n [O|(-> & ->)];left;[specialize(Bound b n O);lia|lia]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->apart_from(instance_segments r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(ordered_instance_range _ _ _ _ q Rows J)as(top & Low & E & Ready).
pose proof(proj1(instance_span t top q c k Ready Y));left;lia. }
split.
- split.
+ intros r R;apply in_app_or in R as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready & Apart);split;[exact Ready|].
intros b n c k [O|(-> & ->)] Seg;[exact(Apart _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
+ intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
* exact(proj2 Old r q I J Ne).
* exact(apart_instances r q (Cross r q I J)).
* exact(Cross q r J I).
* exact(proj2 New r q I J Ne).
- rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(ordered_addresses_distinct _ _ _ _ Rows).
intros addr InO InN;apply in_map_iff in InO as(p & <- & P);apply in_map_iff in InN as(q & Eq & Q).
destruct(ordered_instance_range _ _ _ _ q Rows Q)as(limit & Lower & _);rewrite Eq in Lower.
specialize(Span p (table_address p)88 P ltac:(left;split;reflexivity));lia.
Qed.
End Qzd62.

Module Qzd63.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzd5d Qzd5e Qzce0 Qz8cb Qzc06 Qz6a8.
Import alignment.
Import Qzd5c.
Lemma block_bindings_older {F}(s t:state 64 F)bs hp items:
88<=w2n bs ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->older_words s t hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items.
Proof.
intros Low End Dom Cells H;set(rs:=block_rows++[account_index_table])in *.
assert(B:forall row,List.In row rs ->record_offset row+8<=80).
{ unfold rs;intros row InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
clearbody rs;induction H as[|r item rs items Pair Tail IH];[constructor|constructor].
- destruct Pair as((D & Slot) & Size & Str);split;[split;[rewrite Dom;exact D|]|exact(conj Size Str)].
specialize(B r(or_introl eq_refl));unfold gas_cell;rewrite Cells;[exact Slot| |];rewrite frame_slot_offset;pose proof(w2n_lt hp);lia.
- apply IH;intros r' InR;apply B;now right.
Qed.
Theorem fresh_block_transaction_instances {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->prepared_block_tables s bs pl rows n bo arr ->
exists hp stop log builder old fresh,heap_ptr_at s hp /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row t hp)tx_rows fresh /\
List.NoDup(map table_address(old++fresh)) /\instance_group t stop(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder hp)hp)(old++fresh) /\
w2n bs+80<=w2n hp /\w2n hp+72<=w2n stop /\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder hp)hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0 (hp & log & builder & buf & old & H & J & Buf & Builders & ArrBuilder & Space & Bind & Group & Unique & Bounds).
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists hp,stop,log,builder,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bind).
- split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Group Unique ltac:(lia) Layout)|].
split.
+ apply(extend_by_transaction s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+ split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
End Qzd63.

Module Qzd64.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzd5d Qzd5e Qzce0 Qz8cb Qzc06 Qz6a8.
Import alignment.
Import Qzd5c.
Import Qzd63.
Definition active_block_transaction_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
exists hp old fresh,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\w2n bs+80<=w2n tx /\w2n tx+72<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.NoDup(map table_address(old++fresh)) /\instance_group s hp owns(old++fresh) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
Theorem returning_fresh_table_group {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables s bs pl rows n bo arr ->exists tx log builder,active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(fresh_block_transaction_instances start s t lower bs pl rows n bo arr M Base At U P Cut Run Low Init)
as(tx & hp & log & builder & old & fresh & _ & Ts & Hp & Al & Hi & Block & Tx & Unique & Group & Bfit & Tfit & G & Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,log,builder,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.
End Qzd64.

Module Qzd65.
Import Qz8b7.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Definition message_table_regions bs pl rows n bo arr tx log builder fence first:=
add_interval(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)fence first.
Definition active_message_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
exists hp old fresh warm,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma install_message_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s fence ->w2n fence<=w2n msg ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
leaf_table_slot t msg 152 first ->leaf_table_slot t msg 160 ak ->sourceBase<=w2n first ->w2n msg+176<=w2n first ->
w2n first+88<=w2n ak ->empty_owned_table t ak first 20 24 no_segments ->created_table t ak stop 52 56 ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & H & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & ND & Gr & Bounds) Ptr Fence Dom Byte Keep BG TG One Two Low Msg Gap E1 (Stop & An & Room & E2).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
set(a:=Build_record_table 152 20 24 4);set(k:=Build_record_table 160 52 56 4).
assert(Ca:row_compatible a)by(unfold a,row_compatible,table_key_width;cbn;intuition (vm_compute;congruence)).
assert(Ck:row_compatible k)by(unfold k,row_compatible,table_key_width;cbn;intuition (vm_compute;congruence)).
destruct(empty_row_instance t first ak a Low Ca E1)as(r & Ar & Sr & Wr & Ready).
destruct(empty_row_instance t ak stop k ltac:(lia) Ck E2)as(q & Aq & Sq & Wq & Ready2).
assert(Ord:ordered_instances t first stop[r;q]).
{ exists ak;rewrite Ar;split;[lia|split;[exact Gap|split;[exact Ready|]]].
exists stop;rewrite Aq;split;[lia|split;[exact(proj1 Room)|split;[exact Ready2|apply N.le_refl]]]. }
destruct(extend_ordered_tables s t fence first stop _ (old++fresh)[r;q] Gr ND (fun b len O=>proj2(proj2(Bounds b len O))) ltac:(lia) Dom Byte Keep Ord)as(Group & Unique).
exists stop,old,fresh,[r;q];split;[exact Stop|split;[exact An|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Fence|split;[exact Msg|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* change(List.Forall2(represents_block_row t msg)[a;k][r;q]);constructor;[unfold represents_block_row;rewrite Ar;auto|constructor;[unfold represents_block_row;rewrite Aq;auto|constructor]].
* split;[exact Group|split;[exact Unique|]].
intros b len [O|(-> & ->)];[specialize(Bounds b len O);lia|].
assert(Base:88<=w2n bs)by(exact(proj1(Bounds bs 80 (or_introl(or_introl(conj eq_refl eq_refl))))));lia.
Qed.
End Qzd65.

Module Qzd66.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Definition message_tables_owning {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=
exists hp old fresh warm,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma reserve_message_buffer {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp+24<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first(add_interval owns hp stop).
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* destruct(extend_ordered_tables s t hp stop stop owns ((old++fresh)++warm) [] Gr Unique (fun b n O=>proj2(proj2(Bounds b n O))) ltac:(lia) Dom Byte Keep ltac:(cbn;lia))as(G & _).
rewrite app_nil_r in G;split;[exact G|split;[exact Unique|]].
intros b l [O|(-> & ->)];[specialize(Bounds b l O);lia|lia].
Qed.
End Qzd66.

Module Qzd67.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfd Qz9d Qzc Qz10 Qz84 Qzcb Qz147 Qz152 Qz14a Qz153 Qz8c Qzd4.
Import Qz159 Qz4f.
Record deposit_buffer_bounds (floor base used cap hp:word 64):Prop:={
deposit_base_above_floor:w2n floor<=w2n base;
deposit_used_within_capacity:w2n used<=w2n cap;
deposit_capacity_allocated:w2n base+w2n cap<=w2n hp;
deposit_heap_bounded:w2n hp<=w2n heap_limit
}.
Definition next_deposit_size (used:word 64):=(used+n2w 192)%w.
Definition next_deposit_capacity (cap:word 64):=(cap*n2w 2+n2w 1024)%w.
Lemma deposit_amounts_exact floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->
w2n(next_deposit_size used)=w2n used+192 /\w2n(next_deposit_capacity cap)=2*w2n cap+1024.
Proof.
intros[F U C Top];change(w2n hp<=2952790016)in Top.
unfold next_deposit_size,next_deposit_capacity,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 192:word 64))with 192;change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1024:word 64))with 1024.
change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma deposit_bounds_grow floor base used cap hp next:
deposit_buffer_bounds floor base used cap hp ->w2n hp+w2n(next_deposit_capacity cap)<=w2n next ->w2n next<=w2n heap_limit ->
deposit_buffer_bounds floor hp used(next_deposit_capacity cap)next /\ w2n(next_deposit_size used)<=w2n(next_deposit_capacity cap).
Proof.
intros Inv Room Bound;destruct(deposit_amounts_exact _ _ _ _ _ Inv)as(Sz & Capacity);destruct Inv;split;[constructor|];lia.
Qed.
Lemma deposit_bounds_append floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->
w2n(next_deposit_size used)<=w2n cap ->
let dst:=(base+used)%w in w2n dst=w2n base+w2n used /\w2n floor<=w2n dst /\w2n dst+192<=w2n hp /\
deposit_buffer_bounds floor base(next_deposit_size used)cap hp.
Proof.
intros Inv Room dst;destruct(deposit_amounts_exact _ _ _ _ _ Inv)as(Sz & Capacity);destruct Inv.
assert(Addr:w2n dst=w2n base+w2n used)by(unfold dst,word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
split;[exact Addr|split;[lia|split;[lia|constructor;lia]]].
Qed.
End Qzd67.

Module Qzd68.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Lemma fresh_transaction_request_output {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->88<=w2n bo ->request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros M B At U P Time Run BoLow (hp & buf & bs & tab & H & Sk & Low & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(reached_fresh_tx_records start s t M B At Run)as(owner & stop & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
exists stop,buf,bs,tab;split;[exact Q|split;[rewrite(run_keeps_key _ _ Stable (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key sk_key after_init_name Qz8c7.fresh_tx_call=true) _ _ Run);exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo & Ends & (base & Pr & Fits & Hi) & Cells);rewrite H in Pr;injection Pr as <-.
split;[rewrite(run_keeps_key _ _ (proj1 output_tail_keeps_record) (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key(strlit "bo")outside_block_execution Qz8c7.fresh_tx_call=true) _ _ Run);exact Bo|split;[exact Ends|split]].
+ exists stop;split;[exact Q|lia].
+ intros j v Member;destruct(Cells _ _ Member)as(Size & Dom & W);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
destruct Frame as(_ & _ & _ & Keep);unfold gas_cell;rewrite Keep;[exact W| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(enlarge_block_cap t hp stop bs tab _);[exact(prefix_keeps_owned_block s t hp hp bs tab _ Frame (N.le_refl _) Rows)|lia].
Qed.
End Qzd68.

Module Qzd69.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz95a Qz95b Qz95e Qz4f Qz159 Qz40 Qz1c.
Import Qzd47 Qzaf0 Qz1c6 Qzce2 Qzc02 Qz1.
Import Qz173 Qzd48 Qz184 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzc01 Qzcd0 Qzcd1 Qz1e Qz81 Qze1 Qz8f Qz890 Qz2ac Qzd4e.
Import Qzd4f Qzd50 Qzc05.
Import Qzd67 Qz4a Qzd4 Qzd1f Qzcd7.
Import Qzd68 Qz8c7 Qz31b Qz5d5.
Import SourceSemantics Parameters.

Import lemmas.
Lemma allocated_output_lower {F}(s:state 64 F) bo arr idx:
mapped s ->request_output_state s bo arr idx ->88<=w2n bo.
Proof.
intros M(hp & buf & bs & tab & Pt & K & Low & Gap & (Bo & End & (h & P & Fits & Hi) & Cells) & Rows).
destruct(Cells 56 arr (or_introl eq_refl))as(_ & D & W);rewrite(proj2 M)in D.
assert(Addr:w2n(bo+n2w 56)%w=w2n bo+56)by(apply frame_slot_offset;pose proof(w2n_lt h);lia).
unfold ordinaryDomain in D;apply pan_globalsProof.in_addresses in D as(i & E & Range).
change(i<3888119741)in Range;change((bo+n2w 56)%w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
apply(f_equal w2n)in E;rewrite Addr,word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in E;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma reached_fresh_request_output {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof. intros M B At U P Cut Run O;exact(fresh_transaction_request_output start s t lower bo arr idx M B At U P Cut Run (allocated_output_lower _ _ _ _ (path_mapped _ _ _ _ M At)O) O). Qed.
End Qzd69.

Module Qzd6a.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Local Abbreviation find_body:=(function_body guestFn_htab_find_leaf).
Lemma empty_get_returns_value {F}(s t:state 64 F) tab key ret:
code s=guest_table ->FLOOKUP(locals s)(strlit "key")=Some key ->has_word s(strlit "t")tab ->
root_known_empty s tab ->evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x) in * end.
pose proof(empty_lookup_returns en z tab v eq_refl Empty Call) as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x) in * end.
assert(L:has_word cont(strlit "leaf")(n2w 0)) by(unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;
cbn [evaluate_body eval] in Tail;rewrite L in Tail.
change(evaluate(panLang.Return lookup_missing,cont)=(Some(panSem.Return ret),u)) in Tail || idtac.
rewrite(evaluate_eqn(panLang.Return _)) in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u)) in Tail.
now injection Tail.
Qed.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Definition empty_transaction_storage {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\leaf_table_slot s ts 32 tab /\root_known_empty s tab.
Lemma destroy_storage_empty_frame {F}(s t:state 64 F) ret:
mapped s ->empty_transaction_storage s ->evaluate(destroy,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros M(ts & tab & Ts & (Slot & Stored) & Empty) Run.
change destroy with(Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 32)]))
(match destroy with Dec _ _ _ q=>q|_=>Skip end))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & LoadedValue & Tail & ->).
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One (ts+(n2w 32+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold gas_cell in Stored;rewrite Stored in LoadedValue;injection LoadedValue as <-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in *.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & old & z & fin & A & L & Get & Rest & ->).
change(extra.OPT_MMAP(eval entry)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply bind_same);rewrite T in A.
destruct(eval entry(Var Local(strlit "addr")))as[a|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof L as LL;change(lookup_code(code s)(strlit "htab_get")[ValWord tab;a]=Some(pc,(ls,rt)))in LL;rewrite(proj1 M)in LL;pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) [ValWord tab;a]pc ls rt LL (set_locals ls(dec_clock entry))z _ (proj1 M)Get)as Data.
unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool eqn:Shape in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Get with evaluate(_,?en)=_=>assert(Eq:old=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])by
(apply(empty_get_returns_value en z tab a old(proj1 M));[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Empty|exact Get])end;subst old.
lazymatch type of Rest with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body eval]in Rest;rewrite Miss in Rest.
rewrite(evaluate_eqn(panLang.Return _))in Rest.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals cont)=(Some(panSem.Return ret),fin))in Rest.
injection Rest as _ <-;exact Data.
Qed.
End Qzd6a.

Module Qzd6b.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzd6a Qz378 Qz8cb Qz8c5 Qz8c7 Qz81 Qz1e Qz6a6 Qz6a5 Qz6a4 Qz676.
Definition empty_storage_cells(ts tab:word 64):=separating_conjunction
(word_points_to (ts+n2w 32)%w (Word tab)) (word_points_to (tab+n2w 56)%w (Word(n2w 0))).
Lemma fresh_storage_cells {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
exists ts tab,FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\ memaddrs t(ts+n2w 32)%w /\ holds(empty_storage_cells ts tab)(memory t).
Proof.
intros M B At Run;destruct(fresh_record_geometry start s t M B At Run)as(ts & hp & Low & Step & Ts & H & A & Bound & Rows).
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(ordered_row_member _ _ _ _ _ row Member Rows)as(tab & stop & Gap & ((Dom & Val) & Size & ks & ns & ord & half & Layout & Head & Root & Rest) & Limit).
change(memory t(ts+n2w 32)%w=Word tab)in Val;change(memory t(tab+n2w 56)%w=Word(n2w 0))in Root.
exists ts,tab;split;[exact Ts|split;[exact Dom|]];split;[|exact(conj Val Root)].
intros a E1 E2;change(a=(ts+n2w 32)%w)in E1;change(a=(tab+n2w 56)%w)in E2;rewrite <-E1 in Val;rewrite <-E2 in Root;rewrite Val in Root;injection Root as Eq;rewrite Eq,Step in Gap;change(w2n ts+72<=0)in Gap;lia.
Qed.
End Qzd6b.

Module Qzd6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Definition withdrawal_storage_layout {F}(s:state 64 F) (log hp ts tab:word 64):=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\memaddrs s(ts+n2w 32)%w /\holds(empty_storage_cells ts tab)(memory s) /\
w2n log+journal_bytes<=w2n ts /\w2n ts+72<=w2n tab /\w2n tab+88<=w2n hp.
Theorem initialized_withdrawal_journal {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
journal_output_state t bo arr idx /\exists log hp ts storage,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
heap_ptr_at t hp /\withdrawal_storage_layout t log hp ts storage.
Proof.
intros M B At U P Cut Run S;pose proof(reached_fresh_request_output start s t lower bo arr idx M B At U P Cut Run(journal_output_forget _ _ _ _ S))as Weak.
destruct S as(hp & buf & log & bs & tab & H & Sk & J & Cap & Low & Before & Past & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
destruct Weak as(old & key & b & bt & Oh & Ok & _ & _ & Out & _).
pose proof(proj1 Rows)as Bs.
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name Qz8c7.fresh_tx_call=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Check;exact(run_keeps_key _ _ Closed (_,s)(path_code _ _ (proj1 M) _ _ At)Check _ _ Run). }
destruct journal_globals_fixed as[J0 Cap0];assert(Jt:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(Stable _ J0 eq_refl);exact J).
split.
- exists stop,buf,log,bs,tab;split;[exact Q|split;[|split;[exact Jt|split;[rewrite(Stable _ Cap0 eq_refl);exact Cap|split;[exact Low|split;[exact Before|split;[exact Past|split;[exact Gap|split;[exact Out|]]]]]]]]].
+ destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _);rewrite(run_keeps_key _ _ Closed (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key sk_key after_init_name Qz8c7.fresh_tx_call=true) _ _ Run);exact Sk.
+ apply(enlarge_block_cap t hp stop bs tab _);[exact(prefix_keeps_owned_block s t hp hp bs tab _ Frame (N.le_refl _) Rows)|lia].
- set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(ordered_row_member _ _ _ _ _ row Member New)as(storage & sz & L & ((Dom & Read) & Size & ks & ns & ord & half & _ & _ & Root & _) & Limit).
destruct(fresh_storage_cells start s t M B At Run)as(ts' & tab' & Ts' & _ & Cells).
rewrite Ts in Ts';injection Ts' as <-;pose proof(proj1(proj2 Cells))as Val;change(memory t(hp+n2w 32)%w=Word tab')in Val;change(memory t(hp+n2w 32)%w=Word storage)in Read;rewrite Read in Val;injection Val as <-.
destruct Fields as(_ & _ & (h & P0 & Fit & Hi) & _);rewrite H in P0;injection P0 as <-.
exists log,stop,hp,storage;split;[exact Jt|split;[exact Q|]];split;[exact Ts|split;[exact Dom|split;[exact Cells|lia]]].
Qed.
End Qzd6c.

Module Qzd6d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz16b Qz158 Qz672 Qz189 Qz184.
Import Qzc06.
Import Qzc07.
Import Qzc08 Qzc01 Qz6a5 Qz676.
Import Qzc09 Qzd57 Qzd52 Qzd4f Qzcd0 Qz8cb Qz6a6 Qz8c5.
Definition withdrawal_regions buf log bs bo arr ts storage b n:=
journal_output_regions buf log bo arr b n \/ (b=bs /\n=80) \/(b=ts /\n=72) \/(b=storage /\n=88) \/
(b=n2w sourceBase /\n=w2n bs-sourceBase).
Lemma initial_withdrawal_group {F}(s:state 64 F)buf log bs bt bo arr ts hp:
owned_block_read_layout s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(heap_next ts(n2w 72))=w2n ts+72 ->records_in_order s ts(heap_next ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,leaf_table_slot s ts 8 rd /\leaf_table_slot s ts 16 wr /\leaf_table_slot s ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
instance_group s hp(withdrawal_regions buf log bs bo arr ts storage)[address_table bt a;address_table rd d;address_table wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct Rows as(rd & endr & Rlo & Read & Rtop & wr & endw & Wlo & Write & Wtop & More).
set(r:=Build_record_table 32 20 24 8).
assert(I:List.In r (List.tl(List.tl tx_rows)))by(unfold r;cbn[tx_rows List.In List.tl];tauto).
destruct(ordered_row_member _ _ _ _ _ r I More)as(storage & ends & Slo & (Slot & Sl & _) & Stop).
destruct Read as(Rslot & Rsize & Rt);destruct Write as(Wslot & Wsize & Wt).
destruct(block_address_instance _ _ _ _ _ Block)as(a & A & AS).
pose proof Block as(_ & _ & BLow & BGap & BTop & _).
change(w2n sponge_frontier)with 2701132496 in BLow.
assert(Lr:sourceBase<=w2n rd)by(unfold sourceBase;lia);assert(Lw:sourceBase<=w2n wr)by(unfold sourceBase;lia).
destruct(initial_address_instance _ _ _ _ Rt Lr)as(d & R & _);destruct(initial_address_instance _ _ _ _ Wt Lw)as(e & W & _).
set(block:=address_table bt a)in *;set(read:=address_table rd d)in *;set(write:=address_table wr e)in *.
assert(Span:forall b n,instance_segments block b n ->w2n bt<=w2n b /\w2n b+n<=w2n ts)by(intros;apply(instance_span _ _ _ _ _ A);assumption).
assert(Sr:forall b n,instance_segments read b n ->w2n rd<=w2n b /\w2n b+n<=w2n endr)by(intros;apply(instance_span _ _ _ _ _ R);assumption).
assert(Sw:forall b n,instance_segments write b n ->w2n wr<=w2n b /\w2n b+n<=w2n endw)by(intros;apply(instance_span _ _ _ _ _ W);assumption).
assert(Bbase:sourceBase<=w2n bs)by(unfold sourceBase;lia).
assert(Sbase:w2n(n2w sourceBase:word 64)=sourceBase)by reflexivity.
assert(Ab:apart_from(withdrawal_regions buf log bs bo arr ts storage)block).
{ intros b n c k [J|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]] C;[exact(AS _ _ _ _ J C)| | | |];destruct(Span c k C);unfold segment_apart;lia. }
assert(Ar:apart_from(withdrawal_regions buf log bs bo arr ts storage)read).
{ intros b n c k [[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]] C;
destruct(Sr c k C);unfold segment_apart;lia. }
assert(Aw:apart_from(withdrawal_regions buf log bs bo arr ts storage)write).
{ intros b n c k [[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]] C;
destruct(Sw c k C);unfold segment_apart;lia. }
assert(BR:apart_from(instance_segments block)read)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sr _ _ Y);left;lia).
assert(BW:apart_from(instance_segments block)write)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sw _ _ Y);left;lia).
assert(RW:apart_from(instance_segments read)write)by(intros b n c k X Y;destruct(Sr _ _ X);destruct(Sw _ _ Y);left;lia).
exists rd,wr,storage,a,d,e;split;[exact Rslot|split;[exact Wslot|split;[exact Slot|split;[lia|split;[lia|split;[lia|split;[lia|]]]]]]].
split;[intros q [<-|[<-|[<-|[]]]];split;first[apply(instance_grow_floor s _ hp block A);lia|apply(instance_grow_floor s _ hp read R);lia|apply(instance_grow_floor s _ hp write W);lia|assumption]|].
intros p q [<-|[<-|[<-|[]]]][<-|[<-|[<-|[]]]] Ne;first[contradiction|assumption|apply apart_instances;assumption].
Qed.
End Qzd6d.

Module Qzd6e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Record withdrawal_addresses:= {w_buf:word 64;w_log:word 64;w_bs:word 64;w_bt:word 64;w_ts:word 64;w_rd:word 64;w_wr:word 64;w_storage:word 64}.
Definition withdrawal_owned w bo arr:=withdrawal_regions(w_buf w)(w_log w)(w_bs w)bo arr(w_ts w)(w_storage w).
Definition withdrawal_tables {F}(s:state 64 F)bo arr idx w:=
exists hp a d e,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)sk_key=Some(ValWord(w_buf w)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord(w_log w)) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord(w_bs w)) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord(w_ts w)) /\
88<=w2n(w_buf w) /\w2n(w_buf w)+64<=w2n(w_log w) /\w2n(w_log w)+journal_bytes<=w2n bo /\
w2n bo+88<=w2n arr /\w2n arr+128<=w2n(w_ts w) /\w2n sponge_frontier<=w2n(w_bs w) /\
w2n(w_bs w)+80<=w2n(w_bt w) /\w2n(w_bt w)+88<=w2n(w_ts w) /\
w2n(w_ts w)+72<=w2n(w_rd w) /\w2n(w_rd w)+88<=w2n(w_wr w) /\
w2n(w_wr w)+88<=w2n(w_storage w) /\w2n(w_storage w)+88<=w2n hp /\
output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] /\leaf_table_slot s (w_bs w)72(w_bt w) /\
leaf_table_slot s(w_ts w)8(w_rd w) /\leaf_table_slot s(w_ts w)16(w_wr w) /\
leaf_table_slot s(w_ts w)32(w_storage w) /\(root_known_empty s(w_storage w) /\gas_cell s(w_storage w)24=Word(n2w 0)) /\
(forall b n,journal_output_regions(w_buf w)(w_log w)bo arr b n ->segment_apart b n(w_bs w)80) /\
instance_group s hp(withdrawal_owned w bo arr)[address_table(w_bt w)a;address_table(w_rd w)d;address_table(w_wr w)e].
Theorem fresh_withdrawal_tables {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
exists w,withdrawal_tables t bo arr idx w.
Proof.
intros M B At U P Cut Run S;pose proof(initialized_withdrawal_journal start s t lower bo arr idx M B At U P Cut Run S)as(Post & _).
destruct S as(hp & buf & log & bs & bt & H & Sk & J & Cap & Low & Key & Past & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
pose proof(prefix_keeps_owned_block s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_ & _ & (h & Ph & Fit & Hi) & _);rewrite H in Ph;injection Ph as <-.
destruct(initial_withdrawal_group t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New)
as(rd & wr & storage & a & d & e & Sr & Sw & Ss & LR & LW & LS & Upper & Group).
destruct(fresh_storage_cells start s t M B At Run)as(ts' & tab & T0 & _ & _ & V0 & Root).
rewrite Ts in T0;injection T0 as <-;change(gas_cell t hp 32=Word tab)in V0;rewrite(proj2 Ss)in V0;injection V0 as <-.
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(ordered_row_member _ _ _ _ _ row Member New)as(tab0 & frontier & Gap0 & ((Dom & Slot) & Size & ks & ns & ord & half & Layout & Head & Empty & Rest) & Limit0).
change(gas_cell t hp 32=Word tab0)in Slot;rewrite(proj2 Ss)in Slot;injection Slot as <-.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _).
assert(EmptyCount:root_known_empty t storage /\gas_cell t storage 24=Word(n2w 0))by(exact(conj Root Count)).
destruct Post as(h' & k & j & b & tab & H' & Sk' & J' & Cap' & _ & _ & _ & _ & Out & _).
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _).
assert(Sk1:FLOOKUP(globals t)sk_key=Some(ValWord buf))by(rewrite(run_keeps_key _ _ Closed (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key sk_key after_init_name Qz8c7.fresh_tx_call=true) _ _ Run);exact Sk).
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(J1:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key(strlit "journal") after_init_name Qz8c7.fresh_tx_call=true) _ _ Run);exact J).
destruct Old as(Bs & Bslot & Floor & Bgap & BTend & Apart & _).
exists(Build_withdrawal_addresses buf log bs bt hp rd wr storage);exists stop,a,d,e.
cbn[w_buf w_log w_bs w_bt w_ts w_rd w_wr w_storage withdrawal_owned].
pose proof(proj2 Span)as Limit.
repeat first[exact Group|exact EmptyCount|exact Root|exact Apart|split;[assumption|]].
Qed.
End Qzd6e.

Module Qzd6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Definition withdrawal_globals:=List.map strlit ["sk_buf";"journal";"journal_cap";"bs";"ts";"bo"].
Definition withdrawal_global_frame {F}(s t:state 64 F):=forall k,List.In k withdrawal_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Example setter_withdrawal_globals:forallb(fun k=>forallb(Qz17c.entry_ok k setter_family)(functions guestAst) && keeps_key k setter_family(function_body guestFn_htab_set))withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Lemma set_frames_withdrawal_globals {F}(s t:state 64 F)rv:code s=guest_table ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->withdrawal_global_frame s t.
Proof. intros C Run k In;pose proof setter_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All k In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s) C Check _ _ Run). Qed.
Definition header_segment w bo b n:=(b=w_bs w /\n=80) \/(b=w_ts w /\n=72) \/(b=bo /\n=72) \/(b=w_storage w /\n=88).
Definition header_words_frame {F}(s t:state 64 F)w bo:=forall b n a,header_segment w bo b n ->contained_word b n a ->memory t a=memory s a.
Lemma header_segment_owned w bo arr b n:header_segment w bo b n ->withdrawal_owned w bo arr b n.
Proof. intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold withdrawal_owned,withdrawal_regions,journal_output_regions,request_output_regions;auto 8. Qed.
Definition withdrawal_table_list w a d e:=[address_table(w_bt w)a;address_table(w_rd w)d;address_table(w_wr w)e].
Lemma withdrawal_tables_transfer {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->header_words_frame s t w bo ->
(exists a d e,instance_group t next(withdrawal_owned w bo arr)(withdrawal_table_list w a d e)) ->
withdrawal_tables t bo arr idx w.
Proof.
intros(old & aa & dd & ee & Hold & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & St & (Root & Count) & Sep & Gr) Hp Ht At Span Gl D W (a & d & e & New).
unfold heap_ptr_at in Hold,Hp;rewrite Hp in Hold;injection Hold as <-.
assert(Word:forall b n i,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->gas_cell t b i=gas_cell s b i).
{ intros b n i H Off Bound;unfold gas_cell;apply(W b n _ H);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Slot:forall b n i v,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->leaf_table_slot s b i v ->leaf_table_slot t b i v).
{ intros b n i v H Off Bound (Dom & V);split;[now rewrite D|rewrite(Word b n i H Off Bound);exact V]. }
assert(O:output_fields t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ destruct Out as(Bo & Limit & _ & Fields);split;[rewrite(Gl (strlit "bo")ltac:(cbv[withdrawal_globals List.map List.In];tauto));exact Bo|split;[exact Limit|split;[exists next;split;[exact Ht|lia]|]]].
intros i v In;destruct(Fields _ _ In)as(Sz & X);split;[exact Sz|apply(Slot bo 72 i v);[unfold header_segment;auto|destruct In as[[= <- <-]|[[= <- <-]|[]]];lia|lia|exact X]]. }
assert(B':leaf_table_slot t(w_bs w)72(w_bt w))by(apply(Slot _ 80);[unfold header_segment;auto|lia|lia|exact Bslot]).
assert(R':leaf_table_slot t(w_ts w)8(w_rd w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Rd]).
assert(W':leaf_table_slot t(w_ts w)16(w_wr w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Wr]).
assert(S':leaf_table_slot t(w_ts w)32(w_storage w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact St]).
assert(E':root_known_empty t(w_storage w))by(unfold root_known_empty;rewrite(Word _ 88 56);[exact Root|unfold header_segment;auto|lia|lia]).
assert(C':gas_cell t(w_storage w)24=panSem.Word(n2w 0))by(rewrite(Word _ 88 24);[exact Count|unfold header_segment;auto|lia|lia]).
assert(EmptyCount:root_known_empty t(w_storage w) /\gas_cell t(w_storage w)24=panSem.Word(n2w 0))by(exact(conj E' C')).
exists next,a,d,e;pose proof(proj2 Span)as Top;assert(Limit:w2n(w_storage w)+88<=w2n next)by lia.
repeat first[exact New|exact Sep|exact EmptyCount|exact E'|split;[assumption|]|split;[rewrite Gl by(cbv[withdrawal_globals sk_key List.map List.In];tauto);assumption|]].
Qed.
End Qzd6f.

Module Qzd70.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Definition same_instance_field(r q:table_instance):=table_address r=table_address q /\table_bytes r=table_bytes q /\table_stride r=table_stride q.
Lemma replaced_binding_list pre r post a:
List.Forall2 same_instance_field(pre++r::post)(pre++replace_arrays r a::post).
Proof.
induction pre as[|h ps IH];cbn[app];constructor;try(red;repeat split;reflexivity);try assumption.
induction post as[|h ps IH];constructor;[red;repeat split;reflexivity|exact IH].
Qed.
Lemma split_bound_lists (xs ys:list table_instance):forall zs,List.Forall2 same_instance_field(xs++ys)zs ->
exists a b,zs=a++b /\List.Forall2 same_instance_field xs a /\List.Forall2 same_instance_field ys b.
Proof.
induction xs as[|h xs IH];intros zs H.
- exists [],zs;split;[reflexivity|split;[constructor|exact H]].
- inversion H as[|p q rest tail B More];subst;destruct(IH tail More)as(a & b & -> & X & Y).
exists(q::a),b;split;[reflexivity|split;[constructor;assumption|exact Y]].
Qed.
Lemma same_field_bindings {F}(s:state 64 F)base specs items:
List.Forall2(represents_block_row s base)specs items ->forall ys,List.Forall2 same_instance_field items ys ->
List.Forall2(represents_block_row s base)specs ys.
Proof.
intros H;induction H as[|r p rs ps B More IH];intros ys Eq;inversion Eq;subst;constructor.
- match goal with S:same_instance_field _ _ |- _=>destruct S as(A & L & W);unfold represents_block_row in *;rewrite <-A,<-L,<-W;exact B end.
- apply IH;assumption.
Qed.
Lemma same_field_addresses xs ys:List.Forall2 same_instance_field xs ys ->map table_address xs=map table_address ys.
Proof. induction 1 as[|p q ps qs (A & _) More IH];[reflexivity|cbn;now rewrite A,IH]. Qed.
End Qzd70.

Module Qzd71.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Theorem active_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Run.
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n heap_limit)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Theorem active_tx_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->
gas_cell s tx(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. exact(active_record_set s t bs pl rows n bo arr tx log builder false row tab key value ret). Qed.
End Qzd71.

Module Qzd72.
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
Import Qz1c6 Qz1 Qz150 Qz16a Qz156 Qz18 Qz67 Qz81 Qz54 Qzbfc Qz5 Qz86 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition journal_key_copy_call:=copy_call(Var Local(strlit "kc"))(Var Local(strlit "key"))(Var Local(strlit "klen")).
Definition copied_key_before record_tail:=DecCall(strlit "kc")One(strlit "alloc")[Var Local(strlit "klen")](Seq journal_key_copy_call record_tail).
Lemma copied_key_continuation_frame {F} record_tail root(start s t:state 64 F)hp bytes ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "klen")bytes ->
reached root start (copied_key_before record_tail) s ->evaluate(copied_key_before record_tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start record_tail z /\evaluate(record_tail,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\locals z=locals s |+(strlit "kc",ValWord hp) /\
(globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes)) /\forall a,w2n a+8<=w2n hp \/w2n hp+w2n bytes<=w2n a ->memory z a=memory s a) /\memaddrs z=memaddrs s /\be z=be s /\
w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit.
Proof.
intros M Hp Fit Size At Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & fin & Args & L & Enter & Alloc & Next & Body & Frame & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "klen")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st mid bytes v(proj1 M) eq_refl Alloc) as(base & Ptr & Room & Limit & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
change(evaluate(Seq journal_key_copy_call record_tail,en)=(Some(panSem.Return ret),fin))in Body.
destruct(returning_sequence journal_key_copy_call record_tail en fin ret eq_refl Body)as(z & Copy & Tail).
assert(Dst:has_word en(strlit "kc")hp)by(apply bind_same).
assert(N:has_word en(strlit "klen")bytes)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Size).
assert(C:code en=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
destruct(Qz156.copy_call_range en z (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen")) hp (w2n bytes) C Dst ltac:(rewrite n2w_w2n;exact N)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Lz & W).
assert(Gz:globals z=globals en)by(exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl en z _ C Copy)).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dm & _ & Bm & _);destruct(evaluate_invariants _ _ _ _ Copy)as(Dz & _ & Bz & _).
exists z,fin;split;[eapply reached_child;[exact Next|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Frame|split;[exact Cl|split;[exact Lz|]]]]].
split;[split;[rewrite Gz;exact G|intros a Outside;rewrite(W a Outside);change(memory mid a=memory s a);now rewrite Mem]|split;[rewrite Dz;exact Dm|split;[rewrite Bz;exact Bm|auto]]].
Qed.
End Qzd72.

Module Qzd73.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Section ReturningInvariant.
Context {F}(start:state 64 F) (lower:N)(output:state 64 F->Prop).
Local Abbreviation root:=Qz1e.entry_call.
Hypothesis same_data:forall (s t:state 64 F),memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->output s ->output t.


Lemma inv_frame (s t:state 64 F):state_frame t=state_frame s ->output s ->output t.
Proof. intros E H;apply(same_data s t);try exact H;[exact(f_equal memory E)|exact(f_equal globals E)|exact(f_equal memaddrs E)|exact(f_equal be E)]. Qed.










End ReturningInvariant.
End Qzd73.

Module Qzd74.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz81 Qze1 Qz1e Qz32b Qz316 Qz330 Qz331 Qz5fe Qz6ce Qz323 Qzd4 Qz5fd.
Import Qz6fa Qz5ff Qz5c0 Qz382 Qz42 Qz173.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Import Qz62e Qz5ff Qz5fe Qz323 Qz42.
Import Qz6fa Qz6fc Qz6fb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54 Qz3b7 Qz6fd Qzef Qz4a.
Import extra.
Example actual_system_out_bind:system_out_bind=system_route /\system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. split;reflexivity. Qed.
Theorem system_incorporation_message {F}(start before:state 64 F) out:
code start=guest_table ->reached Qz1e.entry_call start system_incorporate_then_mark before ->has_word before(strlit "out")out ->
exists caller entry returned msg,
reached Qz1e.entry_call start system_route caller /\has_word caller(strlit "m")msg /\
reached Qz1e.entry_call start message_wrapper entry /\has_word entry(strlit "msg")msg /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
state_frame entry=state_frame caller /\memory before=memory returned /\clock before=clock returned /\clock entry<clock caller.
Proof.
intros C P0 Out;destruct system_output_ancestry as(_ & SeqC & Bind).
destruct(recover_sole_parent _ _ _ _ _ SeqC C P0 eq_refl)as(cont & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ Bind C P1 eq_refl)as(call & P2 & X2).
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1) as [[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
rewrite(proj2 actual_system_out_bind)in X2.
pose proof(path_code _ _ C _ _ P2)as Cc.
destruct(binding_child_cases _ _ _ _ _ _ _ _ X2)as[(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
{ destruct Entry as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl L)as Eq;exact(False_rect _ (system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl Look)as ->.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "m"))as[v|]eqn:M in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite Cc,output_wrapper_decl in Look;destruct(_ && _)%bool eqn:Ok in Look;[injection Look as Loc Shape|discriminate Look].
apply andb_true_iff in Ok as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' b b' Eq Rem];subst.
destruct(shaped_one v (eq_sym Eq))as[msg ->].
unfold has_word in Out;cbn [set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as <-.
lazymatch type of Exec with evaluate(_,?st)=_=>exists call,st,returned,msg end.
split;[rewrite <-(proj1 actual_system_out_bind);exact P2|split;[exact M|split]].
- rewrite(proj2 actual_system_out_bind)in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
- repeat split;try reflexivity;try exact Exec;cbn[set_locals clock dec_clock set_clock];lia.
Qed.
End Qzd74.

Module Qzd75.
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
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import Qz31b Qz4a8 Qz8da Qz8be Qz8db Qz8bc Qz8cc Qz4f9 Qz8ae Qz5d5 Qz330 Qz776 Qze3 Qz2ac Qz4ff.
Theorem system_message_target {F}(start last:state 64 F) msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_route last ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists ptr,sourceBase<=w2n ptr /\allocated_region last msg /\gas_cell last msg 24=panSem.Word ptr.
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
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_target_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists ptr;auto.
Qed.
End Qzd75.

Module Qzd76.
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
Import Qz4a1 Qz4a2 Qz4a6 Qzdf Qz320.
Lemma caller_follows_spine {F} mark goal(u:state 64 F)p s:
caller_path mark goal u p s ->follows_route(spine_route mark p)p s goal u.
Proof.
intro Path;induction Path.
- destruct goal;cbn[spine_route];rewrite H;split;reflexivity.
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply dec_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply seq_right_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply continuation_run;eassumption|exact IHPath]].
Qed.
Local Opaque route_site evaluate guestAst guest_table.
Lemma output_prefix_target {F}(s t:state 64 F) q msg ptr:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=panSem.Word ptr ->
follows_route out_path route_body s q t ->q=route_site /\has_word t(strlit "msg")msg /\gas_cell t msg 24=panSem.Word ptr /\
exists out,has_word t(strlit "out")out /\w2n out+96<=w2n heap_limit.
Proof.
intros C Msg (hp & fp & sp & P & O & End) Gas H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz81.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[reflexivity|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+ split.
* unfold gas_cell in Gas|-*;cbn [set_var set_locals memory];rewrite Clean.
-- cbn[set_var set_locals memory]in *;rewrite Mem;exact Gas.
-- left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* exists hp;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(w2n hp+96<=scratchStart);unfold ordered_arenas in Order;lia.
Qed.
End Qzd76.

Module Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz4fd Qz1c Qz9a.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import Qz891 Qz893 Qz892 Qz4f.
Import Qz894 Qz378 Qz62d Qz1e Qz602 Qz3de Qz23 Qz631 Qz630.
Import SourceSemantics Parameters.
Import alignment.
Import Qz3b5 Qz54 Qze1 Qz159 Qz5f9 Qz450 Qz378.
Import ffi.
Import Qz3ba Qz3b8 Qz3b7 Qz895 Qzd76 Qz4a2 Qz4a1 Qz4a6 Qz323.
Definition message_target_load:exp 64:=panLang.Load One(Op Add [Var Local(strlit "msg");Const(n2w 24)]).
Lemma system_guard_on_return {F}(s t:state 64 F) msg ptr ret:
has_word s(strlit "msg")msg ->gas_cell s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(route_site,s)=(Some(panSem.Return ret),t) ->eval s route_guard=Some(ValWord(n2w 0)).
Proof.
intros Msg Cell Low Run;rewrite(proj2 wrapper_route),evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
set(sel:=If route_guard create_branch process_call) in Run.
assert(G:exists w,eval s route_guard=Some(ValWord w))by(unfold sel in Run;rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body] in Run;destruct(eval s route_guard)as[[[w]| |]|]eqn:R;try discriminate Run;exists w;reflexivity).
destruct G as(w & G);rewrite G;enough(w=n2w 0)by congruence.
change(eval s(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as <-;rewrite Cell in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Theorem ordinary_target_packet {F}(s t:state 64 F) msg ptr out:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord out)),t) ->
(forall en mid frame,reached message_wrapper s process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->clock t<=clock mid ->returned_frame_marks mid frame) ->
returned_packet t out.
Proof.
intros C Msg Region Cell Bound Run Child.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)as(route & last & Path & Visit & _ & R).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route) in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & base & Out & Fit).
destruct(ordinary_route_marks route last _ (path_code _ _ C _ _ Visit) (system_guard_on_return route last msg ptr _ Arg Read Bound R) R)
as(en & mid & base' & frame & Out' & Sub & Call & Fields);unfold has_word in Out,Out';rewrite Out in Out';injection Out' as <-.
pose proof(reached_trans _ _ _ _ _ _ Visit Sub)as RR;pose proof(inner_exit_after_outer _ _ _ _ RR)as Time;rewrite Run,Call in Time.
destruct(Child en mid frame RR Call Time)as(Low & End & sp & fp & X & Y & Top & Al & Safe).
destruct(Fields sp fp X Y (separate_message_fields _ _ Fit Low End) Al Safe)as(E & S & published & Fm & Ordered);injection E as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ R)as(fin & Entire & Memory);rewrite Run in Entire;injection Entire as <-.
exists sp,published;split;[|auto];lazymatch goal with |- holds(saved_arena_packet ?b _ _) _=>apply(proj2(saved_arena_packet_exact t b sp published ltac:(pose proof(w2n_lt heap_limit);lia)))end.
unfold gas_cell in *;pose proof(f_equal fst Memory)as Same;change(memory t=memory last)in Same;rewrite Same;auto.
Qed.
End Qzd77.

Module Qzd78.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3d2 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz4ab.
Import Qzaba Qzabb Qz703 Qzde.
Import Qzabc Qz8b5 Qz8af.



Import Qz895 Qz8b2 Qz899 Qzd4.
Definition quiet_system_message {F}(s:state 64 F) child:=exists msg addr,
gas_cell s child 112=panSem.Word msg /\gas_cell s msg 136=panSem.Word(n2w 0) /\
gas_cell s msg 104=panSem.Word addr /\
(addr=n2w 0 \/installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)).


Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
End Qzd78.

Module Qzd79.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Theorem frame_new_publishes_message {F} (s t:state 64 F) msg ret:mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order (w2n child) (globals t) /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg.
Proof.
intros Map Msg Run.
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
exact(constructor_returns_message en last'' child msg ret Mz Order Base K (proj1 Cells) Rest).
Qed.
Theorem frame_open_publishes_message {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg.
Proof.
intros Map Ev Cont K Msg E.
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
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
destruct Position as(ptr & Cur & Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[exact Gap|split;[exact Cells|]]]]].
change(memory z(child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Field|rewrite frame_slot_offset by (pose proof(proj1 Cells);lia);lia].
Qed.
End Qzd79.

Module Qzd7a.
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
Import Qz3 Qz5 Qz1 Qz67 Qz4d Qz2b6 Qz2bd Qz2be Qz18 Qz74 Qz55 Qz56 Qz26 Qz89 Qz8c Qzde Qz51 Qzf5 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4a Qz2bf Qz50 Qzd4.
Import Qz16d Qzef Qzd0.
Import Qz2c2 Qz6b0 Qz6ae.
Definition saved_table_slot {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e<=w2n a /\ a=(e+n2w 136)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma table_field_tail {F} keys off rhs p: off<>n2w 136 ->scalar_field keys rhs ->@saved_table_slot F keys p ->
@saved_table_slot F keys (Seq(Store(Qz1.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;rewrite (proj2 Sep);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.

Lemma returned_table_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@frame_effect F f args ->@saved_table_slot F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e<=w2n a /\ a=(e+n2w 136)%w) ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma bind_table_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@saved_table_slot F (k::keys) p ->@saved_table_slot F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_table_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_table_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@saved_table_slot F (k::keys) p ->@saved_table_slot F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(returned_table_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition table_binding:=Qz6ae.pointer_suffix 2 after_logged_frame.
Definition after_table_store:=match table_binding with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem saved_deletion_handle {F}:@saved_table_slot F [strlit "msg"] after_table_store.
Proof.
do 2(apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|]).
apply(bind_table_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|].
apply(assign_table_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4(apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
Theorem saved_deletion_count {F}:@saved_suffix F 96 after_table_store.
Proof.
do 2(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_call_safe F _)).
apply saved_suffix_store;[split;vm_compute;congruence|].
apply saved_suffix_count;[discriminate|].
do 4(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply saved_suffix_return.
Qed.
End Qzd7a.

Module Qzd7b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2b7 Qzd7a Qz18 Qzd4 Qz50 Qz8c Qz67 Qz14a Qzde Qz3dc Qz51 Qz6f5.
Import extra.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition account_snapshot:=match after_table_store with Seq _ (Seq _ p)=>p|_=>Skip end.
Definition storage_snapshot_code:=match account_snapshot with DecCall _ _ _ _ (Seq _ p)=>p|_=>Skip end.

Lemma loaded_local_handle {F}(s:state 64 F) key msg off v:
has_word s key msg ->
eval s(panLang.Load One(Qz1.increment key(n2w off)))=Some v ->
v=ValWord(load_table(memory s)msg off).
Proof.
intros M;cbn [eval];rewrite(increment_eval _ _ _ _ M).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s(msg+n2w off)%w)as[w]eqn:Read;intros[= <-];unfold load_table;rewrite Read;reflexivity.
Qed.

Lemma loaded_message_handle {F}(s:state 64 F) msg off v:
has_word s(strlit "msg")msg ->
eval s(panLang.Load One(source_slot off))=Some v ->
v=ValWord(load_table(memory s)msg off).
Proof. apply loaded_local_handle. Qed.

Lemma count_snapshot_value {F}(s z:state 64 F) tab p ls sh ret:
code s=guest_table ->
lookup_code(code s)(strlit "htab_count")[ValWord tab]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->
ret=ValWord(load_table(memory s)tab 24) /\ memory z=memory s /\globals z=globals s /\memaddrs s(tab+n2w 24)%w.
Proof.
intros Code Lookup Run.
assert(Fn:FLOOKUP guest_table(strlit "htab_count")=Some([(strlit "t",One)],(function_body guestFn_htab_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_ && _)%bool in Lookup;[|discriminate Lookup];injection Lookup as <- <- <-.
change (function_body guestFn_htab_count) with (panLang.Return(table_arg 24)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
lazymatch type of Run with context[set_locals ?ls (dec_clock s)]=>set(entry:=set_locals ls (dec_clock s)) in Run end.
assert(T:has_word entry(strlit "t")tab)by reflexivity.
lazymatch type of Run with context[eval ?en ?x]=>destruct(eval en x)as[v|]eqn:V in Run end;[|discriminate Run].
assert(Accessible:memaddrs s(tab+n2w 24)%w).
{ destruct(classical_dec(memaddrs s(tab+n2w 24)%w))as[Yes|No];[exact Yes|].
pose proof(inaccessible_slot entry _ _ (increment_eval entry _ _ (n2w 24) T) No)as Absent.
change(eval entry(table_arg 24)=None)in Absent;change(eval entry(table_arg 24)=Some v)in V;congruence. }
pose proof(loaded_local_handle entry _ tab 24 v T V)as Value;subst v.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-;repeat split;assumption ||reflexivity.
Qed.

Theorem account_count_published {F}(s t:state 64 F)e msg ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
memaddrs s(load_table(memory s)msg 152+n2w 24)%w /\exists u last:state 64 F,gas_cell u e 264=panSem.Word(load_table(memory s)(load_table(memory s)msg 152)24) /\
(forall a,a<>(e+n2w 264)%w ->memory u a=memory s a) /\
mapped u /\globals u=globals s /\has_word u(strlit "msg")msg /\has_word u(strlit "e")e /\
evaluate(storage_snapshot_code,u)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros Map E M Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & mid & last & Args & Look & Count & Next & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(source_slot 152)]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 152)))as[val|]eqn:Read;[|discriminate].
injection Args as <-;rewrite(loaded_message_handle s msg _ _ M Read)in Look.
destruct(count_snapshot_value s mid _ _ _ _ v (proj1 Map) Look Count)as(-> & Mem & G & Dom).
destruct(return_after_store _ _ _ _ _ _ Next)as(u & Write & Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:has_word entry(strlit "e")e)by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Ptr) (eq_refl:eval entry (Var Local(strlit "acc_n"))=Some(ValWord _)) Write)as(_ & Field & Keep).
destruct(store_keeps_bindings _ _ _ _ Write)as(L & Gu).
split;[exact Dom|exists u,last];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[apply(mapped_preserved _ _ _ _ Write);exact(mapped_preserved _ _ _ _ Count Map)|].
split;[exact(eq_trans Gu G)|].
split;[unfold has_word;rewrite L;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M|].
split;[unfold has_word;rewrite L;exact Ptr|auto].
Qed.

Import Qzc3 Qz8f Qzf2.
Definition after_access_snapshots:=match storage_snapshot_code with Seq _ (Seq _ q)=>q|_=>Skip end.
Theorem storage_count_published {F}(s t:state 64 F)e msg ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(storage_snapshot_code,s)=(Some(panSem.Return ret),t) ->
memaddrs s(load_table(memory s)msg 160+n2w 24)%w /\exists u,gas_cell u e 272=panSem.Word(load_table(memory s)(load_table(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 272)%w ->memory u a=memory s a) /\
has_word u(strlit "e")e /\globals u=globals s /\
evaluate(after_access_snapshots,u)=(Some(panSem.Return ret),t).
Proof.
intros Map E M Run.
lazymatch type of Run with _=>change(storage_snapshot_code)with
(Seq(Call(Some(Some(Local,strlit "acc_n"),None))(strlit "htab_count")[panLang.Load One(source_slot 160)])
(Seq(Store(destination_slot 272)(Var Local(strlit "acc_n")))after_access_snapshots))in Run end.
lazymatch type of Run with evaluate(Seq ?p ?q,s)=_=>destruct(seq_return_after p q s t ret (frame_statement_exit p eq_refl) Run)as(v & Call & Next) end.
destruct(assignment_call _ _ _ _ _ Call)as(vs & b & ls & sh & w & mid & Args & Look & Count & ->).
cbn [extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 160)))as[val|]eqn:Read;[|discriminate].
injection Args as <-;rewrite(loaded_message_handle s msg _ _ M Read)in Look.
destruct(count_snapshot_value s mid _ _ _ _ w (proj1 Map) Look Count)as(-> & Mem & G & Dom).
destruct(return_after_store _ _ _ _ _ _ Next)as(u & Write & Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:has_word entry(strlit "e")e)by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Ptr) (eq_refl:eval entry (Var Local(strlit "acc_n"))=Some(ValWord _)) Write)as(_ & Field & Keep).
destruct(store_keeps_bindings _ _ _ _ Write)as(L & G').
split;[exact Dom|exists u];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[unfold has_word;rewrite L;exact Ptr|split;[exact(eq_trans G' G)|exact Tail]].
Qed.

Import Qz2c2 Qzf5.
Lemma frame_scalar_store {F}(s t:state 64 F)e off rhs:
has_word s(strlit "e")e ->empty_word s ->scalar_field [] rhs ->
evaluate(Store(destination_slot off)rhs,s)=(None,t) ->
has_word t(strlit "e")e /\ empty_word t /\
(forall x,x<>(e+n2w off)%w ->memory t x=memory s x).
Proof.
intros E Empty Scalar Put.
destruct(stored_value _ _ _ _ Put)as(v & V).
destruct(scalar_field_value [] s rhs v ltac:(intros k Bad;inversion Bad) Empty Scalar V)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ E) V Put)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
split;[unfold has_word;rewrite L;exact E|split;[unfold empty_word;rewrite G;exact Empty|exact Keep]].
Qed.
Lemma after_snapshot_frame {F}(s t:state 64 F)e a ret:
has_word s(strlit "e")e ->empty_word s ->
a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->
evaluate(after_access_snapshots,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros E Empty A B C Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & P & R).
destruct(frame_scalar_store _ _ e 120 (Var Global(strlit "evm_empty")) E Empty eq_refl P)as(Eu & Hu & Ku).
destruct(return_after_store _ _ _ _ _ _ R)as(v & Q & T).
destruct(frame_scalar_store _ _ e 144 (Var Global(strlit "evm_empty")) Eu Hu eq_refl Q)as(Ev & Hv & Kv).
destruct(return_after_store _ _ _ _ _ _ T)as(z & W & End).
destruct(frame_scalar_store _ _ e 216 (panLang.Const(n2w 0)) Ev Hv Logic.I W)as(_ & _ & Kz).
apply return_local_state in End;subst t;change(memory z a=memory s a);rewrite Kz,Kv,Ku by assumption;reflexivity.
Qed.

Import Qzd1.
Theorem published_snapshot_counts {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
(msg+n2w 160)%w<>(e+n2w 264)%w ->
(load_table(memory s)msg 160+n2w 24)%w<>(e+n2w 264)%w ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
(forall i,i=152 \/i=160 ->memaddrs t(load_table(memory s)msg i+n2w 24)%w) /\
gas_cell t e 264=panSem.Word(load_table(memory s)(load_table(memory s)msg 152)24) /\
gas_cell t e 272=panSem.Word(load_table(memory s)(load_table(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 264)%w ->a<>(e+n2w 272)%w ->a<>(e+n2w 120)%w ->
a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory s a).
Proof.
intros Map Empty E Msg Sm St Run.
destruct(account_count_published s t e msg ret Map E Msg Run)
as(D1 & u & last & Acc & K1 & Mu & Gu & Ms & Eu & R1 & Mem).
destruct(storage_count_published u last e msg ret Mu Eu Ms R1)
as(D2 & v & Stor & K2 & Ev & Gv & R2).
assert(EmptyV:empty_word v)by(unfold empty_word in *;rewrite Gv,Gu;exact Empty).
assert(Final:forall a,a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory v a).
{ intros a X Y Z;rewrite Mem;exact(after_snapshot_frame v last e a ret Ev EmptyV X Y Z R2). }
assert(Handle:load_table(memory u)msg 160=load_table(memory s)msg 160)by(unfold load_table;rewrite K1 by exact Sm;reflexivity).
split.
{ intros i [->| ->];[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D1|].
rewrite <-Handle;change(memaddrs t ((load_table(memory u) msg 160)+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj2 Map);rewrite(proj2 Mu)in D2;exact D2. }
unfold gas_cell in *;split.
- rewrite Final,K2 by frame_offsets;exact Acc.
- split;[rewrite Final by frame_offsets|intros a A B C D H;rewrite Final,K2,K1 by assumption;reflexivity].
rewrite Handle in Stor;rewrite Stor;unfold load_table at 1;rewrite K1 by exact St;reflexivity.
Qed.

Import Qz378.
Definition outside_snapshot (e a:word 64):=forall off,List.In off [168;176;264;272;120;144;216] ->
a<>(e+n2w off)%w.
Lemma copy_access_handle {F}(s t:state 64 F)e msg dst src:
has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(Store(destination_slot dst)(panLang.Load One(source_slot src)),s)=(None,t) ->
gas_cell t e dst=panSem.Word(load_table(memory s)msg src) /\
(forall a,a<>(e+n2w dst)%w ->memory t a=memory s a).
Proof.
intros E Msg Run;destruct(stored_value _ _ _ _ Run)as(v & V).
rewrite(loaded_message_handle s msg src v Msg V)in V.
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ E) V Run)as(_ & Eq & Keep);auto.
Qed.
Lemma load_cell_word {F}(s:state 64 F) tab off:gas_cell s tab off=panSem.Word(load_table(memory s)tab off).
Proof. unfold load_table,gas_cell;destruct(memory s _);reflexivity. Qed.
Definition copied_access_handles {F}(s:state 64 F) msg(t:state 64 F)e:=
load_table(memory t)e 168=load_table(memory s)msg 152 /\
load_table(memory t)e 176=load_table(memory s)msg 160.
Theorem constructor_snapshot_tables {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
(forall i,i=152 \/ i=160 ->
outside_snapshot e(msg+n2w i)%w /\
outside_snapshot e(load_table(memory s)msg i+n2w 24)%w) ->
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
(forall frame:heap_assertion,(forall a,cells frame a ->outside_snapshot e a) ->holds frame(memory s) ->holds frame(memory t)) /\
copied_access_handles s msg t e /\ saved_table t e 168 264 /\ saved_table t e 176 272.
Proof.
intros Map Empty E Msg Sep Run;pose proof Run as Whole.
change after_table_store with
(Seq(Store(destination_slot 168)(panLang.Load One(source_slot 152)))
(Seq(Store(destination_slot 176)(panLang.Load One(source_slot 160)))account_snapshot)) in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & U & R).
destruct(return_after_store _ _ _ _ _ _ R)as(v & V & Tail).
destruct(store_keeps_bindings _ _ _ _ U)as(Lu & Gu).
destruct(store_keeps_bindings _ _ _ _ V)as(Lv & Gv).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Lu;exact E).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite Lu;exact Msg).
destruct(copy_access_handle s u e msg 168 152 E Msg U)as(A & K1).
destruct(copy_access_handle u v e msg 176 160 Eu Mu V)as(B & K2).
assert(Pre:forall a,outside_snapshot e a ->memory v a=memory s a).
{ intros a Out;rewrite K2,K1;[reflexivity|apply Out;cbn;tauto|apply Out;cbn;tauto]. }
assert(Msv:forall i,i=152 \/ i=160 ->load_table(memory v)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite Pre by exact(proj1(Sep i I));reflexivity. }
assert(S160:=Sep 160 (or_intror eq_refl)).
assert(Ev:has_word v(strlit "e")e)by(unfold has_word;rewrite Lv;exact Eu).
assert(Mv:has_word v(strlit "msg")msg)by(unfold has_word;rewrite Lv;exact Mu).
assert(SM:load_table(memory u)msg 160=load_table(memory s)msg 160).
{ unfold load_table;rewrite K1 by(apply(proj1 S160);cbn;tauto);reflexivity. }
rewrite SM in B.
destruct(published_snapshot_counts v t e msg ret (mapped_preserved _ _ _ _ V(mapped_preserved _ _ _ _ U Map))
ltac:(unfold empty_word;rewrite Gv,Gu;exact Empty) Ev Mv
ltac:(apply(proj1 S160);cbn;tauto)
ltac:(rewrite Msv by auto;apply(proj2 S160);cbn;tauto) Tail)as(Accessible & C & D & Keep).
rewrite !Msv in C,D by auto.
assert(Final:forall i,i=152 \/i=160 ->
load_table(memory t)(load_table(memory s)msg i)24=load_table(memory v)(load_table(memory s)msg i)24).
{ intros i I;pose proof(proj2(Sep i I))as Off;unfold load_table at 1 3;rewrite Keep by(apply Off;cbn;tauto);reflexivity. }
assert(Dom:forall i,i=152 \/i=160 ->memaddrs t(load_table(memory s)msg i+n2w 24)%w).
{ intros i I;rewrite <-(Msv i I);exact(Accessible i I). }
split.
{ intros frame SepF;apply(holds_local frame (memory s)(memory t));intros a Cell;pose proof(SepF a Cell)as Out.
rewrite Keep by(apply Out;cbn;tauto);apply Pre;exact Out. }
split.
{ unfold copied_access_handles;split;unfold load_table at 1.
- rewrite Keep,K2 by frame_offsets;unfold gas_cell in A;rewrite A;reflexivity.
- rewrite Keep by frame_offsets;unfold gas_cell in B;rewrite B;reflexivity. }
split.
- exists(load_table(memory s)msg 152),(load_table(memory v)(load_table(memory s)msg 152)24),(load_table(memory t)(load_table(memory s)msg 152)24).
split;[unfold gas_cell;rewrite Keep,K2 by frame_offsets;exact A|split;[exact C|]].
split;[apply load_cell_word|split;[apply Dom;auto|rewrite Final by auto;lia]].
- exists(load_table(memory s)msg 160),(load_table(memory v)(load_table(memory s)msg 160)24),(load_table(memory t)(load_table(memory s)msg 160)24).
split;[unfold gas_cell;rewrite Keep by frame_offsets;exact B|split;[exact D|]].
split;[apply load_cell_word|split;[apply Dom;auto|rewrite Final by auto;lia]].
Qed.

Lemma snapshot_suffix_footprint {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
forall a,outside_snapshot e a ->memory t a=memory s a.
Proof.
intros Map Empty E Msg Run a Out.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & First & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & Second & Tail).
destruct(store_keeps_bindings _ _ _ _ First)as(L & G).
destruct(store_keeps_bindings _ _ _ _ Second)as(L' & G').
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite L;exact E).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite L;exact Msg).
destruct(copy_access_handle s u e msg 168 152 E Msg First)as(_ & K1).
destruct(copy_access_handle u v e msg 176 160 Eu Mu Second)as(_ & K2).
destruct(account_count_published v t e msg ret (mapped_preserved _ _ _ _ Second(mapped_preserved _ _ _ _ First Map))
ltac:(unfold has_word;rewrite L';exact Eu) ltac:(unfold has_word;rewrite L';exact Mu) Tail)
as(_ & q & last & _ & K3 & Mq & Gq & Mmsg & Eq & Body & End).
destruct(storage_count_published q last e msg ret Mq Eq Mmsg Body)as(_ & z & _ & K4 & Ez & Gz & Done).
assert(EmptyZ:empty_word z)by(unfold empty_word;rewrite Gz,Gq,G',G;exact Empty).
rewrite End,(after_snapshot_frame z last e a ret Ez EmptyZ),K4,K3,K2,K1 by (exact Done || (apply Out;cbn;tauto));reflexivity.
Qed.
End Qzd7b.

Module Qzd7c.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2bc Qz2b9 Qz2bb.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import Qz18.
Theorem frame_bitmap_low_cells {F} (s t:state 64 F) e msg fp sp len gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) bm,(forall a,w2n a<w2n fp ->memory u a=memory s a) /\gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
gas_cell u e 80=panSem.Word bm /\ has_word u (strlit "e") e /\ has_word u (strlit "msg") msg /\
w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert (Transfer:forall i,i<80 -> gas_cell u e i=gas_cell s e i).
{ intros i Small;unfold gas_cell;rewrite Other;[change (memory z (e+n2w i)%w=memory s (e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia|].
intro Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (MapU:mapped s -> mapped u) by (intro Map;apply (mapped_preserved _ _ _ _ Put);exact (mapped_preserved _ _ _ _ Call Map)).
assert(Far:forall a,w2n a<w2n fp ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;left;lia|intro Eq;subst a;rewrite frame_slot_offset in Above by lia;lia]. }
exists u,last,bm;repeat first [assumption|reflexivity|split];try solve [unfold has_word;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
End Qzd7c.

Module Qzd7d.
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
Import Qz3 Qz5 Qz1 Qz67 Qz4d Qz2b6 Qz2bd Qz2be Qz18 Qz74 Qz55 Qz56 Qz26 Qz89 Qz8c Qzde Qz51 Qzf5 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4a Qz2bf Qz50 Qzd4.
Import Qz16d Qzef Qzd0.
Import Qz2c2.
Definition low_frame_effect {F} f args:=forall (s t:state 64 F) vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->empty_word s ->w2n a<w2n fp ->
extra.OPT_MMAP(eval s) args=Some vs ->lookup_code(code s) f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Lemma low_constructor_effect {F} (s t:state 64 F) fp sp e bytes a v:
w2n sp<=w2n e ->w2n a<w2n fp ->scratch_constructor_post s t fp sp bytes v ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->empty_word s ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp (w & Empty);destruct Post as(base & low & R & Order & Alloc & End & Gl & Same).
split;[exists low;rewrite Gl,!FLOOKUP_UPDATE;repeat split;auto;lia|].
split;[exists w;rewrite Gl,FLOOKUP_UPDATE;exact Empty|split;[apply Same;left;lia|exists base;exact R]].
Qed.
Lemma low_list_effect {F} : @low_frame_effect F (strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (low_constructor_effect entry t fp sp e 24 a ret Below Hi
(scratch_list_region entry t fp sp (n2w 4) ret (proj1 M) eq_refl Fp Sp Order B) Fp Empty).
Qed.
Lemma low_table_effect {F} : @low_frame_effect F (strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (low_constructor_effect entry t fp sp e 88 a ret Below Hi
(scratch_table_region entry t fp sp (n2w 20) (n2w 4) ret (proj1 M) eq_refl eq_refl Fp Sp Order B) Fp Empty).
Qed.

Lemma low_count_effect {F} args:@low_frame_effect F (strlit "htab_count") args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP guest_table(strlit "htab_count")=Some([(strlit "t",One)],(function_body guestFn_htab_count,One))) by (vm_compute;reflexivity).
pose proof(Lookup) as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(returned_expression _ _ _ _ Run) as R;destruct(read_one_scalar _ _ _ R) as ([w] & ->).
rewrite evaluate_eqn in Run;cbn [function_body guestFn_htab_count body evaluate_body] in Run;cbv [function_body guestFn_htab_count body] in R;rewrite R in Run.
destruct(_<=?_) in Run;[injection Run as <-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition low_tail_preserves_message {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e+280<=dimword 64 /\w2n a<w2n fp) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma low_field_tail {F} keys off rhs p: w2n off<280 ->scalar_field keys rhs ->@low_tail_preserves_message F keys p ->
@low_tail_preserves_message F keys (Seq(Store(Qz1.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;intro Eq;subst a;destruct Ar as(sp & _ & _ & Ord & Below);destruct Sep as(Room & Sep);unfold word_add in Sep;rewrite w2n_n2w in Sep;rewrite N.mod_small in Sep by lia;lia.
Qed.

Lemma low_returned_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@low_frame_effect F f args ->@low_tail_preserves_message F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e+280<=dimword 64 /\w2n a<w2n fp) ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(tauto) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma low_bind_field_tail {F} keys k f args p:k<>strlit "e" ->@low_frame_effect F f args ->
@low_tail_preserves_message F (k::keys) p ->@low_tail_preserves_message F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(low_returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma low_assign_field_tail {F} keys k f args p:k<>strlit "e" ->@low_frame_effect F f args ->
@low_tail_preserves_message F (k::keys) p ->@low_tail_preserves_message F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(low_returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem low_frame_tail_outside {F}:@low_tail_preserves_message F [strlit "msg"] after_bitmap.
Proof.
apply(low_bind_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@low_list_effect F)).
do 3 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(low_bind_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@low_table_effect F)).
do 3 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(low_bind_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@low_count_effect F _)).
apply low_field_tail;[vm_compute;reflexivity|cbn;auto|].
apply(low_assign_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@low_count_effect F _)).
do 4 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End Qzd7d.

Module Qzd7e.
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
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bf Qz2bd Qz2b6 Qz18 Qz4a Qzde Qz2c0 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2c1.
Import Qz2c2 Qz2c3 Qzd7c Qzd7d Qz63 Qz61d Qz76.
Theorem frame_new_preserves_heap {F} (s t:state 64 F) msg fp sp len gas bank ret:
mapped s ->guest_arenas s ->empty_word s ->has_word s (strlit "msg") msg ->
FLOOKUP(globals s) frame_key=Some(ValWord fp) ->FLOOKUP(globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros Map Arena Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
pose proof(frame_new_keeps_arenas s t _ Map Arena E Logic.I)as Final.
destruct Arena as(h0 & f0 & s0 & (_ & F0 & _) & (_ & _ & Floor0 & _)).
change(FLOOKUP(globals s) frame_key=Some(ValWord f0))in F0;rewrite Fp in F0;injection F0 as <-.
destruct Final as(h1 & f1 & s1 & (_ & F1 & _) & (_ & _ & Floor1 & _)).
destruct(frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & Key & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:gas_cell u msg 120=panSem.Word len) by (unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len).
destruct(initialized_frame_fields u last e msg lo hi len gas bank ret (MapU Map) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run)as(_ & _ & _ & _ & spare & LastFloor & _).
change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord lo))in LastFloor.
rewrite Gt,LastFloor in F1;injection F1 as <-.
destruct(frame_bitmap_low_cells u last e msg lo hi len gas bank ret (proj1(MapU Map)) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run)
as (v & endstate & bm & Far' & _ & _ & _ & Ev & Mv & Base & Size & Globals & MapV & Mt' & _ & Tail).
assert(Ar:scratch_below v lo e) by (exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:empty_word v) by (unfold empty_word;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals [strlit "msg"] v) by (intros k [<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(low_frame_tail_outside v endstate lo e a ret (MapV(MapU Map)) Ar EmptyV Ev K ltac:(pose proof(w2n_lt sp);lia) Tail),Far',Far by lia;reflexivity.
Qed.
End Qzd7e.

Module Qzd7f.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qze0 Qz81 Qz55 Qz54.
Open Scope N_scope.
Local Opaque evaluate.
Lemma caller_path_exit_frame {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\state_frame t=state_frame last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite H0;destruct(bool_decide _) eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
destruct H0 as (vs & Args & Look & Cl).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qzd7f.
