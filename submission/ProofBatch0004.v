From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.string Require string.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QbMv.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Local Transparent Yi guestAst.
Example Yb2q : FLOOKUP Yi(strlit "htab_find_leaf") =
Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YjyU := YfvV |+ (strlit "htab_find_leaf",Yb2u).
Definition lookup_table := Yaly(Yaly YjyU guestAst)guestAst.
Lemma YjyW {F} : @YK0 F lookup_table.
Proof.
apply Yhhn,Yhhn,YasG; [apply Ylxc,YhL9|].
eapply YayY; [exact Yb2q|exact leaf_budget].
Qed.
End QbMv.

Module QaoU.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Lemma Ylxd {F} m path p n b : @YK0 F m ->
@Ysi F(site path p)n -> surround_price m path p n = Some b -> @Ysi F p b.
Proof.
intros S. revert p b. induction path as[|edge path IH];intros p b core check.
- injection check as <-. exact core.
- destruct edge;destruct p;cbn[surround_price]in check;try discriminate check;cbn[site]in core.
+ apply Yapv;exact(IH _ _ core check).
+ match type of check with context[FLOOKUP m ?name] => destruct(FLOOKUP m name)as[c|]eqn:L end; [|discriminate check].
destruct(surround_price m path p n)as[k|]eqn:Q; [|discriminate check].
injection check as <-. apply YcDE; [exact(S _ _ L)|exact(IH _ _ core Q)].
+ destruct(surround_price m path p1 n)as[k|]eqn:Q; [|discriminate check].
destruct(summarize m p2)as[c|]eqn:A; [|discriminate check].
injection check as <-. apply YayZ; [exact(IH _ _ core Q)|exact(YblU _ S _ _ A)].
+ destruct(summarize m p1)as[c|]eqn:A; [|discriminate check].
destruct(surround_price m path p2 n)as[k|]eqn:Q; [|discriminate check].
injection check as <-. apply YayZ; [exact(YblU _ S _ _ A)|exact(IH _ _ core Q)].
Qed.

Local Transparent Yi guestAst.
Example database_declarations :
FLOOKUP Yi(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(Yh guestFn_htab_first_diff,One)) /\
FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)) /\
FLOOKUP Yi(strlit "nodedb_build")=Some([(strlit "slice_arr",One);(strlit "n",One)],(Yh guestFn_nodedb_build,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YcOn := lookup_table |+ (strlit "htab_first_diff",Yclh).
Lemma YfPH {F} : @YK0 F YcOn.
Proof.
apply YasG; [exact YjyW|].
eapply YayY; [exact(proj1 database_declarations)|].
apply Y9q,YfYS.
Qed.
Definition Ygb1 := surround_price YcOn Ybs7(Yh guestFn_htab_set)Yb1B.
Definition database_price := match Ygb1 with None => None | Some b =>
option_map(N.add 62) (summarize(YcOn |+ (strlit "htab_set",b))YaqK)end.

Definition Yezr := 340282366920938463481821352263661112686.
Definition YeLy := 6277101735386680763835789438114479303120512280952185905875.
Example db_prices_checked : Ygb1=Some Yezr /\ database_price=Some YeLy.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yi7q {F} : @Y2s F(strlit "htab_set")Yezr.
Proof.
eapply YayY; [exact(proj1(proj2 database_declarations))|].
exact(Ylxd YcOn Ybs7 _ _ _ YfPH YgbQ(proj1 db_prices_checked)).
Qed.
Definition YcUv := YcOn |+ (strlit "htab_set",Yezr).
Lemma YgbT {F} : @YK0 F YcUv.
Proof. apply YasG; [exact YfPH|exact Yi7q]. Qed.

Theorem Yilx {F} : @Y2s F(strlit "nodedb_build")YeLy.
Proof.
eapply YayY; [exact(proj2(proj2 database_declarations))|].
pose proof(proj2 db_prices_checked)as check. unfold database_price in check.
rewrite(proj1 db_prices_checked)in check. fold YcUv in check.
destruct(summarize YcUv YaqK)as[n|]eqn:calc; [|discriminate check].
injection check as <-. apply YilQ. exact(YblU YcUv YgbT _ _ calc).
Qed.
Definition YfMa := YcUv |+ (strlit "nodedb_build",YeLy).
Lemma YilH {F} : @YK0 F YfMa.
Proof. apply YasG; [exact YgbT|exact Yilx]. Qed.
End QaoU.

Module QKa.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq.
Local Opaque Yi guestAst.



Import Qwi.
Definition Ya9y i := Assign Local i(panLang.Shift ast.Lsr(Var Local i) (Const(n2w 8))) : prog 64.
Lemma Ye7C {F} i rest(s : state 64 F)w :
Ya s i w -> counter_effect i rest = Some 0 ->
let '(r,t) := evaluate(Seq(Ya9y i)rest,s)in Yuo i(word_lsr w 8)r t.
Proof.
intros V K. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Ya9y i)). cbn[Ya9y evaluate_body].
assert(A : eval s(panLang.Shift ast.Lsr(Var Local i) (Const(n2w 8))) = Some(ValWord(word_lsr w 8))).
{ cbn[eval extra.OPT_MMAP]. rewrite V. reflexivity. }
rewrite A.
destruct(is_valid_value s Local i(ValWord(word_lsr w 8)))eqn:valid; [|exact Logic.I].
match goal with |- context[evaluate(rest,?entry)] =>
assert(D : Ya entry i(word_lsr w 8))by(unfold Ya;cbn[set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct(decide _);congruence);
pose proof(Yor i rest 0 K entry(word_lsr w 8)D)as T;
destruct(evaluate(rest,entry));rewrite(proj1 WORD_ADD_0)in T;exact T end.
Qed.

Definition Yd3G i := Cmp Lower(Const(n2w 0)) (Var Local i) : exp 64.
Theorem YlGe {F} i rest ticks(K : counter_effect i rest = Some 0)
(cost : source_cost(Seq(Ywp i)rest) = Some ticks) :
forall(s : state 64 F)w,Ya s i w ->
clock s <= (1+ticks)*w2n w +
clock(snd(evaluate(While(Yd3G i) (Seq(Ywp i)rest),s))).
Proof.
intros s w. remember(w2n w)as k eqn:R. revert s w R.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s w -> W. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
cbn[Yd3G eval]. rewrite W. cbn[ValWord word_cmp]. rewrite word_lo_w2n.
change(w2n(n2w 0:word 64))with 0.
destruct(0 <? w2n w)eqn:cmp; [change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true|change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbn[snd];lia].
apply N.ltb_lt in cmp.
destruct(clock s =? 0)eqn:C; [apply N.eqb_eq in C;lia|]. apply N.eqb_neq in C.
assert(pred : w2n(w-n2w 1)%w = w2n w-1).
{ rewrite word_sub_w2n; [reflexivity|rewrite word_ls_w2n;change((1 <=? w2n w) = true);apply N.leb_le;lia]. }
pose proof(YdoS i rest(dec_clock s)w W K)as step.
pose proof(YCX _ _ cost(dec_clock s))as B.
destruct(evaluate(Seq(Ywp i)rest,dec_clock s))as[[r|]t]eqn:E.
- destruct r;cbn[Yuo clock dec_clock set_clock snd]in *;try contradiction;nia.
- specialize(IH(w2n(w-n2w 1)%w)ltac:(rewrite pred;lia)t(w-n2w 1)%w eq_refl step).
cbn[clock dec_clock set_clock snd]in *;rewrite pred in IH;nia.
Qed.


Definition YaXl i := Cmp NotEqual(Var Local i) (Const(n2w 0)) : exp 64.
Lemma Ylbj {F} i rest(keep:counter_effect i rest=Some 0)
(free:source_cost(Seq(Ya9y i)rest)=Some 0)fuel :
forall(s:state 64 F)w,Ya s i w -> w2n w < 256^fuel ->
clock s <= fuel + clock(snd(evaluate(While(YaXl i) (Seq(Ya9y i)rest),s))).
Proof.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0).
intros s w W small. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
cbn[YaXl eval];rewrite W;cbn[ValWord word_cmp].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbn[snd];lia.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
assert(nz:0<w2n w).
{ destruct(N.eq_dec(w2n w)0);[|lia]. assert(w=n2w 0)by(apply word_eq_w2n;exact e).
apply(proj2(bool_decide_spec _))in H;congruence. }
assert(pos:n<>0)by(intros ->;cbn in small;lia).
assert(shr:w2n(word_lsr w 8)<256^(n-1)).
{ rewrite w2n_lsr. apply N.div_lt_upper_bound;[discriminate|]. change(w2n w<256*256^(n-1)).
rewrite <- N.pow_succ_r' ;replace(N.succ(n-1))with n by lia;exact small. }
destruct(clock s=?0)eqn:clk;[apply N.eqb_eq in clk;lia|]. apply N.eqb_neq in clk.
pose proof(Ye7C i rest(dec_clock s)w W keep)as P.
pose proof(YCX _ _ free(dec_clock s))as B.
destruct(evaluate(Seq(Ya9y i)rest,dec_clock s))as[[r|]u]eqn:E.
+ destruct r;cbn[Yuo snd clock dec_clock set_clock]in *;try contradiction;lia.
+ specialize(IH(n-1)ltac:(lia)u(word_lsr w 8)P shr).
cbn[snd clock dec_clock set_clock]in *;lia.
Qed.
End QKa.

Module Qb1h.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import QKa.
Definition Ya2i(d:decl 64) : prog 64 :=
match Yh d with Dec _ _ _(Seq(While _(Seq _ tail))_) =>tail | _=>panLang.Skip end.
Definition YbCH := While(YaXl(strlit "v"))
(Seq(Ya9y(strlit "v")) (Ya2i guestFn_rlp_be_len)).
Definition Ycge := While(Yd3G(strlit "i"))
(Seq(Ywp(strlit "i")) (Ya2i guestFn_rlp_put_be)).
Lemma YhHx {F} : @YPd F YbCH 8.
Proof.
intros s _. destruct(FLOOKUP(locals s) (strlit "v"))as[[[w]|xs|nm xs]|]eqn:W.
1: exact(Ylbj(strlit "v") (Ya2i guestFn_rlp_be_len)eq_refl eq_refl 8 s w W(w2n_lt w)).
all: unfold YbCH;rewrite evaluate_eqn;cbn[evaluate_body YaXl eval];rewrite W;cbn[snd];lia.
Qed.
Lemma YhHA {F} : @YPd F Ycge(dimword 64-1).
Proof.
intros s _. destruct(FLOOKUP(locals s) (strlit "i"))as[[[w]|xs|nm xs]|]eqn:W.
1: { pose proof(YlGe(strlit "i") (Ya2i guestFn_rlp_put_be)0 eq_refl eq_refl s w W).
pose proof(w2n_lt w). unfold Ycge;lia. }
all: unfold Ycge;rewrite evaluate_eqn;cbn[evaluate_body Yd3G eval];rewrite W;change(clock s<=dimword 64-1+clock s);apply N.le_add_l.
Qed.
Definition Yee3:= YfMa |+ (strlit "rlp_be_len",8) |+ (strlit "rlp_put_be",dimword 64-1).
Lemma Yee4 {F} : @YK0 F Yee3.
Proof.
apply YasG;[apply YasG;[apply YilH|]|].
- eapply(YayY _[(strlit "v",One)] (Yh guestFn_rlp_be_len)One).
+ vm_compute;reflexivity.
+ apply Y9q;intros s M. refine(Ya3z _ _ _ _ _ _ s(proj1 M)).
change(@YPd F(Seq YbCH(panLang.Return(Var Local(strlit "n"))))8).
change 8 with(8+0). apply YbPK;[apply YhHx|apply Ybe4;reflexivity].
- eapply(YayY _[(strlit "dst",One);(strlit "v",One);(strlit "n",One)] (Yh guestFn_rlp_put_be)One).
+ vm_compute;reflexivity.
+ apply Y9q;intros s M. refine(Ya3z _ _ _ _ _ _ s(proj1 M)).
change(@YPd F(Seq Ycge(panLang.Return(Const(n2w 0)))) (dimword 64-1)).
rewrite <- (N.add_0_r(dimword 64-1)). apply YbPK;[apply YhHA|apply Ybe4;reflexivity].
Qed.
End Qb1h.

Module QtV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import Qb1h.
Definition Yf6l := List.map strlit["rlp_header_len";"rlp_list_header_len";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"rlp_put_u256";"encode_header";"header_hash"].
Definition YaOm := fold_left YalW Yf6l Yee3.
Lemma Ycoy {F} : @YK0 F YaOm.
Proof.
unfold YaOm. generalize(@Yee4 F). generalize Yee3.
induction Yf6l as[|f fs IH];intros table sound;cbn[fold_left]; [exact sound|apply IH,Ybaq,sound].
Qed.
End QtV.

Module QcSz.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import QtV.
Definition Yb9v := fold_left YalW(List.map strlit["rlp_fail";"rlp_read_length";"rlp_item_header"])YaOm.
Lemma YgXI {F} : @YK0 F Yb9v.
Proof. unfold Yb9v;cbn[List.map fold_left];apply Ybaq,Ybaq,Ybaq,Ycoy. Qed.
End QcSz.

Module Qcfm.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
 
Lemma Ykcl {F} g body(P:state 64 F -> Prop) (potential:state 64 F -> N)
(step:forall s v r u,P s -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate(body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
match r with
| None | Some panSem.Continue => P u /\ potential u < potential s /\
clock s+potential u <= potential s+clock u
| _ => clock s<=potential s+clock u end) :
forall s r t,P s -> evaluate(While g body,s)=(r,t) -> r<>Some TimeOut ->
clock s<=potential s+clock t.
Proof.
intro s;remember(potential s)as fuel eqn:rank;revert s rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s rank r t inv E good;subst fuel.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as <- <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb]in E;[injection E as <- <-;lia|].
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
specialize(step s v res u inv G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as H.
destruct res as[res|];[destruct res|];try solve[injection E as <- <-;exact H].
all: destruct H as(P' & smaller & spent);pose proof(IH _ smaller u eq_refl r t P' E good);lia.
Qed.
End Qcfm.

Module QaFZ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import QtV.
Import QcSz Qcfm.
Definition YtU := match Yh guestFn__rlp_validate_items_body with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)_))))=> (g,b)
| _=>(Const(n2w 0),panLang.Skip)end.
Definition Yd3S := YalW Yb9v(strlit "scratch_alloc").
Definition YlHr := summarize Yd3S(snd YtU).
Definition Yd3R := 36893488147419103248.
Lemma YlHt : YlHr=Some Yd3R.
Proof. vm_compute;reflexivity. Qed.
Lemma YlHz {F} : @YK0 F Yd3S.
Proof. exact(Ybaq _ _(@YgXI F)). Qed.
Local Opaque Yd3S YtU Yb9v.
Theorem YlHu {F} : @Ysi F(snd YtU)Yd3R.
Proof. exact(YblU Yd3S(@YlHz F) (snd YtU)Yd3R YlHt). Qed.
End QaFZ.

Module QawX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QvO QU QaY QaFZ.
Open Scope N_scope.

Definition YbxT name i := Assign Local name(panLang.Load One(increment(strlit "top") (n2w i))).
Definition Yc55 := Seq(YbxT(strlit "pos")0)
(Seq(YbxT(strlit "end")8) (YbxT(strlit "top")16)).



Lemma Yc57 {F} (s t:state 64 F)key i top w :
Ya s(strlit "top")top -> memory s(top+n2w i)%w=Word w ->
evaluate(YbxT key i,s)=(None,t) ->
t=set_locals(locals s |+ (key,ValWord w))s.
Proof.
intros T M E;unfold YbxT in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
pose proof(Ybc s _ _(n2w i)T)as A.
assert(L:forall v,eval s(panLang.Load One(increment(strlit "top") (n2w i)))=Some v -> v=ValWord w).
{ intros v H;change(match eval s(increment(strlit "top") (n2w i))with
| Some(Val(Word a))=>mem_load One a(memaddrs s) (memory s) (structs s)
| _=>None end=Some v)in H.
rewrite A in H;cbn[ValWord mem_load mem_load_f]in H.
destruct(classical_dec(pred_set.IN(top+n2w i)%w(memaddrs s)));[rewrite M in H;injection H as <-;reflexivity|discriminate H]. }
destruct(eval s _)as[v|]eqn:V;[|discriminate E].
specialize(L _ eq_refl);subst v;destruct(is_valid_value _ _ _ _);[injection E as <-;reflexivity|discriminate E].
Qed.

Theorem Ye0P {F} (s t:state 64 F)top finish floor base limit outer rest :
Ya s(strlit "top")top -> frames(memory s)floor base limit top finish(outer::rest) ->
evaluate(Yc55,s)=(None,t) ->
exists prev,frames(memory t)floor base limit prev outer rest /\
Yrd base finish<=Yrd base outer /\
t=set_locals(((locals s |+ (strlit "pos",ValWord finish)) |+ (strlit "end",ValWord outer)) |+ (strlit "top",ValWord prev))s.
Proof.
intros T(_ & _ & _ & _ & M0 & M8 & le & prev & M16 & chain)E.
destruct(Ya3 _ _ _ _ E)as(u & A & tail).
destruct(Ya3 _ _ _ _ tail)as(v & B & C).
assert(M0':memory s(top+n2w 0)%w=Word finish)by(rewrite(proj1 WORD_ADD_0);exact M0).
apply(Yc57 _ _ _ _ _ _ T M0')in A;subst u.
apply(Yc57 _ _ _ _ top outer)in B;[subst v| |exact M8].
- apply(Yc57 _ _ _ _ top prev)in C;[subst t| |exact M16].
+ exists prev;repeat split;assumption || reflexivity.
+ unfold Ya;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold Ya;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;exact T.
Qed.
End QawX.

Module QbBS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QU QvO QawX QaFZ QaY.
Open Scope N_scope.

Definition Ybzr {F} (s:state 64 F)floor :=
exists p low:word 64,FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\ w2n p=floor /\ w2n low<=floor.

Definition YAq {F} (s:state 64 F)base limit pos finish top floor ends :=
Ya s(strlit "pos")pos /\ Ya s(strlit "end")finish /\
Ya s(strlit "top")top /\ Yrd base pos<=Yrd base finish /\
frames(memory s)floor base limit top finish ends /\ (ends<>[] -> Ybzr s floor).

Definition YaaF base limit pos(ends:list(word 64)) :=
YaP3(limit-Yrd base pos) (N.of_nat(List.length ends)).
Definition YaXR {F} base limit(s:state 64 F)n :=
(Ya s(strlit "go") (n2w 0) /\ n=0) \/
exists pos finish top floor ends,YAq s base limit pos finish top floor ends /\
n=YaaF base limit pos ends.

Lemma Ykbw {F} (s t:state 64 F)base limit pos finish top floor ends :
YAq s base limit pos finish top floor ends -> pos=finish -> top<>n2w 0 ->
evaluate(Yc55,s)=(None,t) ->
exists n,n<YaaF base limit pos ends /\ YaXR base limit t n.
Proof.
intros(P & E & T & le & chain & Floor) -> nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ye0P _ _ _ _ _ _ _ _ _ T chain R)as(prev & tail & order & U).
exists(YaaF base limit finish rest);split.
- unfold YaaF;cbn[List.length];rewrite Nat2N.inj_succ;unfold YaP3;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold YAq;subst t.
assert(Hfloor:Ybzr s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.

Definition YbcO := match snd YtU with If _ p _=>p | _=>panLang.Skip end.
Example complete_item_shape :
YbcO = If(Cmp asm.Equal(Var Local(strlit "top")) (Const(n2w 0)))
(Assign Local(strlit "go") (Const(n2w 0)))Yc55.
Proof. reflexivity. Qed.
Lemma YiLm {F} (s t:state 64 F)base limit pos finish top floor ends :
YAq s base limit pos finish top floor ends -> pos=finish ->
evaluate(YbcO,s)=(None,t) ->
exists n,n<YaaF base limit pos ends /\ YaXR base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos & End & Top & Ord & Stack & Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(YanP _ _ _ _ E)as(v & H & L);injection H as <-.
exists 0;split;[unfold YaaF,YaP3;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(Ykbw s t base limit pos finish top floor ends);
[unfold YAq;auto 8|exact P|exact Diff|exact E].
Qed.
End QbBS.

Module QaC.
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
Import QU.
Open Scope N_scope.

Import QbBS.
Definition YcP {F} (s t:state 64 F)key :=
set_locals(res_var(locals t) (key,FLOOKUP(locals s)key))t.

Lemma YdH {F} name sh e p(s t:state 64 F) :
evaluate(Dec name sh e p,s)=(None,t) ->
exists v u,eval s e=Some v /\ evaluate(p,set_var name v s)=(None,u) /\ t=YcP s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _);[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:B.
intros[= -> <-];exists v,u;auto.
Qed.

Lemma Yhj {F} name sh f es p(s t:state 64 F) :
evaluate(DecCall name sh f es p,s)=(None,t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\ t=YcP s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_ && _)%bool;[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.

Definition Yj6d key := key<>strlit "pos" /\ key<>strlit "end" /\ key<>strlit "top".
Lemma YcI {F} (s t:state 64 F)key name w : key<>name ->
Ya t name w -> Ya(YcP s t key)name w.
Proof.
intros D W;unfold YcP,Ya;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
destruct(decide _);congruence.
Qed.
Lemma YdDq {F} (s t:state 64 F)key base limit pos finish top floor ends :
Yj6d key -> YAq t base limit pos finish top floor ends ->
YAq(YcP s t key)base limit pos finish top floor ends.
Proof.
intros(A & B & C) (P & E & T & H);split;[apply YcI;assumption|].
split;[apply YcI;assumption|split;[apply YcI;assumption|exact H]].
Qed.
End QaC.

Module Qg1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Definition indexed_address base key scale : exp 64 := Op Add[Var Local base;
if scale=?1 then Var Local key else Panop Mul[Var Local key;Const(n2w scale)]].
Lemma YgXB(w:word 64) : (w*n2w 1)%w=w.
Proof. exact(proj1(proj2(proj2(proj2(WORD_MULT_CLAUSES w w))))). Qed.
Definition Ygh(p i:word 64)scale := (p+i*n2w scale)%w.
Lemma Yud {F} (s:state 64 F)base key p i scale :
Ya s base p -> Ya s key i ->
eval s(indexed_address base key scale)=Some(ValWord(Ygh p i scale)).
Proof.
intros P I;unfold indexed_address,Ygh;destruct(N.eqb_spec scale 1)as[->|].
- cbn[eval extra.OPT_MMAP];rewrite P,I. change(Some(ValWord(p+(i+n2w 0))%w)=Some(ValWord(p+i*n2w 1)%w)).
rewrite(proj1 WORD_ADD_0),YgXB;reflexivity.
- cbn[eval extra.OPT_MMAP];rewrite P,I. change(Some(ValWord(p+((i*n2w scale)+n2w 0))%w)=Some(ValWord(p+i*n2w scale)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YajT {F} (s:state 64 F)base key scale v :
eval s(indexed_address base key scale)=Some v ->
exists p i,Ya s base p /\ Ya s key i /\ v=ValWord(Ygh p i scale).
Proof.
unfold indexed_address;destruct(N.eqb_spec scale 1)as[->|nz];cbn[eval extra.OPT_MMAP];
destruct(FLOOKUP(locals s)base)as[[[p]|fs|nm fs]|]eqn:P,
(FLOOKUP(locals s)key)as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
- intro H;change(Some(ValWord(p+(i+n2w 0))%w)=Some v)in H;injection H as <-.
exists p,i;split;[exact P|split;[exact I|unfold Ygh;rewrite(proj1 WORD_ADD_0),YgXB;reflexivity]].
- intro H;change(Some(ValWord(p+((i*n2w scale)+n2w 0))%w)=Some v)in H;injection H as <-.
exists p,i;split;[exact P|split;[exact I|unfold Ygh;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.

Definition Yba0(byte:bool)a : exp 64 := if byte then LoadByte a else panLang.Load One a.
Lemma Y5V {F} byte a(s:state 64 F)v :
memaddrs s=ordinaryDomain -> eval s(Yba0 byte a)=Some v ->
exists w,eval s a=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M;destruct byte;cbn[Yba0 eval is_wf_shape];destruct(eval s a)as[[[w]|xs|nm xs]|];try discriminate.
- unfold mem_load_byte;destruct(memory s(byte_align w));destruct(classical_dec _)as[D|];[|discriminate].
intros _;exists w;split;[reflexivity|apply YaXv;now rewrite <-M].
- unfold mem_load;cbn[mem_load_f];destruct(classical_dec _)as[D|];[|discriminate].
intro;exists w;split;[reflexivity|rewrite M in D;destruct(YBS _ D);lia].
Qed.
End Qg1.

Module Qa6m.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Lemma YfgE {F} (project:word 64->N)key guard body limit b
(next:forall w,project w<limit -> project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,Ya s key w /\ project w<limit) :
nested_stride key body=Some 1 -> @Ysi F body b ->
@Ysi F(While guard body) ((1+b)*limit).
Proof.
intros stride price s r t M E good.
set(remaining:=fun st:state 64 F=>limit-Yuf project st key).
assert(bounded:clock s<=(1+b)*remaining s+clock t).
{ eapply(YbiZ _ _(fun st k=>mapped st /\ k=remaining st) (1+b));
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u[Map ->]G nz clk B nt.
destruct(taken st v G nz)as(w & W & Lt).
pose proof(price(dec_clock st)res u Map B nt)as spent.
pose proof(YhS key body 1 stride(dec_clock st)w W)as delta;rewrite B in delta.
unfold remaining;rewrite(YvB project _ _ _ W).
split;[cbn[clock set_clock dec_clock]in spent;lia|].
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-Yuf project u key);rewrite(YvB project _ _ _ delta),next by exact Lt.
split;[lia|split;[exact(YP _ _ _ _ B Map)|reflexivity]].
}
unfold remaining in bounded. eapply N.le_trans;[exact bounded|];apply N.add_le_mono_r,N.mul_le_mono_l;lia.
Qed.

Definition YcsZ key limit body b :=
if(limit <? dimword 64)then match nested_stride key body with Some 1=>Some((1+b)*limit)|_=>None end else None.
Lemma price_checked key limit body b n : YcsZ key limit body b=Some n ->
limit<dimword 64 /\ nested_stride key body=Some 1 /\ n=(1+b)*limit.
Proof.
unfold YcsZ;destruct(N.ltb_spec limit(dimword 64));[|discriminate].
destruct(nested_stride _ _)as[[|[p|p|]]|];try discriminate;intros[= <-];auto.
Qed.
Lemma YlF3 {F} key rhs body b n : @Ysi F body b ->
YcsZ key(YaIb rhs)body b=Some n ->
@Ysi F(While(Cmp Lower(Var Local key)rhs)body)n.
Proof.
intros B P;destruct(price_checked _ _ _ _ _ P)as(safe & stride & ->);apply(YfgE w2n key);try assumption.
- intros w lt;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
- intros s v G nz;destruct(lower_true _ _ _ _ G nz)as(w & upper & W & U & L).
exists w;split;[exact W|pose proof(YbJq _ _ _ U);lia].
Qed.
Lemma YlF1 {F} key rhs body b n : @Ysi F body b ->
YcsZ key(Y4s rhs)body b=Some n ->
@Ysi F(While(Cmp Less(Var Local key)rhs)body)n.
Proof.
intros B P;destruct(price_checked _ _ _ _ _ P)as(safe & stride & ->);apply(YfgE YfG key);try assumption.
- intros w L;apply(YTR w 1(Y4s rhs)L);lia.
- intros st v;apply Yape.
Qed.
End Qa6m.

Module QqF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Qa6m QN.
Fixpoint nested_quote m(p:prog 64) :=
match summarize m p with Some b=>Some b | None=>
match p with
| Seq a b=>YCC N.add(nested_quote m a) (nested_quote m b)
| If _ a b=>YCC N.max(nested_quote m a) (nested_quote m b)
| Dec _ _ _ b=>nested_quote m b
| DecCall _ _ f _ b | Call(Some(_,Some(_,(_,b))))f _=>
YCC(fun c n=>1+c+n) (FLOOKUP m f) (nested_quote m b)
| While(Cmp Less(Var Local key)rhs)b=>
match nested_quote m b with Some n=>YcsZ key(Y4s rhs)b n|None=>None end
| While(Cmp Lower(Var Local key)rhs)b=>
match nested_quote m b with Some n=>YcsZ key(YaIb rhs)b n|None=>None end
| _=>None end end.
Local Opaque summarize.
Theorem Ybhu {F} m(sound:@YK0 F m)p n :
nested_quote m p=Some n -> @Ysi F p n.
Proof.
revert p n;fix IH 1;intros p n P;destruct p;cbn[nested_quote]in P.
all:match type of P with context[summarize ?tbl ?p]=>destruct(summarize tbl p)eqn:C;
[injection P as <-;exact(YblU _ sound _ _ C)|]end;try discriminate P.
- apply Yapv,IH,P.
- destruct(nested_quote m p1)as[a|]eqn:A,(nested_quote m p2)as[b|]eqn:B;try discriminate P.
injection P as <-;apply YayZ;apply IH;assumption || reflexivity.
- destruct(nested_quote m p1)as[a|]eqn:A,(nested_quote m p2)as[b|]eqn:B;try discriminate P.
injection P as <-;apply Yd1X;apply IH;assumption || reflexivity.
- destruct e;try discriminate P;destruct c;try discriminate P;destruct e1;try discriminate P;destruct v;try discriminate P.
all:destruct(nested_quote m p)as[b|]eqn:B;[|discriminate P];first[eapply YlF1|eapply YlF3];[apply IH;exact B|exact P].
- destruct o as[[dest[[tag[key h]]|]]|];try discriminate P.
destruct(FLOOKUP m m0)as[b|]eqn:K,(nested_quote m h)as[a|]eqn:A;try discriminate P.
injection P as <-;apply YfdX;[exact(sound _ _ K)|apply IH;exact A].
- match type of P with context[FLOOKUP ?tbl ?f]=>destruct(FLOOKUP tbl f)as[b|]eqn:K end;destruct(nested_quote m p)as[a|]eqn:A;try discriminate P.
injection P as <-;apply YcDE;[exact(sound _ _ K)|apply IH;exact A].
Qed.

Definition YaFd m f :=
match FLOOKUP m f with Some _=>m | None=>
match FLOOKUP Yi f with
| Some(_, (p,_))=>match nested_quote m p with Some n=>m |+ (f,n)|None=>m end
| None=>m end end.
Lemma YcGV {F} m f : @YK0 F m -> @YK0 F(YaFd m f).
Proof.
intros S;unfold YaFd;destruct(FLOOKUP m f);[exact S|].
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:L;[|exact S].
destruct(nested_quote m p)eqn:P;[|exact S];apply YasG;[exact S|].
exact(YayY _ _ _ _ _ L(Ybhu _ S _ _ P)).
Qed.
End QqF.

Module QaP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU QZn Qex.
Open Scope N_scope.


Definition resumes(r:option(result 64)) := match r with
| None | Some panSem.Break | Some panSem.Continue=>True | _=>False end.
Definition Ya5E {F} key(p:prog 64) := forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> resumes r -> FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Lemma YbA9 {F} key g b : @Ya5E F key b -> @Ya5E F key(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all: first[injection E as <- <-;exact(body _ _ _ B Logic.I)|
rewrite(IH(clock u)ltac:(lia)u eq_refl t r E ok);exact(body _ _ _ B Logic.I)].
Qed.
Fixpoint framed key(p:prog 64) : bool :=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>framed key b
| Seq a b | If _ a b=>framed key a && framed key b
| Call(Some(None,None))_ _=>true
| Call(Some(Some(Local,name),None))_ _=>negb(bool_decide(key=name))
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| _=>false end.
Lemma Ya8x {F} key name(s u t:state 64 F) :
FLOOKUP(locals u)key=FLOOKUP(locals t)key ->
(key<>name -> FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
FLOOKUP(res_var(locals u) (name,FLOOKUP(locals s)name))key=FLOOKUP(locals s)key.
Proof. intros E same;rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma Ybl {F} key p : framed key p=true -> @Ya5E F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YbA9,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
eapply(Ya8x key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|reflexivity];cbn[framed]in C;cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[framed]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as <- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IHp1 A _ _ _ U ok).
+ rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction];
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as <- <-;contradiction];
destruct(negb _);[injection E as <- <-;contradiction|].
+ destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[framed]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+ injection E as <- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as <- <-.
eapply(Ya8x key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;contradiction];destruct(_ && _)%bool;injection E as <- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;contradiction.
Qed.
End QaP.

Module Qzp.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Definition Yclr := match Yh guestFn_div64by32 with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _(Seq _ p))_)))=>p | _=>panLang.Skip end.
Definition YdsK := match Yh guestFn_div64by32 with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ p)))=>p | _=>panLang.Skip end.
Lemma YfRo {F} : @YPd F(Yh guestFn_div64by32)32.
Proof.
set(i:=strlit "i").
change(Yh guestFn_div64by32)with(Dec(strlit "q")One(Const(n2w 0))
(Dec(strlit "r")One(Var Local(strlit "hi"))
(Dec i One(Const(n2w 32)) (Seq(While(YaUg i) (Seq(Ywp i)Yclr))YdsK)))).
apply Ya3z,Ya3z;intros s C;apply YafD with(w:=n2w 32);[reflexivity|].
cbv zeta;set(entry:=set_locals _ s);apply(YOE _ _ entry 32 0).
- exact(Yekc i Yclr 0 eq_refl eq_refl entry(n2w 32)
ltac:(unfold Ya,entry;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)).
- intros t _;exact(YCX YdsK 0 eq_refl t).
Qed.
Lemma Yixt {F} : @Y2s F(strlit "div64by32")32.
Proof.
eapply(YayY _[(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] (Yh guestFn_div64by32) (Comb[One;One])).
- vm_compute;reflexivity.
- apply Y9q;intros s M;exact(YfRo s(proj1 M)).
Qed.

Definition YafJ := match Yh guestFn_digits_len with Seq(While _ b)_=>b|_=>panLang.Skip end.
Definition YfPT := match YafJ with Seq a _=>a|_=>panLang.Skip end.
Definition positive_guard key := Cmp Lower(Const(n2w 0)) (Var Local key):exp 64.
Lemma Ybv8 {F} (s:state 64 F)key val :
eval s(positive_guard key)=Some(ValWord val) -> val<>n2w 0 -> exists w,Ya s key w /\ 0<w2n w.
Proof.
cbn[positive_guard eval];destruct(FLOOKUP(locals s)key)as[[[w]|xs|nm xs]|]eqn:W;try discriminate.
cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0.
destruct(N.ltb_spec 0(w2n w));[intros;exists w;split;[exact W|assumption]|intros E nz;injection E as <-;contradiction].
Qed.
Lemma YeoA {F} : @acts F(strlit "n")YafJ(fun w=>(w-n2w 1)%w).
Proof.
change YafJ with(Seq YfPT(Ywp(strlit "n"))).
apply(YceS _ _ _(fun w=>w) (fun w=>(w-n2w 1)%w));[apply Ybnb;reflexivity|].
intros s w W;rewrite evaluate_eqn;cbn[Ywp evaluate_body eval extra.OPT_MMAP];rewrite W.
change(let '(r,t):=if is_valid_value s Local(strlit "n") (ValWord(w-n2w 1)%w)then
(None,set_var(strlit "n") (ValWord(w-n2w 1)%w)s)else(Some Error,s)in Yuo(strlit "n") (w-n2w 1)%w r t).
destruct(is_valid_value _ _ _ _);[unfold Yuo,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Logic.I].
Qed.
Lemma YfPU {F} (s t:state 64 F)r : evaluate(While(positive_guard(strlit "n"))YafJ,s)=(r,t) ->
r<>Some TimeOut -> clock s<=Yuf w2n s(strlit "n")+clock t.
Proof.
intros E nt. set(rank:=fun st:state 64 F=>Yuf w2n st(strlit "n")).
assert(B:clock s<=1*rank s+clock t).
{ eapply(YbiZ _ _(fun st k=>k=rank st)1);[|reflexivity|exact E|exact nt].
intros st k val res u -> G nz clk R good.
destruct(Ybv8 _ _ _ G nz)as(w & W & pos).
pose proof(YCX YafJ 0 eq_refl(dec_clock st))as spent;rewrite R in spent.
split;[cbn[snd clock set_clock dec_clock]in spent;lia|].
unfold rank;rewrite(YvB w2n _ _ _ W).
pose proof(YeoA(dec_clock st)w W)as delta;rewrite R in delta.
destruct res as[res|];[destruct res|];try solve[exact pos|contradiction].
exists(rank u);split;[|reflexivity]. unfold rank;rewrite(YvB w2n _ _ _ delta).
rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;exact pos || (change(1<=w2n w);lia)]. }
unfold rank in B;lia.
Qed.
Lemma Yiuf {F} : @Y2s F(strlit "digits_len") (dimword 64-1).
Proof.
eapply(YayY _[(strlit "p",One);(strlit "n",One)] (Yh guestFn_digits_len)One).
- vm_compute;reflexivity.
- change(Yh guestFn_digits_len)with(Seq(While(positive_guard(strlit "n"))YafJ) (panLang.Return(Const(n2w 0)))).
rewrite <- (N.add_0_r(dimword 64-1));apply YayZ.
+ intros s r t M E nt;pose proof(YfPU _ _ _ E nt)as B.
unfold Yuf in B;destruct(FLOOKUP _ _)as[[[w]|fs|nm fs]|];try lia;pose proof(w2n_lt w);lia.
+ intros s r t M E _;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as <- <-;apply N.le_refl.
Qed.
End Qzp.

Module QzV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Lemma YfbX {F} key(s:state 64 F)w :
Ya s key w -> let '(r,t):=evaluate(Ywp key,s)in
match r with None=>Ya t key(w-n2w 1)%w|Some panSem.Continue=>False|Some panSem.Break=>False|_=>True end.
Proof.
intros W;rewrite evaluate_eqn;cbn[Ywp evaluate_body eval extra.OPT_MMAP];rewrite W.
change(let '(r,t):=if is_valid_value s Local key(ValWord(w-n2w 1)%w)then
(None,set_var key(ValWord(w-n2w 1)%w)s)else(Some(@Error 64),s)in
match r with None=>Ya t key(w-n2w 1)%w|Some panSem.Continue=>False|Some panSem.Break=>False|_=>True end).
destruct(is_valid_value _ _ _ _);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Logic.I].
Qed.
Lemma YcMD {F} key rest(s t:state 64 F)w r :
framed key rest=true -> Ya s key w ->
evaluate(Seq(Ywp key)rest,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) -> Ya t key(w-n2w 1)%w.
Proof.
intros frame W E active;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(YfbX key s w W)as sub;destruct(evaluate(Ywp key,s))as[[res|]u]eqn:U.
- injection E as Er Et;rewrite <- Er in active;destruct active as[bad|bad];[discriminate bad|injection bad as ->;contradiction].
- unfold Ya;rewrite(Ybl _ _ frame u t r E ltac:(destruct active as[->| ->];exact Logic.I));exact sub.
Qed.
Theorem YibS {F} key rest b(s t:state 64 F)r :
framed key rest=true -> @Ysi F(Seq(Ywp key)rest)b ->
mapped s -> evaluate(While(positive_guard key) (Seq(Ywp key)rest),s)=(r,t) ->
r<>Some TimeOut -> clock s<=(1+b)*Yuf w2n s key+clock t.
Proof.
intros frame cost Map E nt;eapply(YbiZ _ _(fun st k=>mapped st /\ k=Yuf w2n st key) (1+b));
[|split;[exact Map|reflexivity]|exact E|exact nt].
intros st k v res u[M ->]G nz clk B good;destruct(Ybv8 _ _ _ G nz)as(w & W & positive).
pose proof(cost(dec_clock st)_ _ M B good)as spent;rewrite(YvB _ _ _ _ W).
split;[cbn[clock set_clock dec_clock]in spent;lia|].
destruct res as[res|];[destruct res|];try exact positive.
all:pose proof(YcMD key rest(dec_clock st)u w _ frame W B ltac:(auto))as post;
exists(Yuf w2n u key);split;[rewrite(YvB _ _ _ _ post),word_sub_w2n;
[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]|split;[exact(YP _ _ _ _ B M)|reflexivity]].
Qed.
Theorem YibT {F} key rest b : framed key rest=true ->
@Ysi F(Seq(Ywp key)rest)b ->
@Ysi F(While(positive_guard key) (Seq(Ywp key)rest)) ((1+b)*(dimword 64-1)).
Proof.
intros frame price s r t M E nt;pose proof(YibS key rest b s t r frame price M E nt)as B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_r,N.mul_le_mono_l.
unfold Yuf;destruct(FLOOKUP _ _)as[[[w]|xs|nm xs]|];try lia;pose proof(w2n_lt w);lia.
Qed.

Definition YcaT := match first_loop(Yh guestFn_divmnu)with
| Some(g,b)=>While g b|None=>panLang.Skip end.
Definition Yc9y := match YcaT with While _(Seq _ q)=>q|_=>panLang.Skip end.
Definition Yc9I := FEMPTY |+ (strlit "div64by32",32).
Lemma Ye8a {F} : @YK0 F Yc9I.
Proof. unfold Yc9I;apply(@YasG F FEMPTY(strlit "div64by32")32).
- intros f b L;change(None=Some b)in L;discriminate L.
- exact(@Yixt F).
Qed.
End QzV.

Module QaOr.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import QtV.
Import Qcfm.
Definition count_guard := Cmp Lower(Var Local(strlit "off")) (Var Local(strlit "len")) : exp 64.
Definition count_body := match Yh guestFn_rlp_list_count with
| Dec _ _ _(Dec _ _ _(Seq(While _ body)_))=>body|_=>panLang.Skip end.
Definition YaUf {F} (s:state 64 F) := Yuf w2n s(strlit "off").
Definition YejT {F} := forall(s u:state 64 F)v r,
mapped s -> eval s count_guard=Some(ValWord v) -> v<>n2w 0 ->
evaluate(count_body,dec_clock s)=(r,u) -> r=None \/ r=Some panSem.Continue ->
YaUf s<YaUf u.
Lemma YdoM {F} (s:state 64 F) : YaUf s<dimword 64.
Proof. unfold YaUf,Yuf;destruct(FLOOKUP _ _)as[[[w]|a|x a]|];try apply w2n_lt;vm_compute;reflexivity. Qed.
Theorem Ye2o {F} cost :
@Y2s F(strlit "rlp_item_total")cost -> @YejT F ->
@Y2s F(strlit "rlp_list_count") ((2+cost)*dimword 64).
Proof.
intros Total Advance. eapply(YayY _[(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_count)One).
- unfold Yi;vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_rlp_list_count body]. apply Yapv,Yapv.
replace((2+cost)*dimword 64)with((2+cost)*dimword 64+0)by lia.
apply YayZ;[|apply Y9q;intros st _;apply YCX;reflexivity].
change(@Ysi F(While count_guard count_body) ((2+cost)*dimword 64)).
assert(Body:@Ysi F count_body(1+cost)).
{ replace(1+cost)with(1+cost+0)by lia. unfold count_body,Yh;cbn[guestFn_rlp_list_count body].
apply YcDE;[exact Total|apply Y9q;intros st _;apply YCX;reflexivity]. }
intros s r t M E good. set(fuel:=fun st:state 64 F=>(2+cost)*(dimword 64-YaUf st)).
enough(B:clock s<=fuel s+clock t)by(unfold fuel in B;nia).
eapply(Ykcl count_guard count_body mapped fuel);[|exact M|exact E|exact good].
intros st v o u P G nz pos exec nt.
pose proof(Body(dec_clock st)o u P exec nt)as B;cbn[clock dec_clock set_clock]in B.
assert(nonzero:0<dimword 64-YaUf st)by(pose proof(YdoM st);lia).
unfold fuel. destruct o as[res|];[destruct res|];try solve[nia].
all: split;[exact(YP _ _ _ _ exec P)|];
pose proof(Advance _ _ _ _ P G nz exec ltac:(auto))as grows;pose proof(YdoM u);split;nia.
Qed.
End QaOr.

Module QaUW.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import QtV.
Import Qcfm.
Import QaOr Qu8.
Local Abbreviation off := (strlit "off").
Local Abbreviation total := (strlit "total").
Local Abbreviation count_name := (strlit "count").
Definition Ybc9 : prog 64 := Seq
(Assign Local off(Op Add[Var Local off;Var Local total]))
(Assign Local count_name(Op Add[Var Local count_name;Const(n2w 1)])).
Lemma Ybip {F} (s:state 64 F)i j x y :
Ya s i x -> Ya s j y -> eval s(Op Add[Var Local i;Var Local j])=Some(ValWord(x+y)%w).
Proof. intros X Y;cbn[eval extra.OPT_MMAP];rewrite X,Y.
change(Some(ValWord(x+(y+n2w 0))%w)=Some(ValWord(x+y)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YfH3 {F} (s t:state 64 F)x y r :
Ya s off x -> Ya s total y -> evaluate(Ybc9,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> Ya t off(x+y)%w.
Proof.
intros X Y E ok. unfold Ybc9 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite(Ybip _ _ _ _ _ X Y)in E.
destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as <- <-;intuition discriminate].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[match ?e with Some _=>_ | None=>_ end] => destruct e end;[match type of E with context[if ?b then _ else _]=>destruct b end|];injection E as <- <-;try solve[intuition discriminate].
unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YkLD {F} (s:state 64 F)old x :
Ya s off x -> Ya(set_locals(res_var(locals s) (total,old))s)off x.
Proof. intro H;unfold Ya;cbn[set_locals locals res_var];destruct old.
- rewrite FLOOKUP_UPDATE;exact H.
- rewrite DOMSUB_FLOOKUP_NEQ;[exact H|discriminate].
Qed.
Definition YgXJ {F} := forall paddr rem pc ls sh(s t:state 64 F)value,
mapped s -> lookup_code Yi(strlit "rlp_item_total") [paddr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
exists w,value=ValWord w /\ 0<w2n w /\ w2n w<=w2n rem.
Lemma YkSQ {F} : @YgXJ F -> @YejT F.
Proof.
intros Total s u v r M G nz E ok.
destruct(lower_true s off(Var Local(strlit "len"))v G nz)as(x & len & X & L & lt).
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in L.
set(st:=dec_clock s).
change(evaluate(DecCall total One(strlit "rlp_item_total")
[Op Add[Var Local(strlit "p");Var Local off];Op Sub[Var Local(strlit "len");Var Local off]]Ybc9,st)=(r,u))in E.
assert(sub:eval st(Op Sub[Var Local(strlit "len");Var Local off])=Some(ValWord(len-x)%w)).
{ cbn[eval extra.OPT_MMAP];unfold st;cbn[dec_clock set_clock locals];rewrite L,X;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
cbn[extra.OPT_MMAP]in E;rewrite sub in E.
destruct(eval st(Op Add _))as[addr|]eqn:addrE;[|injection E as <- <-;intuition discriminate].
change(code st)with(code s)in E;rewrite(proj1 M)in E.
cbn[OPTION_BIND]in E. destruct(lookup_code Yi(strlit "rlp_item_total") [addr;ValWord(len-x)%w])as[[pc[ls sh]]|]eqn:lookup;[|injection E as <- <-;intuition discriminate].
destruct(clock st=?0);[injection E as <- <-;intuition discriminate|].
rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock st)))as[[res|]endst]eqn:run;
[destruct res|];try solve[injection E as <- <-;intuition discriminate].
match type of run with context[panSem.Return ?ret] =>
destruct(Total addr(len-x)%w pc ls sh(dec_clock st)endst ret M lookup run)as(w & -> & pos & B)end.
match type of E with context[if ?b then _ else _]=>destruct b end;[|injection E as <- <-;intuition discriminate].
match type of E with context[evaluate(Ybc9,?entry)]=>set(t:=entry)in *;destruct(evaluate(Ybc9,t))as[res z]eqn:tail end.
injection E as <- <-.
assert(X':Ya t off x)by(unfold t,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(T':Ya t total w)by(unfold t,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YfH3 _ _ _ _ _ X' T' tail ok)as post.
change(YaUf s<YaUf(set_locals(res_var(locals z) (total,FLOOKUP(locals st)total))z)). unfold YaUf;rewrite(YvB _ _ _ _ X),(YvB w2n _ _ _(YkLD z(FLOOKUP(locals st)total)_ post)).
rewrite word_sub_w2n in B by(apply WORD_LS;lia).
unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt len);lia);lia.
Qed.
End QaUW.

Module Q75.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import QtV.
Import Qcfm.
Import QaOr Qu8.
Import QaUW.
Lemma YgXE : FLOOKUP Yi(strlit "rlp_fail")=
Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma Yc3x {F} tag e tail(s t:state 64 F)value :
evaluate(Seq(Raise tag e)tail,s)<>(Some(panSem.Return value),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body]. destruct(FLOOKUP(eshapes s)tag), (eval s e);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.
Lemma YgXF {F} args(s t:state 64 F)r :
code s=Yi -> evaluate(Call(Some(None,None)) (strlit "rlp_fail")args,s)=(r,t) ->
match r with None|Some(panSem.Return _)=>False|_=>True end.
Proof.
intros C;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|intros[= <- <-];exact Logic.I].
rewrite C;unfold lookup_code;rewrite YgXE;destruct(_ && _)%bool;[|intros[= <- <-];exact Logic.I].
destruct(clock s=?0);[intros[= <- <-];exact Logic.I|];rewrite fix_clock_evaluate.
destruct(evaluate _)as[[res|]u]eqn:B;[destruct res|];try solve[intros[= <- <-];exact Logic.I].
exfalso;eapply Yc3x;exact B.
Qed.
Lemma YhzA {F} g args tail(s t:state 64 F)value :
code s=Yi ->
evaluate(Seq(If g(Call(Some(None,None)) (strlit "rlp_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|]eqn:G;[|discriminate|discriminate|discriminate].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;split;[reflexivity|exact E].
- destruct(evaluate(Call _ _ _,s))as[r u]eqn:B;pose proof(YgXF _ _ _ _ C B)as bad.
destruct r as[res|];[destruct res|];try contradiction;discriminate.
Qed.
End Q75.

Module QaaY.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import QN Q75.
Open Scope N_scope.

Definition checks {F} (s:state 64 F)p(fall:state 64 F->Prop) (ret:panSem.v 64->Prop) :=
forall r t,evaluate(p,s)=(r,t) -> match r with None=>fall t | Some(panSem.Return v)=>ret v | _=>True end.
Lemma Yaqu {F} s p q fall ret : @checks F s p(fun u=>checks u q fall ret)ret -> checks s(Seq p q)fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:U;specialize(P _ _ U);destruct o;[injection E as <- <-;exact P|exact(P _ _ E)]. Qed.
Lemma YaMW {F} (s:state 64 F)g p q fall ret :
(forall w,eval s g=Some(ValWord w) -> w<>n2w 0 -> checks s p fall ret) ->
(eval s g=Some(ValWord(n2w 0)) -> checks s q fall ret) -> checks s(If g p q)fall ret.
Proof. intros P Q r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;[|injection E as <- <-;exact Logic.I|injection E as <- <-;exact Logic.I|injection E as <- <-;exact Logic.I].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;exact(Q eq_refl _ _ E).
- refine(P w eq_refl _ _ _ E);intro eq;apply(proj2(bool_decide_spec _))in eq;congruence.
Qed.
Lemma YaMY {F} (s:state 64 F) (fall:state 64 F->Prop) (ret:panSem.v 64->Prop) : fall s -> checks s panLang.Skip fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;injection E as <- <-;exact P. Qed.
Lemma YbD7 {F} (s:state 64 F)args fall ret : code s=Yi ->
checks s(Call(Some(None,None)) (strlit "rlp_fail")args)fall ret.
Proof. intros C r t E;pose proof(YgXF _ _ _ _ C E);destruct r as[[| | | |v| |]|];contradiction || exact Logic.I. Qed.
Lemma YaMX {F} (s:state 64 F)e fall(ret:panSem.v 64->Prop) :
(forall v,eval s e=Some v -> ret v) -> checks s(panLang.Return e)fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(_<=?_)|];injection E as <- <-;auto. Qed.
Lemma YauU {F} (s:state 64 F)name sh e p(fall:state 64 F->Prop)ret :
(forall v,eval s e=Some v ->
checks(set_var name v s)p
(fun t=>fall(set_locals(res_var(locals t) (name,FLOOKUP(locals s)name))t))ret) ->
checks s(Dec name sh e p)fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as <- <-;exact Logic.I].
destruct(bool_decide _);[|injection E as <- <-;exact Logic.I].
destruct(evaluate(p,_))as[o u]eqn:B. injection E as <- <-.
specialize(P v eq_refl _ _ B);destruct o;exact P.
Qed.
Lemma YdmN {F} (s:state 64 F)name sh f args p(fall:state 64 F->Prop)ret :
(forall v z,code z=code s -> checks(set_var name v(set_locals(locals s)z))p
(fun t=>fall(set_locals(res_var(locals t) (name,FLOOKUP(locals s)name))t))ret) ->
checks s(DecCall name sh f args p)fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;exact Logic.I].
destruct(lookup_code _ _ _)as[[q[ls rt]]|];[|injection E as <- <-;exact Logic.I].
destruct(clock s=?0);[injection E as <- <-;exact Logic.I|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as <- <-;exact Logic.I].
destruct(_ && _)%bool;[|injection E as <- <-;exact Logic.I].
destruct(evaluate(p,_))as[o u]eqn:U;injection E as <- <-.
specialize(P _ _(evaluate_code_invariant _ _ _ _ B)_ _ U);destruct o;exact P.
Qed.
End QaaY.

Module Qkp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QaaY.
Open Scope N_scope.
Definition YbYF {F} p := forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Lemma YiFa {F} p q : @YbYF F p -> @YbYF F q -> @YbYF F(Seq p q).
Proof. intros P Q s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(P _ _ _ B)|exact(Q _ _ _ E)]. Qed.
Lemma YiE9 {F} tag e : @YbYF F(Raise tag e).
Proof. intros s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;discriminate. Qed.
Ltac case_evals H := repeat match type of H with context[eval ?s ?e] =>
destruct(eval s e)as[[[?w]|?fs|?n ?fs]|];try discriminate H end.
Lemma YiFb {F} op a v : @YbYF F(ShMemStore op a v).
Proof. intros s t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;
destruct(ffi.call_FFI _ _ _ _);discriminate.
Qed.
Lemma YiE8 {F} f a b c d : @YbYF F(ExtCall f a b c d).
Proof. intros s t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
repeat match type of E with context[match ?v with Some _ => _ | None => _ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate.
Qed.
Lemma YLJ : FLOOKUP Yi(strlit "trap_with")=
Some([(strlit "code",One)],(Yh guestFn_trap_with,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YNE {F} : @YbYF F(Yh guestFn_trap_with).
Proof. unfold Yh;cbn[guestFn_trap_with body];repeat apply YiFa;
apply YiE9 || apply YiE8 || apply YiFb. Qed.
Local Opaque Yi evaluate.
Lemma Yd2J {F} (s t:state 64 F)args r : code s=Yi ->
evaluate(Call(Some(None,None)) (strlit "trap_with")args,s)=(r,t) ->
match r with None|Some(panSem.Return _)=>False|_=>True end.
Proof.
intros C;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|intros[= <- <-];exact Logic.I].
rewrite C;unfold lookup_code;rewrite YLJ;destruct(_ && _)%bool;[|intros[= <- <-];exact Logic.I].
destruct(clock s=?0);[intros[= <- <-];exact Logic.I|];rewrite fix_clock_evaluate.
destruct(evaluate _)as[[res|]u]eqn:B;[destruct res|];try solve[intros[= <- <-];exact Logic.I].
exfalso;exact(YNE _ _ _ B).
Qed.
End Qkp.

Module QZ.
Import Base Classical.
Import words.
Import lemmas.
Import Qu8 QvO.
Open Scope N_scope.

Definition YbTK(p:word 64) :=
word_and(p-n2w 24)%w(n2w 0-n2w 8)%w.
Lemma YhAV p(lower:word 64) :
w2n lower<=w2n p -> 24<=w2n(p-lower)%w ->
w2n(YbTK p)+24<=w2n p.
Proof.
intros L space. rewrite word_sub_w2n in space by(apply WORD_LS;assumption).
assert(sz:w2n(n2w 24:word 64)=24)by reflexivity.
assert(lt24:w2n(n2w 24:word 64)<=w2n p)by lia.
unfold YbTK,word_and;rewrite w2n_n2w,N.mod_small by
(eapply N.le_lt_trans;[apply N.land_le_l|apply w2n_lt]).
pose proof(N.land_le_l(w2n(p-n2w 24)%w) (w2n(n2w 0-n2w 8:word 64)%w)).
rewrite word_sub_w2n in * by(apply WORD_LS;assumption). lia.
Qed.
Lemma Yq(q:word 64)i : w2n q+i<dimword 64 ->
w2n(q+n2w i)%w=w2n q+i.
Proof. intros B;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small i)by lia.
rewrite N.mod_small;lia. Qed.
Lemma YjgF mem mem' floor base limit top outer ends q finish :
frames mem floor base limit top outer ends ->
q<>n2w 0 -> w2n q+16<dimword 64 ->
(ends<>[] -> w2n q+16<floor) ->
(forall a,a<>q -> a<>(q+n2w 8)%w -> a<>(q+n2w 16)%w -> mem' a=mem a) ->
mem' q=panSem.Word finish -> mem' (q+n2w 8)%w=panSem.Word outer ->
mem' (q+n2w 16)%w=panSem.Word top ->
Yrd base finish<=Yrd base outer ->
frames mem' (w2n q)base limit q finish(outer::ends).
Proof.
intros chain nz room below same M0 M8 M16 order.
assert(S8:w2n(q+n2w 8)%w=w2n q+8)by(apply Yq;lia).
assert(S16:w2n(q+n2w 16)%w=w2n q+16)by(apply Yq;lia).
cbn[frames];repeat split;try assumption;try lia. exists top;split;[exact M16|].
destruct ends as[|e rest];[exact chain|].
assert(sep:w2n q+16<floor)by(apply below;discriminate).
apply(Yki1 mem mem' floor(w2n q)base limit top outer(e::rest));[lia| |exact chain].
intros a A;apply same;intro E;subst a;lia.
Qed.
End QZ.

Module Qa2E.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import QtV.
Import Qcfm.
Import QaOr Qu8.
Import QaUW.
Local Abbreviation h := (strlit "h").
Definition Yac1(a b flag:word 64) : panSem.v 64 := RStruct[ValWord a;ValWord b;ValWord flag].
Definition Yf6k {F} := forall addr rem pc ls sh(s u:state 64 F)value,
mapped s -> lookup_code Yi(strlit "rlp_item_header") [addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->
exists a b flag,value=Yac1 a b flag /\ YN3 rem a b.
Lemma Yi7J {a F} (s t:state a F)f args r :
evaluate(Call(Some(None,None))f args,s)=(r,t) ->
match r with None=>locals t=locals s|Some(panSem.Return _)=>False|_=>True end.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|intros[= <- <-];exact Logic.I]. destruct(lookup_code _ _ _)as[[p[ls sh]]|];[|intros[= <- <-];exact Logic.I].
destruct(clock s=?0);[intros[= <- <-];exact Logic.I|]. rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]u];[destruct res|];try(intros[= <- <-];exact Logic.I).
destruct(negb _);intros[= <- <-];simpl;auto.
Qed.
Lemma YjSm {F} (s t:state 64 F)g f args r :
evaluate(If g(Call(Some(None,None))f args)panLang.Skip,s)=(r,t) ->
match r with None=>locals t=locals s|Some(panSem.Return _)=>False|_=>True end.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]|fs|n fs]|];try(intros[= <- <-];exact Logic.I).
destruct(negb _);[apply Yi7J|rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];reflexivity].
Qed.
Definition YaLz := match Yh guestFn_rlp_item_total with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Lemma Yd2j {F} (s u:state 64 F)a b flag v :
FLOOKUP(locals s)h=Some(Yac1 a b flag) ->
evaluate(YaLz,s)=(Some(panSem.Return v),u) -> v=ValWord(a+b)%w.
Proof.
intros H E;unfold YaLz,Yh in E;cbn[guestFn_rlp_item_total body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(If ?g(Call _ ?f ?args)_,s)] =>
destruct(evaluate(If g(Call(Some(None,None))f args)panLang.Skip,s))as[r t]eqn:branch;
pose proof(YjSm _ _ _ _ _ _ branch)as post end.
destruct r as[res|];[destruct res;injection E as <- <- || discriminate;contradiction|].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite post,H in E.
cbn[Yac1]in E.
change((if size_of_sh_with_ctxt(structs t)One <=? 32 then(Some(panSem.Return(ValWord(a+(b+n2w 0))%w)),empty_locals t)else(Some Error,t))=(Some(panSem.Return v),u))in E.
destruct(_ <=? _)in E;[injection E as <- _;rewrite(proj1 WORD_ADD_0);reflexivity|discriminate].
Qed.
Lemma total_lookup : FLOOKUP Yi(strlit "rlp_item_total")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Yd2i {F} : @Yf6k F -> @YgXJ F.
Proof.
intros Header addr rem pc ls sh s u value M L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
set(entry:=set_locals _ s)in E.
assert(args:extra.OPT_MMAP(eval entry) [Var Local(strlit "p");Var Local(strlit "len")]=Some[addr;ValWord rem]).
{ cbn[eval extra.OPT_MMAP]. unfold entry;cbn[set_locals locals].
change(extra.OPT_MMAP(eval(set_locals(FEMPTY |+ (strlit "p",addr) |+ (strlit "len",ValWord rem))s)) [Var Local(strlit "p");Var Local(strlit "len")]=Some[addr;ValWord rem]).
cbn[eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(DecCall h(Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local(strlit "p");Var Local(strlit "len")]YaLz,entry)=(Some(panSem.Return value),u))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite args in E.
change(code entry)with(code s)in E;rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[q[lc rt]]|]eqn:L;[|discriminate].
destruct(clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,set_locals lc(dec_clock entry)))as[[res|]z]eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context[panSem.Return ?v] =>
destruct(Header addr rem q lc rt(dec_clock entry)z v M L run)as(a & b & flag & -> & fit)end.
destruct(_ && _)%bool;[|discriminate].
match type of E with context[evaluate(YaLz,?t)]=>set(st:=t)in *;destruct(evaluate(YaLz,st))as[r tail_end]eqn:tail end.
injection E as -> _. assert(H:FLOOKUP(locals st)h=Some(Yac1 a b flag)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exists(a+b)%w;split;[exact(Yd2j _ _ _ _ _ _ H tail)|].
destruct fit as[P B]. unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt rem);lia);auto.
Qed.
End Qa2E.

Module QnN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Definition Yf3T rem v := exists a b flag,v=Yac1 a b flag /\ YN3 rem a b /\ (flag=n2w 0 \/ 0<w2n a).
Lemma YghS(rem width:word 64) : rem<>n2w 0 ->
w2n width<=w2n(rem-n2w 1)%w -> 0<w2n(n2w 1+width)%w.
Proof. intros nz B;pose proof(YdXt rem nz)as K;change(0<1 /\ 1<=w2n rem)in K.
rewrite word_sub_w2n in B by(apply WORD_LS;exact(proj2 K)).
change(w2n(n2w 1:word 64))with 1 in B.
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
pose proof(w2n_lt rem);rewrite N.mod_small by lia;lia.
Qed.
Lemma YMW {F} (s:state 64 F)l r :
eval s(Cmp Lower l r)=Some(ValWord(n2w 0)) ->
exists x y,eval s l=Some(ValWord x) /\ eval s r=Some(ValWord y) /\ w2n y<=w2n x.
Proof. cbn[eval];destruct(eval s l)as[[[x]|fs|n fs]|], (eval s r)as[[[y]|ys|m ys]|];try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(w2n x <? w2n y)eqn:O;[discriminate|];intro;exists x,y;apply N.ltb_ge in O;auto.
Qed.
Lemma YfEP {F} (s:state 64 F)e x :
eval s e=Some(ValWord x) -> eval s(Cmp Equal e(Const(n2w 0)))=Some(ValWord(n2w 0)) -> x<>n2w 0.
Proof. intros V;cbn[eval];rewrite V;intros E ->;discriminate. Qed.
Lemma YhZa {F} (s:state 64 F)rem :
code s=Yi -> Ya s(strlit "len")rem ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (Yf3T rem).
Proof.
intros C Len;unfold Yh;cbn[guestFn_rlp_item_header body].
Ltac descend :=
cbv beta;lazymatch goal with
| |- checks _(Seq _ _)_ _=>apply Yaqu;descend
| |- checks _(If _ _ _)_ _=>apply YaMW;[intros ? ? ?|intro];descend
| |- checks _(Dec _ _ _ _)_ _=>apply YauU;intros ? ?;descend
| |- checks _(DecCall _ _ _ _ _)_ _=>apply YdmN;intros ? ? ?;descend
| |- checks _(Call _ _ _)_ _=>apply YbD7;cbn[set_var set_locals code]in *;congruence
| |- checks _ panLang.Skip _ _=>apply YaMY;descend
| |- checks _(panLang.Return _)_ _=>apply YaMX;intros result Val
end.
descend.
all: assert(Nonzero:rem<>n2w 0)by(exact(YfEP s(Var Local(strlit "len"))rem Len H)).
all: repeat match goal with
| G:eval _(Cmp Lower(Op Sub _) (Var Local _))=Some(ValWord(n2w 0)) |- _ =>
let x:=fresh "available" in let y:=fresh "size" in let X:=fresh "Avail" in let Y:=fresh "Size" in let B:=fresh "Bound" in
destruct(YMW _ _ _ G)as(x & y & X & Y & B);clear G
end.
all: unfold Ya in Len.
Ltac local_evals Len E := cbn[eval extra.OPT_MMAP set_var set_locals locals]in E;repeat rewrite FLOOKUP_UPDATE in E;repeat match type of E with context[decide(?x = ?y)]=>destruct(decide(x=y))in E;try congruence end;try rewrite Len in E;cbn[OPTION_BIND]in E.
all: repeat match goal with G:eval _(Var Local _) = Some(ValWord _) |- _=>local_evals Len G end.
all: repeat match goal with G:Some ?v=Some(ValWord ?w) |- _=>is_var v;injection G as -> end.
all: repeat match goal with G:eval _(Op Sub _) = Some(ValWord _) |- _=>local_evals Len G end.
all: local_evals Len Val.
all: repeat match goal with
| G:_=Some(ValWord ?available) |- _=>is_var available;
first[change(Some(ValWord(rem-n2w 1)%w)=Some(ValWord available))in G;injection G as <-
|match goal with D:w2n ?width<=_ |- _=>change(Some(ValWord(rem-n2w 1-width)%w)=Some(ValWord available))in G;injection G as <- end]
end.
all: first[
change(Some(Yac1(n2w 0) (n2w 1) (n2w 0))=Some result)in Val;injection Val as <-;
exists(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|split;[apply YdXt,Nonzero|left;reflexivity]]
|match goal with B:w2n ?size <= _ |- _ =>
first[change(Some(Yac1(n2w 1)size(n2w 0))=Some result)in Val
|change(Some(Yac1(n2w 1)size(n2w 1))=Some result)in Val];
injection Val as <-;do 3 eexists;split;[reflexivity|split;[apply Yg6T;assumption|right;reflexivity]]end
|match goal with B:w2n ?size<=_,W:w2n ?width<=_ |- _ =>
first[change(Some(Yac1(n2w 1+(width+n2w 0))%w size(n2w 0))=Some result)in Val
|change(Some(Yac1(n2w 1+(width+n2w 0))%w size(n2w 1))=Some result)in Val];
injection Val as <-;rewrite(proj1 WORD_ADD_0);do 3 eexists;split;[reflexivity|split;[apply YeHb;assumption|right;exact(YghS rem width Nonzero W)]]end].
Qed.

Lemma header_lookup : FLOOKUP Yi(strlit "rlp_item_header")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YcSd {F} : forall addr rem pc ls sh(s u:state 64 F)value,
QQ.mapped s -> lookup_code Yi(strlit "rlp_item_header") [addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> Yf3T rem value.
Proof.
intros addr rem pc ls sh s u v M L E. unfold lookup_code in L;rewrite header_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?t)=_=>set(entry:=t)in * end.
assert(V:Ya entry(strlit "len")rem).
{ change(FLOOKUP(FEMPTY |+ (strlit "p",addr) |+ (strlit "len",ValWord rem)) (strlit "len")=Some(ValWord rem));rewrite FLOOKUP_UPDATE;reflexivity. }
exact(YhZa entry rem(proj1 M)V _ _ E).
Qed.
Theorem YdyR {F} : @Yf6k F.
Proof. intros a l pc ls sh s u v M L E;destruct(YcSd a l pc ls sh s u v M L E)as(x & y & z & V & B & _);exists x,y,z;auto. Qed.
Theorem Ydx4 {F} : @YejT F.
Proof. apply YkSQ,Yd2i,YdyR. Qed.
End QnN.

Module QaX.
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
Import Qkp QZ QU QnN QT QN.
Open Scope N_scope.

Lemma returned_decl {F} name sh e p(s t:state 64 F)value :
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\ evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
t=set_locals(res_var(locals u) (name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _);[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:B.
intros[= -> <-];exists v,u;auto.
Qed.

Local Opaque Yi evaluate.
Lemma Y0H {F} g args tail(s t:state 64 F)value :
code s=Yi ->
evaluate(Seq(If g(Call(Some(None,None)) (strlit "trap_with")args)panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;split;[reflexivity|exact E].
- destruct(evaluate(Call _ _ _,s))as[r u]eqn:B;pose proof(Yd2J _ _ _ _ C B)as bad.
destruct r as[res|];[destruct res|];try contradiction;discriminate E.
Qed.

Lemma Yg2W {F} (s t:state 64 F)q value :
Ya s(strlit "q")q ->
evaluate(Seq(Assign Global(strlit "scratch_ptr") (Var Local(strlit "q")))
(panLang.Return(Var Local(strlit "q"))),s)=(Some(panSem.Return value),t) ->
value=ValWord q /\ memory t=memory s /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Q in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_kvar set_global globals locals set_globals]in E.
rewrite Q in E;destruct(_<=?_)in E;[injection E as <- <-;auto|discriminate E].
Qed.

Lemma YaR8 {F} (s:state 64 F)x y z :
eval s(Op Sub[x;y])=Some(ValWord z) ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ z=(a-b)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],
(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intros[= <-];exists a,b;auto.
Qed.

Theorem Yk3Q {F} (s t:state 64 F)value :
code s=Yi -> Ya s(strlit "n") (n2w 24) ->
evaluate(Yh guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) ->
exists p low,let q:=YbTK p in
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q /\ (w2n low<=w2n p -> w2n q+24<=w2n p) /\
value=ValWord q /\ memory t=memory s /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Table Narg E;unfold Yh in E;cbn[guestFn_scratch_alloc body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & u & P0 & U & ->).
apply Y0H in U;[|exact Table];destruct U as[first D].
destruct(YMW _ _ _ first)as(avail & size & Diff & Size & space).
destruct(YaR8 _ _ _ _ Diff)as(p & low & P & Low & ->).
cbn[eval set_var set_locals locals]in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change(Some pv=Some(ValWord p))in P;injection P as ->.
change(FLOOKUP(locals s) (strlit "n")=Some(ValWord size))in Size.
rewrite Narg in Size;injection Size as <-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(qv & v & Q & V & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q.
rewrite !FLOOKUP_UPDATE in Q.
cbn in Q;rewrite Narg in Q.
change(Some(ValWord(YbTK p))=Some qv)in Q;injection Q as <-.
apply Y0H in V;[|exact Table];destruct V as[second R].
destruct(YMW _ _ _ second)as(q & low' & Qv & L' & guard).
cbn[eval set_var set_locals locals]in Qv;rewrite FLOOKUP_UPDATE in Qv.
change(Some(ValWord(YbTK p))=Some(ValWord q))in Qv;injection Qv as <-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low'))in L';rewrite Low in L';injection L' as <-.
apply(Yg2W _ _(YbTK p)_)in R.
- exists p,low;cbn zeta;split;[exact P0|split;[exact Low|split;[exact guard|split;[|exact R]]]].
intro lp;apply(YhAV _ low lp);exact space.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaX.

Module QhP.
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
Import Qkp QZ QU QnN QT QN.
Open Scope N_scope.

Import QaX.

Definition Ypx(bytes p:word 64) := word_and(p-bytes)%w(n2w 0-n2w 8)%w.
Lemma Yk3A bytes p low : w2n low<=w2n p -> w2n bytes<=w2n(p-low)%w ->
w2n(Ypx bytes p)+w2n bytes<=w2n p.
Proof.
intros L space;rewrite word_sub_w2n in space by(apply WORD_LS;assumption).
unfold Ypx,word_and;rewrite w2n_n2w,N.mod_small by
(eapply N.le_lt_trans;[apply N.land_le_l|apply w2n_lt]).
pose proof(N.land_le_l(w2n(p-bytes)%w) (w2n(n2w 0-n2w 8:word 64)%w))as B.
rewrite word_sub_w2n in * by(apply WORD_LS;lia);lia.
Qed.
Theorem Yya {F} (bytes:word 64) (s t:state 64 F)value :
code s=Yi -> Ya s(strlit "n")bytes ->
evaluate(Yh guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) ->
exists p low,let q:=Ypx bytes p in
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q /\ (w2n low<=w2n p -> w2n q+w2n bytes<=w2n p) /\
value=ValWord q /\ memory t=memory s /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Table Narg E;unfold Yh in E;cbn[guestFn_scratch_alloc body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & u & P0 & U & ->).
apply Y0H in U;[|exact Table];destruct U as[first D].
destruct(YMW _ _ _ first)as(avail & size & Diff & Size & space).
destruct(YaR8 _ _ _ _ Diff)as(p & low & P & Low & ->).
cbn[eval set_var set_locals locals]in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change(Some pv=Some(ValWord p))in P;injection P as ->.
change(FLOOKUP(locals s) (strlit "n")=Some(ValWord size))in Size.
rewrite Narg in Size;injection Size as <-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(qv & v & Q & V & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q.
rewrite !FLOOKUP_UPDATE in Q.
cbn in Q;rewrite Narg in Q.
change(Some(ValWord(Ypx bytes p))=Some qv)in Q;injection Q as <-.
apply Y0H in V;[|exact Table];destruct V as[second R].
destruct(YMW _ _ _ second)as(q & low' & Qv & L' & guard).
cbn[eval set_var set_locals locals]in Qv;rewrite FLOOKUP_UPDATE in Qv.
change(Some(ValWord(Ypx bytes p))=Some(ValWord q))in Qv;injection Qv as <-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low'))in L';rewrite Low in L';injection L' as <-.
apply(Yg2W _ _(Ypx bytes p)_)in R.
- exists p,low;cbn zeta;split;[exact P0|split;[exact Low|split;[exact guard|split;[|exact R]]]].
intro lp;apply(Yk3A bytes p low lp);exact space.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma YyY : FLOOKUP Yi(strlit "scratch_alloc") =
Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma Yf48 {F} pc ls sh(s t:state 64 F)value :
code s=Yi ->
lookup_code Yi(strlit "scratch_alloc") [ValWord(n2w 88)]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
exists p low q,
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q /\ (w2n low<=w2n p -> w2n q+88<=w2n p) /\
value=ValWord q /\ memory t=memory s /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros C L E;unfold lookup_code in L;rewrite YyY in L;destruct(_ && _)%bool;[|discriminate];injection L as <- <- <-.
apply(Yya(n2w 88)_ _ _)in E;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 88:word 64))) (strlit "n")=Some(ValWord(n2w 88)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as(p & low & H);exists p,low,(Ypx(n2w 88)p);exact H.
Qed.
End QhP.

Module Qae.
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
Import Qkp QZ QU QnN QT QN.
Open Scope N_scope.

Import QaX.

Import alignment.
Definition Yy : word 64 := n2w 2952790016.
Definition Yaa(p n:word 64) := align 3(p+(n+n2w 7))%w.
Lemma YaOp p n : w2n p<=w2n Yy -> w2n n<=w2n(Yy-p)%w ->
w2n p+w2n n<=w2n(Yaa p n).
Proof.
intros P Narg;rewrite word_sub_w2n in Narg by(apply WORD_LS;assumption).
change(w2n Yy)with 2952790016 in *;unfold Yaa;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Lemma Yi3g {F} (s t:state 64 F)p q value :
Ya s(strlit "p")p -> Ya s(strlit "q")q ->
evaluate(Seq(Assign Global(strlit "heap_ptr") (Var Local(strlit "q")))
(panLang.Return(Var Local(strlit "p"))),s)=(Some(panSem.Return value),t) ->
value=ValWord p /\ memory t=memory s /\ globals t=globals s |+ (strlit "heap_ptr",ValWord q).
Proof.
intros P Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Q in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_kvar set_global globals locals set_globals]in E.
rewrite P in E;destruct(_<=?_)in E;[injection E as <- <-;auto|discriminate E].
Qed.
Lemma YdK {F} (s t:state 64 F)bytes value :
code s=Yi -> Ya s(strlit "n")bytes ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return value),t) ->
exists p,let q:=Yaa p bytes in
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p) /\
(w2n p<=w2n Yy -> w2n p+w2n bytes<=w2n q) /\ w2n q<=w2n Yy /\
value=ValWord p /\ memory t=memory s /\ globals t=globals s |+ (strlit "heap_ptr",ValWord q).
Proof.
intros C Narg E;unfold Yh in E;cbn[guestFn_alloc body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & u & P0 & U & ->).
apply Y0H in U;[|exact C];destruct U as[first D].
destruct(YMW _ _ _ first)as(avail & n & Diff & Size & space).
destruct(YaR8 _ _ _ _ Diff)as(lim & p & Lim & P & ->).
injection Lim as <-;cbn[eval set_var set_locals locals]in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change(Some pv=Some(ValWord p))in P;injection P as ->.
change(FLOOKUP(locals s) (strlit "n")=Some(ValWord n))in Size;rewrite Narg in Size;injection Size as <-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(qv & v & Q & V & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;cbn in Q;rewrite Narg in Q.
assert(qv=ValWord(Yaa p bytes)).
{ unfold Yaa;rewrite align_bitwise_and;injection Q as <-;reflexivity. }
subst qv;apply Y0H in V;[|exact C];destruct V as[second R].
destruct(YMW _ _ _ second)as(upper & next & Ub & Next & order);injection Ub as <-.
cbn[eval set_var set_locals locals]in Next;rewrite FLOOKUP_UPDATE in Next;injection Next as <-.
exists p;cbn zeta;split;[exact P0|split;[intro safe;apply YaOp;assumption|split;[exact order|]]].
apply(Yi3g _ _ p(Yaa p bytes)_)in R;[exact R| |];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qae.

Module QaF.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QZ QvO Qiz.
Open Scope N_scope.

Lemma YbE {F} (s t:state 64 F)a e addr w :
eval s a=Some(ValWord addr) -> eval s e=Some(ValWord w) ->
evaluate(Store a e,s)=(None,t) ->
memaddrs s addr /\ memory t addr=Word w /\
(forall x,x<>addr -> memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,W in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec(pred_set.IN addr(memaddrs s)))as[inside|];[|discriminate E].
injection E as <-. split;[exact inside|]. cbn[memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Lemma Ylo2 {F} (s u v t:state 64 F)a0 a8 a16 v0 v8 v16
q finish outer top floor base limit ends :
memaddrs s=ordinaryDomain ->
frames(memory s)floor base limit top outer ends ->
(ends<>[] -> w2n q+16<floor) ->
Yrd base finish<=Yrd base outer ->
eval s a0=Some(ValWord q) -> eval s v0=Some(ValWord finish) ->
evaluate(Store a0 v0,s)=(None,u) ->
eval u a8=Some(ValWord(q+n2w 8)%w) -> eval u v8=Some(ValWord outer) ->
evaluate(Store a8 v8,u)=(None,v) ->
eval v a16=Some(ValWord(q+n2w 16)%w) -> eval v v16=Some(ValWord top) ->
evaluate(Store a16 v16,v)=(None,t) ->
frames(memory t) (w2n q)base limit q finish(outer::ends).
Proof.
intros dom chain sep order A0 V0 E0 A8 V8 E8 A16 V16 E16.
destruct(YbE _ _ _ _ _ _ A0 V0 E0)as[in0[M0 U0]].
destruct(YbE _ _ _ _ _ _ A8 V8 E8)as[_[M8 U8]].
destruct(YbE _ _ _ _ _ _ A16 V16 E16)as[_[M16 U16]].
rewrite dom in in0. destruct(YBS _ in0)as[lo hi].
change(2701131776<=w2n q)in lo. change(w2n q+8<=33806089704)in hi.
assert(room:w2n q+16<dimword 64)by(change(w2n q+16<18446744073709551616);lia).
assert(S8:w2n(q+n2w 8)%w=w2n q+8)by(apply Yq;lia).
assert(S16:w2n(q+n2w 16)%w=w2n q+16)by(apply Yq;lia).
assert(D08:q<>(q+n2w 8)%w)by(intros E;apply(f_equal w2n)in E;lia).
assert(D016:q<>(q+n2w 16)%w)by(intros E;apply(f_equal w2n)in E;lia).
assert(D816:(q+n2w 8)%w<>(q+n2w 16)%w)by(intros E;apply(f_equal w2n)in E;lia).
apply(YjgF _ _ _ _ _ _ _ _ _ _ chain);try assumption.
- intro Z;subst q;discriminate lo || (change(2701131776<=0)in lo;lia).
- intros x X Y Z;rewrite U16,U8,U0 by assumption;reflexivity.
- rewrite U16,U8 by assumption;exact M0.
- rewrite U16 by assumption;exact M8.
Qed.
End QaF.

Module QaJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QU QvO QaF QbBS QaY QaFZ.
Open Scope N_scope.

Definition local_word name : exp 64 := Var Local(strlit name).
Definition Yc7L := Seq(Store(local_word "rec") (local_word "after"))
(Seq(Store(increment(strlit "rec") (n2w 8)) (local_word "end"))
(Seq(Store(increment(strlit "rec") (n2w 16)) (local_word "top"))
(Seq(Assign Local(strlit "top") (local_word "rec"))
(Seq(Assign Local(strlit "pos") (local_word "payload"))
(Assign Local(strlit "end") (local_word "after")))))).



Lemma Ybi {F} (s t:state 64 F)a e :
evaluate(Store a e,s)=(None,t) -> locals t=locals s /\ globals t=globals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s a)as[[[w]|fs|nm fs]|],(eval s e)as[val|];try discriminate.
destruct(mem_stores _ _ _ _);[intros[= <-];auto|discriminate].
Qed.
Lemma YMQ {F} (s t:state 64 F)dst src w :
Ya s src w ->
evaluate(Assign Local dst(Var Local src),s)=(None,t) ->
t=set_var dst(ValWord w)s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite H in E.
destruct(is_valid_value _ _ _ _);[injection E as <-;reflexivity|discriminate E].
Qed.

Theorem YkYa {F} (s t:state 64 F)q payload after finish top floor base limit ends :
memaddrs s=ordinaryDomain -> frames(memory s)floor base limit top finish ends ->
(ends<>[] -> w2n q+16<floor) -> Ybzr s(w2n q) ->
Yrd base payload<=Yrd base after ->
Yrd base after<=Yrd base finish ->
Ya s(strlit "rec")q -> Ya s(strlit "after")after ->
Ya s(strlit "end")finish -> Ya s(strlit "top")top ->
Ya s(strlit "payload")payload ->
evaluate(Yc7L,s)=(None,t) ->
YAq t base limit payload after q(w2n q) (finish::ends).
Proof.
intros D Fm gap Fl PA AF Q A E T P B.
destruct(Ya3 _ _ _ _ B)as(s1 & W0 & B1).
destruct(Ya3 _ _ _ _ B1)as(s2 & W8 & B2).
destruct(Ya3 _ _ _ _ B2)as(s3 & W16 & B3).
destruct(Ya3 _ _ _ _ B3)as(s4 & Top & B4).
destruct(Ya3 _ _ _ _ B4)as(s5 & Pos & End).
destruct(Ybi _ _ _ _ W0)as[L1 G1].
destruct(Ybi _ _ _ _ W8)as[L2 G2].
destruct(Ybi _ _ _ _ W16)as[L3 G3].
assert(S:frames(memory s3) (w2n q)base limit q after(finish::ends)).
{ eapply(Ylo2 s s1 s2 s3(local_word "rec") (increment(strlit "rec") (n2w 8)) (increment(strlit "rec") (n2w 16)) (local_word "after") (local_word "end") (local_word "top"));try eassumption;try exact Q;try exact A.
- apply Ybc;unfold Ya;rewrite L1;exact Q.
- change(Ya s1(strlit "end")finish);unfold Ya;rewrite L1;exact E.
- apply Ybc;unfold Ya;rewrite L2,L1;exact Q.
- change(Ya s2(strlit "top")top);unfold Ya;rewrite L2,L1;exact T. }
apply(YMQ _ _ _ _ q)in Top;[subst s4|unfold Ya;rewrite L3,L2,L1;exact Q].
apply(YMQ _ _ _ _ payload)in Pos;[subst s5|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L3,L2,L1;exact P].
apply(YMQ _ _ _ _ after)in End;[subst t|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L3,L2,L1;exact A].
unfold YAq,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact PA|split;[exact S|]]]]]. intros _. unfold Ybzr in *.
cbn[set_var set_locals globals];rewrite G3,G2,G1;exact Fl.
Qed.
End QaJ.

Module Qbby.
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
Import Qkp QZ QU QnN QT QN.
Open Scope N_scope.

Import QbBS.
Import QaJ QaX QaC QvO QQ.
Definition Yaca := DecCall(strlit "rec")One(strlit "scratch_alloc") [Const(n2w 24)]Yc7L.
Lemma Ye5q : FLOOKUP Yi(strlit "scratch_alloc")=
Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem Yd99 {F} (s t:state 64 F)base limit pos finish top floor ends payload after :
mapped s -> YAq s base limit pos finish top floor ends ->
Ya s(strlit "payload")payload -> Ya s(strlit "after")after ->
Yrd base payload<=Yrd base after ->
Yrd base after<=Yrd base finish ->
evaluate(Yaca,s)=(None,t) ->
exists q,YAq t base limit payload after q(w2n q) (finish::ends).
Proof.
intros M(Pos & End & Top & ord & chain & Floor)Payload After PA AF E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
change(Some[ValWord(n2w 24)]=Some vs)in Args;injection Args as <-.
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite Ye5q in Look.
destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
match type of B with evaluate(_,?s)=_=>set(entry:=s)in B end.
assert(Narg:Ya entry(strlit "n") (n2w 24)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Yk3Q entry z ret(proj1 M)Narg B)as
(p & low & Ptr & Low & safe & space & -> & Mem & Globals).
set(q:=YbTK p)in *.
assert(sep:ends<>[] -> w2n q+16<floor).
{ intro nonempty;destruct(Floor nonempty)as(ptr & lower & Hp & Hl & Eq & Le).
cbn[entry globals set_locals dec_clock set_clock]in Ptr,Low;rewrite Hp in Ptr;injection Ptr as ->.
rewrite Hl in Low;injection Low as ->. specialize(space ltac:(lia));lia. }
exists q;apply YdDq;[repeat split;discriminate|].
match type of U with evaluate(_,?s)=_=>set(start:=s)in U end.
assert(Dom:mapped z)by(eapply YP;[exact B|exact M]).
apply(YkYa start u q payload after finish top floor base limit ends);try assumption.
- exact(proj2 Dom).
- change(frames(memory z)floor base limit top finish ends);rewrite Mem;exact chain.
- exists q,low;cbn[start globals set_var set_locals];rewrite Globals.
cbn[entry globals set_locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;auto.
- unfold Ya,start;cbn[set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbby.

Module Qb1i.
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
Import Qkp QZ QU QnN QT QN.
Open Scope N_scope.

Import QbBS.
Import QaJ QaX QaC QvO QQ.
Import Qbby Qa2E Qu8.
Definition YaU8 := If(Cmp NotEqual(RField 2(local_word "h")) (Const(n2w 0)))
Yaca(Assign Local(strlit "pos") (local_word "after")).


Theorem Yil4 {F} (s t:state 64 F)base limit pos finish top floor ends h b flag :
mapped s -> YAq s base limit pos finish top floor ends ->
FLOOKUP(locals s) (strlit "h")=Some(Yac1 h b flag) ->
Ya s(strlit "payload") (pos+h)%w -> Ya s(strlit "after") (pos+h+b)%w ->
YN3(finish-pos)%w h b -> (flag=n2w 0 \/ 0<w2n h) ->
evaluate(YaU8,s)=(None,t) ->
exists pos' finish' top' floor' ends',
YAq t base limit pos' finish' top' floor' ends' /\
YaaF base limit pos' ends'<YaaF base limit pos ends.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos & End & Top & L & stack & Floor).
pose proof(YdwL _ _ _ _ _ _ _ stack)as U.
destruct(Yen7 _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(YdBD _ _ _ _ _ L fit)as(o1 & o2 & o3).
rewrite(evaluate_eqn YaU8)in E;cbn[YaU8 evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))
then evaluate(Yaca,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMQ _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|exact skip].
unfold YAq,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Yaca,s)=(None,t))in E.
destruct(Yd99 s t base limit pos finish top floor ends _ _ M ltac:(unfold YAq;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
unfold YaaF;cbn[List.length];rewrite Nat2N.inj_succ.
specialize(push nz);unfold YaP3 in *;lia.
Qed.
End Qb1i.
