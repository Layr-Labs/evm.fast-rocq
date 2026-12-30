From Candidate Require Import ProofBatch0015 ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0008 ProofBatch0009 ProofBatch0010 ProofBatch0005 ProofBatch0012 ProofBatch0011 ProofBatch0006 ProofBatch0004 ProofBatch0013 ProofBatch0014 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.

Module Q7i.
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
Import QHs QcSJ QdhT Qdt Qay Qb3 Qb6 Qdn QqD QpK QT QN QPo QbRn QcBq QbP QQ QcBr Qdx Qbp Qaw QU.
Open Scope N_scope.
Definition YdzS(table:Yoa) (f:mlstring):Yoa :=
match FLOOKUP Yi f with
|Some(_, (body,_))=>match scan_site_quote(YaZ table)body with
|Some q=>match YaZ table f with
|Some old=>if q <? old then table |+ (f,q)else table
|None=>table |+ (f,q)end
|None=>table end
|None=>table end.
Local Opaque Yi YaZ.
Lemma Yi78 {F} table f : @Ydk F(YaZ table) ->
@Ydk F(YaZ(YdzS table f)).
Proof.
intro Env;unfold YdzS;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Fn;[|exact Env].
destruct(scan_site_quote _ _)as[q|]eqn:Q;[|exact Env].
pose proof(YmI table f ps p sh q Env Fn(Yg17 _ Env p q Q))as New.
destruct(YaZ table f)as[old|];[destruct(q <? old)|];assumption.
Qed.
















 
Definition YfGz:=YXI |+ (strlit "compute_jumpdests",Yb12).
Definition YbEw:=List.fold_left YdzS[strlit "frame_new";strlit "frame_open"]YfGz.
Lemma YcL4 {F}:@Ydk F(YaZ YbEw).
Proof.
assert(JD:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
exact(YoB YdzS(fun t=>@Ydk F(YaZ t)) (@Yi78 F) [strlit "frame_new";strlit "frame_open"]YfGz(@YmI F _ _ _ _ _ _ YaVR JD YeC8)).
Qed.
Example checked_constructor_prices : (YaZ YbEw(strlit "frame_new"),YaZ YbEw(strlit "frame_open"))=(Some 5856480363841,Some 5856480364847).
Proof. vm_compute;reflexivity. Qed.
End Q7i.

Module QXV.
Import Base Classical.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbVW QbP QFl Qb3 Qb6 Qdn QpK QqD Q7i Qdt QQ QN QT Qbp QaH Qay QU.
Open Scope N_scope.
Definition Yd62:Yoa:=FEMPTY |+ (strlit "htab_find_leaf",167189148973).
Lemma YhtT {F}:@Ydk F(YaZ Yd62).
Proof.
assert(D:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
assert(Empty:@Ydk F(YaZ FEMPTY))by(intros f args p sh k Fn Q;apply(@YaPI F f args p sh k Fn);unfold YaZ in Q;rewrite FLOOKUP_EMPTY in Q;exact Q).
exact(@YmI F _ _ _ _ _ _ Empty D(Ya4y _ _ _(f_equal(fun t=>fst(fst t))checked_access_prices)YcXt)).
Qed.
Definition YgTd:=List.map strlit[
"stack_pop";"st_be32";"bswap64";"st_be64";"to_address_masked";
"htab_find_leaf";"memeq";
"htab_has";"is_warm_address";"access_gas_cost";"charge_gas";"trap_with";"alloc";"memcpy";
"htab_grow";
"htab_new_node";
"htab_new_leaf";
"htab_first_diff";
"htab_new_internal";
"htab_set";"warm_address";"warm_after_charge";
"htab_get";"record_pre_state_read";"heap_mark";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"mpt_fail";"trie_walk";"trie_lookup";"heap_release";"ws_account_leaf";"rlp_fail";
"rlp_read_length";"rlp_item_header";"scratch_mark";"scratch_release";"scratch_alloc";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"acct_new";"acct_empty";"get_account";"stack_push";"pc_add";
"op_balance";"sk_make";"nodedb_lookup";"ws_get_code";"get_code";"ext_code_of";"stack_push_word";
"op_extcodesize";"sat_word";"add_sat";"ceil32";"words_of";"u256_is_zero";"mul64x64";"memory_gas_cost";"extend_memory_cost1";"frame_mem_alloc";"extend_memory";"buffer_read";
"op_extcodecopy";"acct_is_empty";"u256_from_be";
"op_extcodehash";
"op_selfbalance"].
Definition YdgK(m:Yoa)f :=
if bool_decide(f=strlit "htab_set")then
match normal_quote_using YgbJ(YaZ m) (Yh guestFn_htab_set)with
|Some n=>m |+ (f,n)|None=>YtH m f end
else YtH m f.
Lemma Yhxa {F} m f : @Ydk F(YaZ m) ->
@Ydk F(YaZ(YdgK m f)).
Proof.
intro S;unfold YdgK;destruct(bool_decide _)eqn:Is;[|exact(YIh m f S)].
apply bool_decide_spec in Is;subst f.
destruct(normal_quote_using _ _ _)as[n|]eqn:Q;[|apply YIh,S].
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
exact(YmI m _ _ _ _ _ S D(YAk _ _ S _ _ YjfQ Q)).
Qed.
Definition access_leaf_table:=List.fold_left YdgK YgTd Yd62.
Lemma Yfly {F}:@Ydk F(YaZ access_leaf_table).
Proof. exact(YoB YdgK(fun t=>@Ydk F(YaZ t)) (@Yhxa F)YgTd Yd62(@YhtT F)). Qed.












Import QgZ Qak.
End QXV.

Module QJo.
Import Base.
Import string.
Import mlstring.
Import Ast.
Import QJg Qdn Qb6 QXV QT.
Open Scope N_scope.




Import Qzz.
Import GasLimit.
Definition YlqV := 4971464577897956904325267353802505861107632379721827322409092.












 
End QJo.

Module Qh1.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Lemma Yfbt:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ywr {F} (s t:state 64 F)ev ret:
code s=Yi -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
w2n ev+260<=dimword 64 ->
evaluate(Yh guestFn_to_address_masked,s)=(Some(panSem.Return ret),t) ->
YML s t(w2n ev+240)20.
Proof.
intros Code Ev Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Base & Body & ->).
change(eval s(Yfl(strlit "ev")240)=Some v)in Base.
rewrite(Ydy _ _ ev 240 Ev)in Base;injection Base as <-.
set(a:=(ev+n2w 240)%w)in *;set(entry:=set_var(strlit "a")(ValWord a)s)in *.
assert(A:w2n a=w2n ev+240)by(unfold a;apply Yq;lia).
assert(Aa:Ya entry(strlit "a")a)by apply YaS.
destruct(YaTG _ _ entry fin(Var Local(strlit "a"))_ _ _ a(w2n ev+240)20 YbQ4 Code Aa
(fun u z rv _ Pu B=>st_be32_writes u z a rv(w2n ev+240)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Body)
as(u & Lu & Cu & W & T).
assert(Au:Ya u(strlit "a")a)by(unfold Ya;rewrite Lu;exact Aa).
assert(O4:w2n(a+n2w 4)%w=w2n a+4)by(apply Yq;lia).
destruct(YaTG _ _ u fin _ _ _ _ _(w2n ev+240)20 Yfbt Cu(YaWO u _ 4 a Au)
(fun v z rv C Pv B=>st_be64_writes v z _ rv(w2n ev+240)20 C Pv ltac:(lia)ltac:(lia)ltac:(lia)B)T)
as(v & Lv & Cv & V & T').
assert(Av:Ya v(strlit "a")a)by(unfold Ya;rewrite Lv;exact Au).
assert(O12:w2n(a+n2w 12)%w=w2n a+12)by(apply Yq;lia).
destruct(YaTG _ _ v fin _ _ _ _ _(w2n ev+240)20 Yfbt Cv(YaWO v _ 12 a Av)
(fun w z rv C Pw B=>st_be64_writes w z _ rv(w2n ev+240)20 C Pw ltac:(lia)ltac:(lia)ltac:(lia)B)T')
as(w & _ & _ & Z & End).
exact(Yais _ _ _ _ _ W(Yais _ _ _ _ _ V(Yais _ _ _ _ _ Z(YbxY _ _ _ _ _ _ End)))).
Qed.




Local Opaque QXV.access_leaf_table Qdn.YaZ balance_tail Qb6.YdL YlqV.
End Qh1.

Module QaK.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Definition Yan:exp 64:=LoadByte(Op Add[Ya7(strlit "ev")48;Var Local(strlit "pc")]).
Definition Yve:prog 64:=Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err")].
Definition Yz:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yve))))
(strlit "op_dispatch")[Yan].




Definition YaY {F} (s:state 64 F)op:=set_locals(FEMPTY |+ (strlit "op",ValWord op)) (dec_clock s).
Lemma YgY {F} (s t:state 64 F)op k:
code s=Yi -> eval s Yan=Some(ValWord op) ->
evaluate(Yz,s)=(None,t) -> source_work YI Yz s=Some k ->
let entry:=YaY s op in
exists z j,source_work YI dispatcher entry=Some j /\
((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ t=set_locals(locals s)z /\ k=8+j) \/
(exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
let u:=set_var(strlit "err")exn(set_locals(locals s)z)in
evaluate(Yve,u)=(None,t) /\ source_work YI Yve u=Some h /\ k=8+j+h)).
Proof.
intros Code Fetch E W entry.
assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY |+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite Code,Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
rewrite Ybn in W;cbn[Yz work_layer]in W;unfold Yi4 in W;
cbn[extra.OPT_MMAP]in W;rewrite Fetch in W.
change(extra.OPT_MMAP(eval s) [])with(@Some(list(panSem.v 64)) [])in E,W.
cbn[option.OPTION_BIND]in E,W.
lazymatch type of E with context[lookup_code _ _ ?vs]=>change vs with[ValWord op]in E end.
lazymatch type of W with context[lookup_code _ _ ?vs]=>change vs with[ValWord op]in W end.
rewrite L in E,W;destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
change(set_locals(FEMPTY |+ (strlit "op",ValWord op)) (dec_clock s))with entry in E,W.
destruct(evaluate(dispatcher,entry))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
all:destruct(YaQ YI dispatcher entry)as(j & J);rewrite J in W;exists z,j;split;[exact J|].
- destruct(negb _)in E;[discriminate E|];injection E as <-;left;eexists;split;[reflexivity|split;[reflexivity|]];injection W as <-;change(8+(j+0)=8+j);lia.
- destruct(bool_decide _)eqn:Tag in E,W;[|discriminate E];apply bool_decide_spec in Tag;subst.
destruct(FLOOKUP _ _)in E,W;[|discriminate E];destruct(_ && _)%bool in E,W;[|discriminate E].
lazymatch type of E with evaluate(_,?st)=_=>destruct(YaQ YI Yve st)as(h & H)end.
rewrite H in W;injection W as <-;right;eexists _,h;split;[reflexivity|split;[exact E|split;[exact H|]]];change(8+(j+h)=8+j+h);lia.
Qed.
End QaK.

Module Qyf.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.

Import Qap Qr7 QcZ QY Qhz QZ Qdr.
Theorem YdQK {F} (s t:state 64 F)ev left spill ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord left) ->
eval s(Ya7(strlit "ev")192)=Some(ValWord spill) ->
evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
memory t(ev+n2w 64)%w=panSem.Word(left+spill)%w /\
memory t(ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals t=globals s /\ Yj t ev 184=Yj s ev 184.
Proof.
intros Ev Left Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(msg & last & _ & Body & ->).
set(entry:=set_var(strlit "msg")msg s)in *.
destruct(YcM _ _ _ _ _ _ Body)as(u & Add & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Copy & Tail').
destruct(YcM _ _ _ _ _ _ Tail')as(z & Clear & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as <- <-|discriminate End].
assert(L:eval entry(Ya7(strlit "ev")64)=Some(ValWord left))by exact Left.
assert(S:eval entry(Ya7(strlit "ev")192)=Some(ValWord spill))by exact Spill.
destruct(YbE _ _ _ _ _ _(Ydy entry _ ev 64 Ev) (Yapq entry _ _ _ _ L S)Add)as(_ & Credit & OtherAdd).
destruct(Ybi _ _ _ _ Add)as(_ & Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(Ybi _ _ _ _ Copy)as(_ & Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 192 Evv) (eq_refl:eval v(panLang.Const(n2w 0))=_)Clear)as(_ & Zero & Other).
destruct(Ybi _ _ _ _ Clear)as(_ & Gz).
assert(G:globals z=globals s)by(rewrite Gz,Gv,Gu;reflexivity).
pose proof(YbpH _ _ _ _ _(Ydy u _ ev 72 Eu)Copy)as OtherCopy.
change(memory z(ev+n2w 64)%w=panSem.Word(left+spill)%w /\ memory z(ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals z=globals s /\ memory z(ev+n2w 184)%w=memory s(ev+n2w 184)%w).
split;[rewrite Other,OtherCopy by frame_offsets;exact Credit|].
split;[exact Zero|split;[exact G|rewrite Other,OtherCopy,OtherAdd by frame_offsets;reflexivity]].
Qed.

Theorem Ydyb {F} (s t:state 64 F)ev spent left err ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) -> Ya s(strlit "err")err ->
eval s(Ya7(strlit "ev")184)=Some(ValWord spent) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord left) ->
evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
memory t(ev+n2w 64)%w=panSem.Word(n2w 0) /\
memory t(ev+n2w 184)%w=panSem.Word(spent+left)%w /\
memory t(ev+n2w 160)%w=panSem.Word err /\ globals t=globals s.
Proof.
intros Ev Err Spent Left Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Burn & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Clear & Tail').
destruct(YcM _ _ _ _ _ _ Tail')as(z & Flag & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as <- <-|discriminate End].
pose proof(Ydy s _ ev 184 Ev)as A.
destruct(YbE _ _ _ _ _ _ A(Yapq s _ _ _ _ Spent Left)Burn)as(_ & Charged & _).
destruct(Ybi _ _ _ _ Burn)as(Lu & Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbE _ _ _ _ _ _(Ydy u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_ & Zero & Other).
destruct(Ybi _ _ _ _ Clear)as(Lv & Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 160 Evv)Er Flag)as(_ & Error & Rest).
destruct(Ybi _ _ _ _ Flag)as(_ & Gz).
change(memory z(ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z(ev+n2w 184)%w=panSem.Word(spent+left)%w /\ memory z(ev+n2w 160)%w=panSem.Word err /\ globals z=globals s).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|split;[exact Error|rewrite Gz,Gv,Gu;reflexivity]]].
Qed.

Definition Ybeu {F} (s:state 64 F)ev balance spent :=
Yj s ev 64=panSem.Word balance /\ Yj s ev 184=panSem.Word spent.
Lemma Ybkv {F} (s t:state 64 F)ev balance spent addr value ptr w :
eval s addr=Some(ValWord ptr) -> eval s value=Some(ValWord w) ->
(ev+n2w 64)%w<>ptr -> (ev+n2w 184)%w<>ptr ->
Ybeu s ev balance spent -> evaluate(Store addr value,s)=(None,t) ->
Ybeu t ev balance spent /\ globals t=globals s.
Proof.
intros A V D1 D2[L B]E.
destruct(YbE _ _ _ _ _ _ A V E)as(_ & _ & Other).
unfold Ybeu,Yj in *;rewrite !Other by assumption.
split;[auto|exact(proj2(Ybi _ _ _ _ E))].
Qed.
Definition Ycmj:prog 64:=Seq(Store(Yfl(strlit "cur_cont")32) (panLang.Const(n2w 1)))
(panLang.Return(panLang.Const(n2w 0))).
Lemma YfU9 {F} (s t:state 64 F)ev rec balance spent ret :
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
(ev+n2w 64)%w<>(rec+n2w 32)%w -> (ev+n2w 184)%w<>(rec+n2w 32)%w ->
Ybeu s ev balance spent -> evaluate(Ycmj,s)=(Some(panSem.Return ret),t) ->
Ybeu t ev balance spent.
Proof.
intros Rec D1 D2 Slots E;destruct(YcM _ _ _ _ _ _ E)as(u & Mark & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
exact(proj1(Ybkv s u ev balance spent _(panLang.Const(n2w 1))_(n2w 1) (Ydy _ _ _ _ Rec)eq_refl D1 D2 Slots Mark)).
Qed.
Lemma YcxY {F} (s:state 64 F)a b c :
evaluate(Seq(Seq a b)c,s)=evaluate(Seq a(Seq b c),s).
Proof.
rewrite !(evaluate_eqn(Seq _ _)s);cbn[evaluate_body];rewrite !fix_clock_evaluate.
rewrite(evaluate_eqn(Seq a b));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[v|]u];[reflexivity|].
rewrite(evaluate_eqn(Seq b c));cbn[evaluate_body];rewrite fix_clock_evaluate;reflexivity.
Qed.
Definition Yduk {F} (s:state 64 F)ev err left spill spent :=
if bool_decide(err=n2w 1:>word 64)
then Ybeu s ev(left+spill)%w spent
else Ybeu s ev(n2w 0) (spent+(left+spill))%w.
Theorem Yf0d {F} (s t:state 64 F)ev rec empty err left spill spent ret :
code s=Yi -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
Ya s(strlit "err")err -> eval s(Yf3 64)=Some(ValWord left) ->
eval s(Yf3 192)=Some(ValWord spill) -> Yj s ev 184=panSem.Word spent ->
memaddrs s(ev+n2w 64)%w -> memaddrs s(ev+n2w 184)%w ->
evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
Yduk t ev err left spill spent.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(YdQK(set_locals(FEMPTY |++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit & _ & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yj v ev 184=Yj s ev 184)in Same.
assert(Reg:Ybeu v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/ i=184 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
unfold Yduk;destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qap.YlT write eq_refl _ _ _ Store). }
destruct(Ybkv v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(Ydy _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots & Gz).
apply(YfU9 z t ev rec _ _ ret);[rewrite Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Slots|exact Body].
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch Ycmj,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite YcxY in Run.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv' & z & A & L & Halt & Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as <-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(Ydyb entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero & Charged & _ & Gz).
+ apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+ apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+ exact Halt.
+ lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite YcxY in Clean.
destruct(YcM _ _ _ _ _ _ Clean)as(x & Put & Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(Ybkv w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(Ydy _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx & Gx).
destruct(YcM _ _ _ _ _ _ Tail)as(y & Put2 & End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(Ybkv x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (Ydy _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy & Gy).
eapply(YfU9 y t ev rec);[rewrite Gy,Gx,Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Sy|exact End].
Qed.

 
End Qyf.

Module Qdu.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Definition Y5A {F} (s:state 64 F):=eval s(Ya7(strlit "cur_cont")32)=Some(ValWord(n2w 1)).
Lemma YNt {F} (s:state 64 F)e p w:eval s e=Some(ValWord p) ->
memaddrs s p -> memory s p=panSem.Word w -> eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros A D M;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
Lemma Ydui {F} (s t:state 64 F)ret:
evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) -> Y5A t.
Proof.
intros E;cbv[Yh guestFn_frame_exception body]in E.
do 2(lazymatch type of E with evaluate(Seq ?a _,_)=_ =>
destruct(Ydl _ _ _ _ _(fun st en v H=>Yih a eq_refl st en _ H)E)as(? & _ & Tail);clear E;rename Tail into E end).
destruct(YcM _ _ _ _ _ _ E)as(u & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _ <-.
lazymatch type of Write with evaluate(_,?st)=_=>rename st into z end.
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Write as Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval extra.OPT_MMAP]in Check.
destruct(FLOOKUP _ _)as[[[rec]| | ]|]eqn:R;try discriminate Check;try(eexists;reflexivity). }
destruct Rec as(rec & R).
destruct(YbE z u(Yfl(strlit "cur_cont")32) (Const(n2w 1))_(n2w 1) (Ydy _ _ _ _ R)eq_refl Write)as(D & Cell & _).
destruct(Ybi _ _ _ _ Write)as(_ & G).
assert(R':FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite G;exact R).
assert(Du:memaddrs u(rec+n2w 32)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Write));exact D).
exact(YNt u _ _ _(Ydy u _ rec 32 R')Du Cell).
Qed.
Lemma Yeuy {F} (s t:state 64 F):
code s=Yi -> evaluate(Yve,s)=(None,t) -> Y5A t.
Proof.
intros Code E;destruct(YaQ YI Yve s)as(k & W).
destruct(YBG _ _ _ _ _ E W)as(vs & b & ls & sh & rv & z & j & _ & L & Call & _ & -> & _).
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
unfold Y5A;exact(Ydui _ _ _ Call).
Qed.

Definition Ygf:prog 64:=
match Yh guestFn_run_frames with Dec _ _ _(Seq(While _(Dec _ _ _(Seq p _)))_) => p | _=>panLang.Skip end.
Lemma Yllc {F} (s t:state 64 F)k:
Y5A s -> evaluate(Ygf,s)=(None,t) -> source_work YI Ygf s=Some k ->
t=set_var(strlit "done")(ValWord(n2w 1))s /\ k=9.
Proof.
intros St E W;cbv[Ygf Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(On:eval s g=Some(ValWord(n2w 1)))by
(change(eval s(Cmp NotEqual(Ya7(strlit "cur_cont")32) (Const(n2w 0)))=Some(ValWord(n2w 1)));
unfold Y5A in St;cbn[eval]in *;rewrite St;reflexivity);rewrite On in E,W end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;try discriminate E;injection E as <-.
split;[reflexivity|injection W as <-;reflexivity].
Qed.
End Qdu.

Module Qca.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac QbN.
Definition Ybuu:prog 64:=Assign Local(strlit "done")(Const(n2w 1)).
Lemma Ych9 {F} (s t:state 64 F)g p k:
evaluate(If g Ybuu p,s)=(None,t) ->
source_work YI(If g Ybuu p)s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1))s /\ k=1+operand_steps g+2) \/
(exists j,evaluate(p,s)=(None,t) /\ source_work YI p s=Some j /\ k=1+operand_steps g+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E,W.
- destruct(YcU _ _ _ _ E)as(v & [= <-] & ->);left;split;[reflexivity|].
injection W as <-;change(1+operand_steps g+(2+0)=1+operand_steps g+2);lia.
- destruct(YaQ YI p s)as(j & J);rewrite <-Ybn,J in W.
right;exists j;split;[exact E|split;[exact J|injection W as <-;reflexivity]].
Qed.

Lemma YatD {F} (s t:state 64 F)key sh e p k:
evaluate(Dec key sh e p,s)=(None,t) -> source_work YI(Dec key sh e p)s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(p,set_var key v s)=(None,u) /\
source_work YI p(set_var key v s)=Some j /\ t=YcP s u key /\ k=1+operand_steps e+j.
Proof.
intros E W;destruct(YdH _ _ _ _ _ _ E)as(v & u & V & Run & ->).
rewrite Ybn in W;cbn[work_layer]in W;rewrite V in W.
assert(Shape:bool_decide(sh=shape_of v)=true).
{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(bool_decide _);[reflexivity|discriminate E]. }
rewrite Shape,<-Ybn in W;destruct(YaQ YI p(set_var key v s))as(j & J).
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in W;rewrite J in W.
exists v,u,j;repeat split;assumption || (injection W as <-;reflexivity).
Qed.
Definition Ybj {F} (s:state 64 F)pc:=set_var(strlit "err")(ValWord(n2w 0))(set_var(strlit "pc")pc s).
Theorem YaBe {F} (s t:state 64 F)k:
evaluate(Ygf,s)=(None,t) -> source_work YI Ygf s=Some k ->
(Ya t(strlit "done")(n2w 1) /\ Yl t=Yl s /\ (k=9 \/ k=16 \/ k=28)) \/
(exists pc u j,eval s(Ya7(strlit "ev")0)=Some pc /\
evaluate(Yz,Ybj s pc)=(None,u) /\
source_work YI Yz(Ybj s pc)=Some j /\
t=YcP s(YcP(set_var(strlit "pc")pc s)u(strlit "err")) (strlit "pc") /\ k=28+j).
Proof.
intros E W.
destruct(Ych9 _ _ _ _ _ E W)as[(-> & ->)|(j & Next & J & ->)].
{ left;split;[apply YaS|split;[reflexivity|left;reflexivity]]. }
destruct(Ych9 _ _ _ _ _ Next J)as[(-> & ->)|(h & More & H & ->)].
{ left;split;[apply YaS|split;[reflexivity|right;left;reflexivity]]. }
destruct(YatD _ _ _ _ _ _ _ More H)as(pc & z & g & Pc & Select & G & -> & ->).
destruct(Ych9 _ _ _ _ _ Select G)as[(-> & ->)|(a & Execute & A & ->)].
{ left;split;[|split;[reflexivity|right;right;reflexivity]].
unfold Ya,YcP;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(YatD _ _ _ _ _ _ _ Execute A)as(v & u & n & [= <-] & Call & N & -> & ->).
right;exists pc,u,n;repeat split;assumption || (change(7+(7+(5+(7+(2+n))))=28+n);lia).
Qed.
End Qca.

Module QbmG.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Definition YcIb:prog 64:=Call(Some(None,None))(strlit "op_balance") [].
Definition YhFY:=Seq YcIb(panLang.Return(Const(n2w 0))).
Lemma YbnL:YfR(n2w 49)dispatcher=Some(33,Some YhFY).
Proof. vm_compute;reflexivity. Qed.
End QbmG.

Module QAI.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK QbmG QG9 QXV Qdn.





Lemma YajH:Ybsd YI 3 Yve=Some 95.
Proof. vm_compute;reflexivity. Qed.
End QAI.

Module Qa1.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Definition YU:=match Yh guestFn_run_frames with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition Ybv:=match YU with Dec _ _ _(Seq _ p)=>p|_=>panLang.Skip end.
Definition Ya2 {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))s.
Lemma YaaR {F} (s t:state 64 F)p q k:
evaluate(Seq p q,s)=(None,t) -> source_work YI(Seq p q)s=Some k ->
exists u j h,evaluate(p,s)=(None,u) /\ source_work YI p s=Some j /\
evaluate(q,u)=(None,t) /\ source_work YI q u=Some h /\ k=1+j+h.
Proof.
intros E W;destruct(Ya3 _ _ _ _ E)as(u & P & Q).
rewrite Ybn in W;cbn[work_layer]in W;rewrite P,<-!Ybn in W.
destruct(YaQ YI p s)as(j & J),(YaQ YI q u)as(h & H).
rewrite J,H in W;injection W as <-;exists u,j,h;repeat split;assumption || (change(1+(j+h)=1+j+h);lia).
Qed.
Lemma YbY6 {F} (s t:state 64 F)k:
Ya s(strlit "done")(n2w 0) -> evaluate(Ybv,s)=(None,t) ->
source_work YI Ybv s=Some k -> t=s /\ k=5.
Proof.
intros D E W;cbv[Ybv YU Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 0)))by
(cbn[eval];rewrite D;reflexivity);rewrite Off in E,W end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|injection W as <-;reflexivity].
Qed.
Lemma YQv {F} (s t:state 64 F):
evaluate(Yz,s)=(None,t) ->
exists b:word 8,eval s Yan=Some(ValWord(w2w b)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E.
destruct(eval s Yan)as[v|]eqn:V;[|discriminate E].
assert(ByteVal:forall a,eval s(LoadByte a)=Some v -> exists b:word 8,v=ValWord(w2w b)).
{ intro a;cbn[eval];destruct(eval s a)as[[[p]| | ]|];try discriminate;destruct(mem_load_byte _ _ _ _)as[b|];try discriminate;intros[= <-];eexists;reflexivity. }
destruct(ByteVal _ V)as(b & ->);exists b;reflexivity.
Qed.
Lemma YavL {F} (s t:state 64 F)k:
code s=Yi -> evaluate(Yz,s)=(None,t) -> source_work YI Yz s=Some k ->
FLOOKUP(locals t)(strlit "done")=FLOOKUP(locals s)(strlit "done").
Proof.
intros C E W;destruct(YQv s t E)as(b & B).
destruct(YgY _ _ _ _ C B E W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- reflexivity.
- destruct(YBG _ _ _ _ _ Handler H)as(vs & pc & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem Ynt {F} (s t:state 64 F)k:
code s=Yi -> evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
((exists mid u j,evaluate(Ygf,Ya2 s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yl mid=Yl s /\
evaluate(Ybv,mid)=(None,u) /\ source_work YI Ybv mid=Some j /\
Yl t=Yl u /\ (k=12+j \/ k=19+j \/ k=31+j)) \/
(exists pc u(b:word 8)j,let entry:=Ybj(Ya2 s)pc in
eval s(Ya7(strlit "ev")0)=Some pc /\ eval entry Yan=Some(ValWord(w2w b)) /\
evaluate(Yz,entry)=(None,u) /\ source_work YI Yz entry=Some j /\
Yl t=Yl u /\ k=36+j)).
Proof.
intros C E W.
destruct(YatD _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(YaaR _ _ _ _ _ Body B)as(mid & j & h & Select & J & Finish & H & ->).
destruct(YaBe _ _ _ Select J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(k=2+(1+j+h))in K;lia.
- right;destruct(YQv _ _ Call)as(byte & Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)u n C Call N).
unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in * end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcP,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YbY6 last fin h Dl Finish H)as(-> & ->).
exists pc,u,byte,n;split;[exact Pc|split;[exact Byte|split;[exact Call|split;[exact N|split;[reflexivity|]]]]].
change(k=2+(1+(28+n)+5))in K;lia.
Qed.
End Qa1.

Module Qbj.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Definition Ybvn {F} (p:prog 64):=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) -> Yaw8 r.
Fixpoint handler_flow(depth:nat) (p:prog 64):bool:=
if falls_through p then true else
match depth with O=>false|S d=>match p with
| Dec _ _ _ q=>handler_flow d q
| Seq a b | If _ a b=>handler_flow d a && handler_flow d b
| Call(Some(None,Some(_,(_,handler))))_ _=>handler_flow d handler
| _=>false end end.
Lemma YhXn {F} tag key h f args:
@Ybvn F h -> @Ybvn F(Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
- destruct(negb _)in E;injection E as <- _;exact I.
- destruct(bool_decide _)in E;[|injection E as <- _;exact I].
destruct(FLOOKUP _ _)in E;[|injection E as <- _;exact I];destruct(_ && _)%bool in E;[exact(IH _ _ _ E)|injection E as <- _;exact I].
Qed.
Lemma Yf5s {F} depth p:handler_flow depth p=true -> @Ybvn F p.
Proof.
revert p;induction depth as[|d IH];intros p H;cbn[handler_flow]in H;destruct(falls_through p)eqn:Flow;try discriminate H;try exact(Yih p Flow).
destruct p;try discriminate H.
- intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as <- _;exact(IH _ H _ _ _ R).
- apply Bool.andb_true_iff in H as(A & B);intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[res|]u]eqn:R;[injection E as <- _;exact(IH _ A _ _ _ R)|exact(IH _ B _ _ _ E)].
- apply Bool.andb_true_iff in H as(A & B);intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- _;exact I].
destruct(negb _)in E;[exact(IH _ A _ _ _ E)|exact(IH _ B _ _ _ E)].
- destruct o as[[[dst|] [[tag[key h]]|]]|];try discriminate H;apply YhXn;exact(IH _ H).
Qed.
Lemma YamX {F}:@Ybvn F YU.
Proof. apply(Yf5s 16);vm_compute;reflexivity. Qed.

Definition Yap:exp 64:=Cmp NotEqual(Var Local(strlit "go")) (Const(n2w 0)).
Definition Ycc:prog 64:=While Yap YU.
Inductive frame_trace {F}:state 64 F -> state 64 F -> N -> Prop:=
| frames_finished s:eval s Yap=Some(ValWord(n2w 0)) -> frame_trace s s 4
| frames_stepped s u t j rest:Yal Yap s=true ->
evaluate(YU,dec_clock s)=(None,u) -> source_work YI YU(dec_clock s)=Some j ->
frame_trace u t rest -> frame_trace s t(4+(j+rest)).
Lemma Yf0h {F} (s t:state 64 F)r k:
evaluate(Ycc,s)=(r,t) -> source_work YI Ycc s=Some k ->
Yaw8 r /\ (r=None -> frame_trace s t k).
Proof.
remember(clock s)as fuel eqn:Rank;revert s t r k Rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s t r k -> E W.
unfold Ycc in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
destruct(eval s Yap)as[[[w]| | ]|]eqn:Guard;try solve[injection E as <- <-;split;[exact I|discriminate]].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W.
- apply bool_decide_spec in Z;subst w;injection E as <- <-;injection W as <-;split;[exact I|intros _;apply frames_finished;exact Guard].
- destruct(clock s=?0)eqn:Clock;[injection E as <- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct(evaluate(YU,dec_clock s))as[[v|]u]eqn:Run.
{ pose proof(YamX _ _ _ Run)as Exit;destruct v;try contradiction;injection E as <- <-;split;try exact I;discriminate. }
cbn[negb andb YmW]in W;rewrite <-Ybn in W.
destruct(YaQ YI YU(dec_clock s))as(j & J).
destruct(YaQ YI Ycc u)as(rest & H).
fold Ycc in W;rewrite J,H in W;injection W as <-.
pose proof(evaluate_clock _ _ _ _ Run)as Less;cbn[clock dec_clock set_clock]in Less;apply N.eqb_neq in Clock.
destruct(IH(clock u)ltac:(lia)u t r rest eq_refl E H)as(Exit & Rec);split;[exact Exit|intro NoneR].
apply(frames_stepped s u t j rest);[unfold Yal;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact J|exact(Rec NoneR)].
Qed.

Import QsO.
Theorem YaDW {F} (s t:state 64 F)rv k:
evaluate(Yh guestFn_run_frames,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_run_frames)s=Some k ->
exists fin j,frame_trace(set_var(strlit "go")(ValWord(n2w 1))s)fin j /\ Yl t=Yl fin /\ k=5+j.
Proof.
intros E W.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & u & [= <-] & Body & ->).
destruct(YaKm _ _ _ _ _ _ _ _ E W)as(v & u' & n & [= <-] & Body' & N & K).
rewrite Body in Body';injection Body' as <-.
assert(NoReturn:forall(a b:state 64 F)x,evaluate(Ycc,a)<>(Some(panSem.Return x),b)).
{ intros a b x R;destruct(YaQ YI Ycc a)as(g & G);exact(proj1(Yf0h a b _ g R G)). }
destruct(Yax6 _ _ _ _ _ _ NoReturn Body N)as(fin & j & h & Loop & J & End & H & ->).
exists fin,j;split;[exact(proj2(Yf0h _ _ _ j Loop J)eq_refl)|].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _ <-.
split;[reflexivity|rewrite Ybn in H;injection H as <-;change(k=2+(1+(j+2)))in K;lia].
Qed.
 
End Qbj.

Module Qb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qc2 Qam Qay QaH Qag QdG QN QU QT QJ Qaa Qa5.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yjd:=Yh guestFn_execute_block.
Definition tx_guard:exp 64:=Cmp Less(loc "i") (loc "ntx").
Definition YLL:prog 64:=Call(Some(None,None))(strlit "process_transaction")[loc "tx";loc "i"].
Definition YhkN:prog 64:=Assign Local(strlit "i") (increment(strlit "i")(n2w 1)).
Definition scaled_index:exp 64:=Panop Mul[loc "i";Const(n2w 16)].
Definition decode_args:list(exp 64):=[panLang.Load One(Op Add[loc "ptxs";scaled_index]);
panLang.Load One(Op Add[loc "ptxs";scaled_index;Const(n2w 8)])].
Definition Yaza:=Seq Skip(Seq YLL(Seq Skip YhkN)).
Definition Yd1:=DecCall(strlit "tx")One(strlit "decode_transaction")decode_args Yaza.
Definition YeU:=While tx_guard Yd1.
Definition Ygg:=match declaration_named(strlit "ptxs")Yjd with
| Some(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q | _=>Skip end.
Definition Yd3c(p:prog 64):=match p with
| Seq(While _(DecCall _ _ f _ _))_=>bool_decide(f=strlit "decode_transaction") | _=>false end.



Lemma Yh7Q {F} (s t:state 64 F)k :
code s=Yi -> evaluate(YLL,s)=(None,t) ->
source_work YI YLL s=Some k ->
exists(entry z:state 64 F)ret j,evaluate(Yar,entry)=(Some(panSem.Return ret),z) /\
memaddrs entry=memaddrs s /\ Yx entry=Yx s /\ Yx t=Yx z /\
code entry=Yi /\ source_work YI Yar entry=Some j /\ reached YLL s Yar entry /\ k=3+j.
Proof.
intros C E W;unfold YLL in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yar,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yar,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(YaQ YI Yar entry)as(j & J);rewrite J in W.
destruct(negb _)in E;[discriminate E|];injection E as <-.
assert(Enter:entry_call s(strlit "process_transaction") [loc "tx";loc "i"]Yar ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
assert(R:reached YLL s Yar entry)by(eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Enter)]).
exists entry,z,v,j;split;[exact B|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact C|];split;[exact J|];split;[exact R|];injection W as <-;change(3+(j+0)=3+j);lia.
Qed.

Lemma Yh7R {F} (s t:state 64 F)k :
code s=Yi -> evaluate(Yaza,s)=(None,t) ->
source_work YI Yaza s=Some k ->
exists(entry z:state 64 F)ret j,evaluate(Yar,entry)=(Some(panSem.Return ret),z) /\
memaddrs entry=memaddrs s /\ Yx entry=Yx s /\ Yx t=Yx z /\
code entry=Yi /\ source_work YI Yar entry=Some j /\ reached Yaza s Yar entry /\ k=12+j.
Proof.
intros C E W;unfold Yaza in E,W.
assert(Sk:forall u:state 64 F,evaluate(Skip,u)=(None,u))by(intro u;rewrite evaluate_eqn;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybn in W;cbn[work_layer]in W;rewrite Sk in W.
destruct(evaluate(YLL,s))as[[r|]u]eqn:Call;[discriminate E|].
rewrite Sk in W;rewrite <-Ybn in W.
destruct(YaQ YI YLL s)as(j & J);rewrite J in W.
destruct(Yh7Q _ _ _ C Call J)as(entry & z & ret & h & B & EntryDom & InMem & OutMem & Code & H & Rc & ->).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E;cbn[YhkN evaluate_body]in E.
destruct(eval u _)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
assert(CallReached:reached Yaza s YLL s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _(Sk s))]|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ CallReached Rc)as EntryReached.
exists entry,z,ret,h;repeat(split;[assumption|]);injection W as <-;change(1+(1+(1+((3+h)+(1+(1+4)))))=12+h);lia.
Qed.

Definition Yb1R:=YI Yd1+12.
Theorem YbEt {F} (s t:state 64 F)k :
code s=Yi -> evaluate(Yd1,s)=(None,t) ->
source_work YI Yd1 s=Some k ->
exists(decode decode_end entry z:state 64 F)tx ret d j,
evaluate(Yh guestFn_decode_transaction,decode)=(Some(panSem.Return tx),decode_end) /\
source_work YI(Yh guestFn_decode_transaction)decode=Some d /\
memaddrs entry=memaddrs s /\ memaddrs decode=memaddrs s /\ code decode=code s /\ Yx decode=Yx s /\ Yx entry=Yx decode_end /\
Yx t=Yx z /\ evaluate(Yar,entry)=(Some(panSem.Return ret),z) /\ code entry=Yi /\
source_work YI Yar entry=Some j /\ reached Yd1 s Yar entry /\ k=Yb1R+d+j.
Proof.
intros C E W;unfold Yd1 in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(decode:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yh guestFn_decode_transaction,decode))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Shapes;[|discriminate E].
lazymatch type of E with context[evaluate(Yaza,?st)]=>set(cont:=st)in * end.
destruct(evaluate(Yaza,cont))as[o u]eqn:T;injection E as -> <-.
destruct(YaQ YI(Yh guestFn_decode_transaction)decode)as(d & D);rewrite D in W.
destruct(YaQ YI Yaza cont)as(h & H);rewrite H in W.
assert(Cc:code cont=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ B);exact C).
destruct(Yh7R _ _ _ Cc T H)as(entry & last & ret & j & Run & EntryDom & InMem & OutMem & Code & J & Rc & ->).
assert(Me:memaddrs entry=memaddrs s)by(rewrite EntryDom;exact(proj1(evaluate_invariants _ _ _ _ B))).
assert(Enter:entry_call s(strlit "decode_transaction")decode_args(Yh guestFn_decode_transaction)ls rt)
by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh,Rt.
assert(Cont:reached Yd1 s Yaza cont)by
(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact B|exact Sh|exact Rt]]).
pose proof(Yn _ _ _ _ _ _ Cont Rc)as EntryReached.
exists decode,z,entry,last,v,ret,d,j;repeat(split;[assumption || reflexivity|]);injection W as <-;change(YI Yd1+(d+(12+j))=Yb1R+d+j);unfold Yb1R;lia.
Qed.

Import Qbj Qf2.
Lemma YhkT {F}:@Ybvn F Yd1.
Proof. apply(Yf5s 16);vm_compute;reflexivity. Qed.

 
Inductive block_transactions {F}:state 64 F -> state 64 F -> list N -> list N -> Prop:=
| transactions_finished s:eval s tx_guard=Some(ValWord(n2w 0)) -> block_transactions s s[] []
| transactions_stepped(s u t decode dz entry z:state 64 F)tx ret d j decoded processed :
Yal tx_guard s=true -> evaluate(Yd1,dec_clock s)=(None,u) ->
evaluate(Yh guestFn_decode_transaction,decode)=(Some(panSem.Return tx),dz) ->
source_work YI(Yh guestFn_decode_transaction)decode=Some d ->
memaddrs entry=memaddrs s -> memaddrs decode=memaddrs s -> code decode=code s -> Yx decode=Yx s -> Yx entry=Yx dz -> Yx u=Yx z ->
evaluate(Yar,entry)=(Some(panSem.Return ret),z) -> code entry=Yi ->
source_work YI Yar entry=Some j ->
reached Yd1(dec_clock s)Yar entry ->
block_transactions u t decoded processed -> block_transactions s t(d::decoded) (j::processed).

Definition loop_total decoded processed:=
4+(4+Yb1R)*N.of_nat(List.length decoded)+fold_right N.add 0 decoded+fold_right N.add 0 processed.
Lemma YhkY {F} (s t:state 64 F)r k :
code s=Yi -> evaluate(YeU,s)=(r,t) -> source_work YI YeU s=Some k ->
Yaw8 r /\ (r=None -> exists decoded processed,block_transactions s t decoded processed /\ k=loop_total decoded processed).
Proof.
remember(clock s)as fuel eqn:Rank;revert s t r k Rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s t r k -> C E W.
unfold YeU in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
destruct(eval s tx_guard)as[[[w]| | ]|]eqn:Guard;try solve[injection E as <- <-;split;[exact I|discriminate]].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W.
- apply bool_decide_spec in Z;subst w;injection E as <- <-;injection W as <-;split;[exact I|intros _;exists[],[];split;[constructor;exact Guard|reflexivity]].
- destruct(clock s=?0)eqn:Clock;[injection E as <- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct(evaluate(Yd1,dec_clock s))as[[v|]u]eqn:Run.
{ pose proof(YhkT _ _ _ Run)as Exit;destruct v;try contradiction;injection E as <- <-;split;try exact I;discriminate. }
cbn[negb andb YmW]in W;rewrite <-Ybn in W.
destruct(YaQ YI Yd1(dec_clock s))as(j & J).
destruct(YaQ YI YeU u)as(rest & H).
fold YeU in W;rewrite J,H in W;injection W as <-.
pose proof(evaluate_clock _ _ _ _ Run)as Less;cbn[clock dec_clock set_clock]in Less;apply N.eqb_neq in Clock.
destruct(IH(clock u)ltac:(lia)u t r rest eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)E H)as(Exit & Rec);split;[exact Exit|intro NoneR].
destruct(YbEt(dec_clock s)u j C Run J)as
(decode & dz & entry & z & tx & ret & d & h & D & DW & EntryDom & Dom & DecCode & Begin & Middle & End & Tx & Code & TW & EntryReached & ->).
destruct(Rec NoneR)as(decoded & processed & Tail & Cost).
exists(d::decoded),(h::processed);split.
+ econstructor;[unfold Yal;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact D|exact DW|exact EntryDom|exact Dom|exact DecCode|exact Begin|exact Middle|exact End|exact Tx|exact Code|exact TW|exact EntryReached|exact Tail].
+ change(4+((Yb1R+d+h)+rest)=loop_total(d::decoded) (h::processed));rewrite Cost;unfold loop_total;cbn[List.length fold_right];rewrite Nat2N.inj_succ;nia.
Qed.


Import Qa8 Qfi.
End Qb0.

Module Qbl.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qb0 QU Qd3 Qg1 QRB Qiz QQ QJ Qa8 Qay QaH.
Open Scope N_scope.
Definition YaSi {F}:state 64 F -> N:=YZx(strlit "ptxs") (strlit "i")16 1.

Lemma Yfe6 {F} (s u:state 64 F) :
memaddrs s=ordinaryDomain -> evaluate(Yd1,dec_clock s)=(None,u) ->
YaSi u<YaSi s.
Proof.
intros Dom Run.
set(base:=strlit "ptxs");set(key:=strlit "i").
assert(Read:Yb0j Yd1=Some(false,indexed_address base key 16))by reflexivity.
destruct(Ya4K _ _ _ _ _ _ Read Run(or_introl eq_refl))as(v & V).
destruct(Y5V _ _(dec_clock s)_ Dom V)as(w & A & Inside).
destruct(YajT _ _ _ _ _ A)as(p & i & P & I & Eq);injection Eq as ->.
pose proof(YhS base Yd1 0 eq_refl(dec_clock s)p P)as B.
pose proof(YhS key Yd1 1 eq_refl(dec_clock s)i I)as J.
rewrite Run,(proj1 WORD_ADD_0)in B;rewrite Run in J.
unfold YaSi,YZx;fold base key.
rewrite(Yud _ _ _ _ _ 16 B J),Yans.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A.
apply Y9M;[split;reflexivity || discriminate|exact Inside].
Qed.




Lemma YbN {F} root(s:state 64 F)p t :
reached root s p t -> memaddrs t=memaddrs s.
Proof.
intro R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(proj1(evaluate_invariants _ _ _ _ E))end.
Qed.

Definition YaSh:=(heapEnd-sourceBase+15)/16.
Lemma Ydc4 {F} (s:state 64 F):YaSi s<=YaSh.
Proof.
unfold YaSi,YZx,YaSh.
destruct(eval s _)as[[[w]| | ]|];try lia.
unfold Ywx;apply N.Div0.div_le_mono;lia.
Qed.
Example transaction_capacity_value:YaSh=1944059871.
Proof. vm_compute;reflexivity. Qed.
End Qbl.

Module QcSK.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import QpK Qdn.
Open Scope N_scope.
Import Qb1k Qml Qb6 QN QT.
Import Ast.
Definition YfM1:=YhiT ++ map strlit["decode_access_list";"decode_authorizations";"decode_transaction_rlp";"decode_transaction"].
Definition decoder_table:=fold_left YtH YfM1(affine_prices 1).

Import panLang.
Import panSem.
Import Qb3 Qay QaH QJ QQ Qbl Qb0.
Definition decode_price:=307582133172611052218743750397653797825150868645448723979938973624843983916836140109856866405671066.
Lemma YinV {F}:@Ydk F(YaZ decoder_table).
Proof.
unfold decoder_table;generalize(@Y7d F 1);generalize(affine_prices 1).
induction YfM1 as[|f fs IH];intros m Env;cbn[fold_left];[exact Env|apply IH,YIh,Env].
Qed.
End QcSK.

Module QS9.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QdhP QcSK Qb6 Qdt Qdn QqD QN QT Qay Qb3.
Open Scope N_scope.
Definition YcyU(m:Yoa)f:Yoa:=
match FLOOKUP Yi f with Some(_,(body,_))=>
match Yeoc(YaZ m)body with Some price=>m |+ (f,price)|None=>m end
|None=>m end.
Definition YcJD:=map strlit["decode_access_list";"decode_authorizations";"decode_blob_hashes";"decode_transaction_rlp";"decode_transaction"].
Definition YhOK:=fold_left YcyU YcJD decoder_table.

Lemma YkIg {F} m f: @Ydk F(YaZ m) -> List.In f YcJD ->
@Ydk F(YaZ(YcyU m f)).
Proof.
intros Env InF;unfold YcyU.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|exact Env].
destruct(Yeoc(YaZ m)body)as[n|]eqn:Q;[|exact Env].
apply(YmI m f ps body sh n Env D).
unfold YcJD in InF;cbn[map List.In]in InF.
destruct InF as[<- | [<- | [<- | [<- | [<- | []]]]]].
all:lazymatch type of D with FLOOKUP Yi(strlit ?key)=_ =>
let decl:=lazymatch key with
| "decode_access_list"=>constr:(guestFn_decode_access_list)
| "decode_authorizations"=>constr:(guestFn_decode_authorizations)
| "decode_blob_hashes"=>constr:(guestFn_decode_blob_hashes)
| "decode_transaction_rlp"=>constr:(guestFn_decode_transaction_rlp)
| "decode_transaction"=>constr:(guestFn_decode_transaction)end in
assert(Body:body=Yh decl)by
(let project:=constr:(fun row:option(list(mlstring*shape)*(prog 64*shape))=>match row with Some(_, (p,_))=>p|None=>Skip end)in
change(project(Some(ps,(body,sh)))=Yh decl);rewrite <-D;vm_compute;reflexivity);
subst body end.
1-3:eapply Yhtu;[exact Env|auto|exact Q].
all:refine(YAk _ _ Env _ _ _ Q);
unfold Yh;cbn[guestFn_decode_transaction_rlp guestFn_decode_transaction panLang.body loop_obligations];
repeat split.
Qed.

Lemma YaBb {A B:Type} (step:A->B->A) (P:A->Prop) (selected:list B) :
(forall a b,P a -> List.In b selected -> P(step a b)) ->
forall xs a,(forall b,List.In b xs -> List.In b selected) -> P a -> P(fold_left step xs a).
Proof.
intros S xs;induction xs as[|x xs IH];intros a Sub H;[exact H|].
cbn[fold_left];apply IH;[intros b Member;apply Sub;right;exact Member|apply S;[exact H|apply Sub;left;reflexivity]].
Qed.


Definition YfwN:=3416181482492218807043679984839084058151677260038763581040568869306845348784890.


Local Opaque YhOK YaZ YfwN.


Local Transparent YfwN.
End QS9.

Module QVB.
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
Import Qa0 QU QT QaeY Qb6 Qfi Qu6 Qdx Qay QQ QN Qdt.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qi1 QbMy Qrp Qdn QmE.
Import panProps.
Import QbRm QaX Qat Qav QA7 QAi QaBP.
Local Opaque evaluate Yi.
Import Qb1m Qa5 Qb3 QbRk QaH Qdz Qay QdG.
Import QcSF QcSG QpK Qb6.
Definition Yezn:=map strlit["trap_with";"alloc";"ssz_fail";"ssz_split_var_list";
"decode_bytes_list";"ssz_check_offsets";"ssz_fixed_list_count";"decode_payload";"decode_requests";"decode_stateless_input"].
Definition Yezm:=fold_left YtH Yezn FEMPTY.
Import Qai7 QS9.
Definition Yf8o {F}:@Ydk F(YaZ Yezm):=
YaBb YtH(fun m=>@Ydk F(YaZ m))Yezn
(fun a b H _=>YIh a b H)Yezn FEMPTY(fun b H=>H)YaPI.
Definition YemT:=match YaV5 with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition decoder_call_price:=14554481074156836243531.
Example decoder_call_quote:YdL(YaZ Yezm)YemT=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((YI Y6e+1823)+(YI YaV5+(YeIe+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):
mapped s -> sh_memaddrs s=sharedDomain ->
Qdx.YbV s(Yh guestFn_decode_host_input)mapped_host_price.
Proof.
intros M Dom;change(Yh guestFn_decode_host_input)with(Seq Y6e YaV5).
apply Ys3.
- apply YaGI;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
intros r t k;exact(Yg9L(set_locals ls(dec_clock s))r t k M).
- intros mid A;pose proof(YP _ _ _ _ A M)as Mm;destruct(evaluate_invariants _ _ _ _ A)as(_ & Sh & _).
unfold YaV5;apply YaNr with(post:=fun _=>True);[exact Mm| |].
+ intros ps p ret ls D;rewrite input_blob_decl in D;injection D as <- <- <-;split;[|auto].
exact(YgmQ(set_locals ls(dec_clock mid))Mm(eq_trans Sh Dom)).
+ intros u ls Mu _ r t k;exact(Ye7 _ Yf8o _ _ decoder_call_quote(set_locals ls u)r t k Mu).
Qed.
End QVB.

Module QSI.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Lemma Ye1p {F} key sh f args tail a b(s:state 64 F) (post:panSem.v 64 ->state 64 F -> Prop) :
mapped s ->
(forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->
let entry:=set_locals ls(dec_clock s)in Qdx.YbV entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post v u) ->
(forall(u:state 64 F)v,mapped u -> post v u -> Qdx.YbV(set_var key v(set_locals(locals s)u))tail b) ->
Qdx.YbV s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia];destruct(clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
lazymatch entry with set_locals ?ls _ => destruct(call ps body ret ls eq_refl)as[paid returns]end;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaQ YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as <- _;
pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as <-;lia.
Qed.
Definition YgUU:=YaS5(YaS5 FEMPTY(strlit "st_le32")) (strlit "st_le64").
Lemma YkLN {F}:@Ydk F(YaZ YgUU).
Proof. repeat apply YbTq;exact YaPI. Qed.
Definition Yk73:=scan_site_quote(YaZ YgUU)serializer.
Definition YlSY:=loop_prices YI(Yh guestFn_output_write).
Example output_prices_checked:(Yk73,YlSY)=(Some 531,Some(9,17)).
Proof. vm_compute;reflexivity. Qed.
Lemma YjYl {F} (s:state 64 F)src len w:
mapped s -> eval s len=Some(ValWord w) -> let site:=discard "output_write" [src;len]in
Qdx.YbV s site(YI site+(9+17*w2n w)).
Proof.
intros M Len site;apply YaGI;intros vs b ls sh Args L.
cbn[OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s src)as[v|];[|discriminate Args];injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(proj1 output_code_lookup)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros r t k E Nt W.
lazymatch type of W with source_work _ _ ?st=Some k=>set(entry:=st)in * end.
pose proof(YjYE entry w eq_refl)as Clock.
pose proof(Yas0 YI _ _ _ entry k(f_equal snd output_prices_checked)W)as Bound.
change(clock entry<=w2n w+clock(snd(evaluate(Yh guestFn_output_write,entry))))in Clock.
nia.
Qed.
Definition YlSG:=discard "output_write" [local_arg "out";increment(strlit "n")(n2w 1)].
Definition Ye6v args st halt a b:=
YI(DecCall(strlit "n")One(strlit "serialize_result")args(YeNX st halt))+
(531+(1+(a+(1+((YI YlSG+(9+17*44))+b))))).
Lemma Yg4L {F} args st halt a b:
YdL YvA st=Some a ->counter_effect(strlit "n")st=Some 0 ->YdL YvA halt=Some b ->
@Ycm F YI(DecCall(strlit "n")One(strlit "serialize_result")args(YeNX st halt))
(Ye6v args st halt a b).
Proof.
intros S Keeps H s r t k M;apply Ye1p with(post:=fun v _=>v=ValWord(n2w 43));[exact M| |].
- intros ps p sh ls D;rewrite(proj2 output_code_lookup)in D;injection D as <- <- <-;split.
+ intros o u j;exact(Yg17 _ YkLN _ _(f_equal fst output_prices_checked) (set_locals ls(dec_clock s))o u j M).
+ intros v u;exact(YczE _ _ serializer_result _ u v).
- intros u v Mu ->;unfold YeNX;apply Ys3.
+ intros o last j;exact(Ye7 _ Yy7 _ _ S(set_var(strlit "n")(ValWord(n2w 43))(set_locals(locals s)u))o last j Mu).
+ intros z R;pose proof(YP _ _ _ _ R Mu)as Mz.
lazymatch type of R with evaluate(_,?start)=_=>assert(N:Ya start(strlit "n")(n2w 43))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(Yor _ _ _ Keeps start _ N)as Preserve end.
rewrite R,(proj1 WORD_ADD_0)in Preserve.
apply YGN;[exact Mz| |exact(@Ye7 F _ Yy7 _ _ H)].
exact(YjYl z _ _(n2w 44)Mz(Ybc _ _ _(n2w 1)Preserve)).
Qed.
Definition YduP:=Ye6v
[local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]
(fst(fst YcPB)) (snd YcPB) (YI(fst(fst YcPB)))8.
Lemma YesG {F}:@Ycm F YI YaGx YduP.
Proof. exact(@Yg4L F[local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)] (fst(fst YcPB)) (snd YcPB)5 8 eq_refl eq_refl eq_refl). Qed.
Definition YbzO:=Ye6v(fst(fst Yccc)) (snd(fst Yccc)) (snd Yccc) (YI(snd(fst Yccc)))8.
Lemma Yfb5 {F}:@Ycm F YI YdbO YbzO.
Proof. exact(@Yg4L F(fst(fst Yccc)) (snd(fst Yccc)) (snd Yccc)5 8 eq_refl eq_refl eq_refl). Qed.
End QSI.

Module QhZ.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QpK QS9 QGy QVA Qsx Qfi Qrp.
Definition YbQK:=map strlit["mem_init";"trap_with";"alloc";"sha256_init";"keccak_init";"ssz_init";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init";"heap_mark";"heap_release";"evm_init";"st_be32";"bswap64";"st_be64";"addr_from_words";"fork_init"].
Definition Yavt:=fold_left YtH YbQK FEMPTY.
Definition Ybq6 {F}:@Ydk F(YaZ Yavt):=
YaBb YtH(fun m=>@Ydk F(YaZ m))YbQK
(fun a b H _=>YIh a b H)YbQK FEMPTY(fun b H=>H)YaPI.
Definition Yg6s {F} p n:=forall s:state 64 F,mapped s ->sh_memaddrs s=sharedDomain ->Qdx.YbV s p n.
Fixpoint fine_prefix(fuel:nat)prices(p:prog 64):option N*prog 64:=
match fuel,p with S d,Seq a b=>let '(n,tail):=fine_prefix d prices b in
(Ylp 1(Yto(YdL prices a)n),tail)
|_,_ =>(Some 0,p)end.


Definition YljL:=fine_prefix 14(YaZ Yavt) (Yh guestFn_main).
Definition Yblk:=3262348592921021522241898629782.
Example checked_startup_prefix:YljL=(Some Yblk,Ybg5).
Proof. vm_compute;reflexivity. Qed.
Definition caught_decode_price:=YI Ygc+(mapped_host_price+YduP).
Lemma caught_decoder_work {F}:@Yg6s F Ygc caught_decode_price.
Proof.
intros s M D;apply Yb0c;[exact M| |exact YesG].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)))by(vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _ <- _;exact(mapped_host_decoder_work(set_locals ls(dec_clock s))M D).
Qed.
End QhZ.

Module QakL.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ Qdt QN QT Qdx Qi1 Qai7 QVB.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import QhZ QkY Qay Qmq QSI QGy QpH QoM Qu6.
Local Opaque Yi evaluate.
Lemma Ybsz:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YjZe input(s t:state 64 HostMemory):
mapped s ->Y58 input s ->evaluate(Ygc,s)<>(None,t).
Proof.
intros M Big E;unfold Ygc in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- unfold lookup_code in L;rewrite Ybsz in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
eapply(YjZa input(set_locals ls(dec_clock s)));[exact M|exact Big|exact B].
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_ && _)%bool;[|discriminate].
eapply(Y5r YaGx);[reflexivity|exact E].
Qed.
Definition Yc0u:=1+(YI Ygc+(Ygxx+YduP)+0).
Lemma Ygxy input(s:state 64 HostMemory)tail:
mapped s ->Y58 input s -> YbV s(Seq Ygc tail)Yc0u.
Proof.
intros M Big;apply Ys3.
- apply Yb0c;[exact M| |exact YesG].
intros ps p ret ls Fn;rewrite Ybsz in Fn;injection Fn as _ <- _.
exact(YjY9 input(set_locals ls(dec_clock s))M Big).
- intros mid E;exact(False_rect _(YjZe input s mid M Big E)).
Qed.
End QakL.

Module Qb7X.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qaw QiZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YdzM {F} (initial:ffi.ffi_state F)p := forall(s t:state 64 F)r,mapped s -> panSem.ffi s=initial ->
evaluate(p,s)=(r,t) -> successful r -> panSem.ffi t=initial.
Definition Yi7b {F} (initial:ffi.ffi_state F)f := forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->
forall(s t:state 64 F)v,mapped s -> panSem.ffi s=initial -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> panSem.ffi t=initial.
Definition YcTG {F} initial allow := forall f,allow f=true -> @Yi7b F initial f.
Import finite_map.
Import string.

Definition inert_primitive(p:prog 64) := match p with
| Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint host_check(allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>host_check allow a && host_check allow b
| Dec _ _ _ b|While _ b=>host_check allow b
| DecCall _ _ f _ b=>allow f && host_check allow b
| panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f
| panLang.Call(Some(Some(k,key),None))f _=>allow f
| _=>inert_primitive p end.
Lemma YjaT {F} initial p : inert_primitive p=true -> @YdzM F initial p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat first[solve[injection E as <- <-;exact A]|

match type of E with context[match ?x with _=>_ end]=>destruct x end].
all: injection E as <- <-;destruct v;exact A.
Qed.

Lemma YlLP {F} initial g b : @YdzM F initial b -> @YdzM F initial(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(bool_decide _);[injection E as <- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as <- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok || exact I];try solve[injection E as <- <-;contradiction].
all: exact(IH(clock u)ltac:(lia)u eq_refl t r(YP _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.

Lemma Yco6 {F} initial allow : @YcTG F initial allow -> forall p,host_check allow p=true -> @YdzM F initial p.
Proof.
intros Env p;induction p;cbn[host_check];try apply YjaT;try apply IHp;try(intros Check;apply YlLP,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;exact A];destruct(bool_decide _);[|injection E as <- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as <- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YP _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[inert_primitive]in Check;try discriminate Check.
all: destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
all: pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;first[exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YP _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.

Import finite_map.
Import string.
Definition YdgN(allow:mlstring->bool)f :=
match FLOOKUP Yi f with
| Some(_,(p,_))=>if host_check allow p then fun name=>if decide(name=f)then true else allow name else allow
| None=>allow end.
Lemma YiHi {F} initial allow f : @YcTG F initial allow -> @YcTG F initial(YdgN allow f).
Proof.
intros Env;unfold YdgN;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(host_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Yco6 initial allow Env body Check st t _ M A Run I)end.
Qed.
End Qb7X.

Module Qcfr.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qb7X QbP Qkp QhZ QkY QT QN.
Open Scope N_scope.
Definition YdY6:=fold_left YdgN YbQK(fun f=>bool_decide(f=strlit "trap_with")).
Lemma YdaC {F} initial:@YcTG F initial YdY6.
Proof.
apply(YoB YdgN(@YcTG F initial) (YiHi initial)).
intros f T;apply bool_decide_spec in T;subst f;intros vs p ls sh L s t v M H R.
unfold lookup_code in L;rewrite YLJ in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exfalso;exact(YNE _ _ _ R).
Qed.
Fixpoint prefix_host_check fuel(p:prog 64):=match fuel,p with
|S n,Seq a b=>host_check YdY6 a && prefix_host_check n b
|_,_=>true end.
Example startup_host_checked:prefix_host_check 14(Yh guestFn_main)=true.
Proof. vm_compute;reflexivity. Qed.
Example clear_host_checked:host_check YdY6 Ybpf=true.
Proof. vm_compute;reflexivity. Qed.
End Qcfr.

Module QzL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qb6.
Import QJ.
Section Regions.
Variable marks:prog 64->option N.
Variable loop:exp 64->prog 64->option N.
Variable callee:mlstring->option N.
Fixpoint region_quote(p:prog 64) :=
match marks p with Some n=>Some n|None=>
Ylp(YI p) (match p with
| Dec _ _ _ b=>region_quote b
| Seq a b=>Yto(region_quote a) (region_quote b)
| If _ a b=>YCC N.max(region_quote a) (region_quote b)
| DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>Yto(callee f) (region_quote b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end)end.
Lemma Yabo {F} valid safe
(step:forall p(s:state 64 F)q u,safe p=true -> mapped s -> valid p s -> child_run p s q u -> valid q u):
YbcT valid callee -> forall p n,region_checks valid marks p -> context_checks valid safe loop p ->
region_quote p=Some n -> YCE valid p n.
Proof. apply(YfGH valid safe step marks loop callee region_quote);intros[];reflexivity. Qed.
End Regions.
Fixpoint marked_regions(marks:prog 64->option N) (p:prog 64) : list(prog 64*N) :=
match marks p with Some n=>[(p,n)]|None=>match p with
| Seq a b|If _ a b=>marked_regions marks a++marked_regions marks b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>marked_regions marks b
| _=>[]end end.
Lemma Y3M {F} (valid:prog 64->state 64 F->Prop)marks :
forall p,(forall q n,In(q,n) (marked_regions marks p) -> YCE valid q n) ->
region_checks valid marks p.
Proof.
fix IH 1;intros p;destruct p;cbn[marked_regions region_checks];destruct(marks _)eqn:M;intros All;
try solve[apply All;left;reflexivity|exact I|apply IH,All|split;apply IH;intros;apply All,in_or_app;auto].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH,All.
Qed.
End QzL.

Module QaAY.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Fixpoint find_swap(p:prog 64):option(prog 64):=match p with
|Dec k _ _ q=>if bool_decide(k=strlit "t")then Some p else find_swap q
|DecCall _ _ _ _ q|While _ q=>find_swap q
|Seq a b=>match find_swap a with Some s=>Some s|None=>find_swap b end
|_=>None end.
Definition YbzU dst src:prog 64:=Assign Local(strlit dst) (Var Local(strlit src)).
Definition YeRU:=Dec(strlit "t")One(Var Local(strlit "r0"))
(Seq(YbzU "r0" "r1")(Seq(YbzU "r1" "t")(Seq(YbzU "t" "s0")
(Seq(YbzU "s0" "s1")(Seq(YbzU "s1" "tmp")(YbzU "tmp" "t")))))).



Import QaY QaX.
Local Opaque evaluate.
Lemma YheS {F} dst src w(s t:state 64 F):
Ya s(strlit src)w ->evaluate(YbzU dst src,s)=(None,t) ->
t=set_var(strlit dst)(ValWord w)s.
Proof. intros W E;destruct(YcU _ _ _ _ E)as(v & Read & ->);change(FLOOKUP(locals s)(strlit src)=Some v)in Read;rewrite W in Read;congruence. Qed.
Ltac swap_lookup:=unfold Ya in *;cbn[set_var upd_locals locals set_locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Lemma YkaY {F} (s t:state 64 F)a b x y temp :
Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "s0")x ->
Ya s(strlit "s1")y ->Ya s(strlit "tmp")temp ->
evaluate(YeRU,s)=(None,t) ->
Ya t(strlit "r0")b /\Ya t(strlit "r1")a /\Ya t(strlit "s0")y /\
Ya t(strlit "s1")temp /\Ya t(strlit "tmp")x /\ memory t=memory s.
Proof.
intros A B X Y Tmp E;destruct(YdH _ _ _ _ _ _ E)as(v & u & V & Steps & ->).
change(FLOOKUP(locals s)(strlit "r0")=Some v)in V;rewrite A in V;injection V as <-.
repeat lazymatch type of Steps with evaluate(Seq(YbzU ?dst ?src) ?tail,?st)=(None,?last)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let Tail:=fresh "Tail" in destruct(Ya3 _ _ _ _ Steps)as(mid & Step & Tail);clear Steps;rename Tail into Steps;
let w:=lazymatch src with "r1"=>constr:(b)|"t"=>constr:(a)|"s0"=>constr:(x)|"s1"=>constr:(y)|"tmp"=>constr:(temp)end in
let L:=fresh in assert(L:Ya st(strlit src)w)by swap_lookup;
rewrite(YheS dst src w st mid L Step)in Steps;clear Step L end.
lazymatch type of Steps with evaluate(YbzU ?dst ?src,?st)=(None,u)=>
let L:=fresh in assert(L:Ya st(strlit src)x)by swap_lookup;
rewrite(YheS dst src x st u L Steps)end.
unfold Ya,YcP;cbn[locals set_locals];repeat split;
rewrite FLOOKUP_pan_res_var_thm;cbn[locals set_var upd_locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition YaQg {F} (s:state 64 F)base:=
match highest_slot s base 13 with Some j=>j+1|None=>0 end.
Lemma YeRS {F} (s:state 64 F)base cutoff : YT8 s base cutoff ->YaQg s base<=cutoff.
Proof.
intros High;unfold YaQg;pose proof(Yeyu s base 13)as Spec.
destruct(highest_slot s base 13)as[d|];[destruct Spec as(Small & Nonzero & _)|lia].
change(d<13)in Small;destruct(N.lt_ge_cases d cutoff);[lia|];exfalso;apply Nonzero;intros k K;apply High;lia.
Qed.
Lemma YkaW {F} (s:state 64 F)base n : n<13 -> ~YXu s base n ->n<YaQg s base.
Proof.
intros Small NZ;unfold YaQg;pose proof(Yeyu s base 13)as Spec.
destruct(highest_slot s base 13)as[d|].
- destruct Spec as(_ & _ & High);destruct(N.le_gt_cases n d);[lia|];contradiction(NZ(High n ltac:(change(d<n<13);lia))).
- exact(False_rect _(NZ(Spec n Small))).
Qed.
Lemma YhYh {F} (s:state 64 F)base n v :
YXm s base n v ->YaQg s base<=n.
Proof.
intros[(_ & Zero)|(d & Smaller & _ & _ & High)].
- pose proof(YeRS _ _ _ Zero);lia.
- pose proof(YeRS _ _ _ High);lia.
Qed.
Definition YUt {F} (s:state 64 F):=match FLOOKUP(locals s)(strlit "r1")with
|Some(Val(Word b))=>YaQg s b|_=>0 end.
Lemma YdON {F} (s t:state 64 F)base:memory s=memory t ->YaQg s base=YaQg t base.
Proof.
intro Mem;unfold YaQg;assert(E:forall n,highest_slot s base n=highest_slot t base n).
{ induction n;[reflexivity|];cbn[highest_slot];destruct(decide(YXu s base(N.of_nat n)))as[Es|Ns], (decide(YXu t base(N.of_nat n)))as[Et|Nt];try congruence.
- exfalso;apply Nt;intros k K;specialize(Es k K);unfold YsR in Es|-*;rewrite <-Mem;exact Es.
- exfalso;apply Ns;intros k K;specialize(Et k K);unfold YsR in Et|-*;rewrite Mem;exact Et. }
rewrite E;reflexivity.
Qed.
 
End QaAY.

Module Qcpl.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import QadL QaHg QaYr QcE QaP QYr QaY Qdr QaAY.
Local Opaque evaluate Yi.
Lemma YfwY {F} (s t:state 64 F)dst shift n ret addr :
code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "s")(n2w shift) ->
Ya s(strlit "db")(n2w n) ->shift+n<13 ->
(forall j,j<13 ->YaCK dst addr j) ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C A S Db Cap Away E.
set(P:=fun(_:N)(u:state 64 F)=>code u=Yi /\ Ya u(strlit "a")dst /\
Ya u(strlit "s")(n2w shift) /\ memory u addr=memory s addr).
assert(Start:P 0(set_var(strlit "i")(ValWord(n2w 0))s)).
{ unfold P,Ya;cbn[set_var upd_locals set_locals locals code];try rewrite !FLOOKUP_UPDATE;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i")(n2w i) ->P i u ->
evaluate(snd YIU,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Le Idx(Cod & Ptr & Sh & Keep)Run;unfold P.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cod)|].
split;[unfold Ya;rewrite(Ybl(strlit "a") (snd YIU)eq_refl _ _ _ Run Logic.I);exact Ptr|].
split;[unfold Ya;rewrite(Ybl(strlit "s") (snd YIU)eq_refl _ _ _ Run Logic.I);exact Sh|].
rewrite <-Keep;exact(YcCV(dec_clock u)v dst shift i Cod Ptr Sh Idx Run addr(Away(shift+i)ltac:(lia))). }
destruct(YcCW n P s t ret ltac:(lia)Db Start Step E)as(last & (_ & _ & _ & K) & Mem);rewrite Mem;exact K.
Qed.

Import asm.

Import lemmas.
Import extra.
Import Qav QhI.
Definition Yhl7:prog 64:=panLang.Call(Some(None,None))(strlit "fq_poly_submul")
[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");
Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]].
Lemma YlGI {F} (s t:state 64 F)tmp j addr :
code s=Yi ->Ya s(strlit "tmp")tmp ->Ya s(strlit "j")(n2w j) ->j<13 ->
(forall i,i<13 ->YaCK tmp addr i) ->evaluate(Yhl7,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away Run;destruct(YbI _ _ _ _ _ Run Logic.I)
as(vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tmp,Idx in Args.
destruct(FLOOKUP(locals s)(strlit "s1"))as[s1|],(FLOOKUP(locals s)(strlit "qj"))as[qj|];try discriminate Args;injection Args as <-.
assert(Sub:(n2w 12-n2w j:word 64)%w=n2w(12-j))by(replace 12 with((12-j)+j)at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring).
assert(Decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb[One;One;One;One]);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>refine(YfwY entry mid tmp j(12-j)ret addr C eq_refl eq_refl _ ltac:(lia)Away Body)end.
change(Some(@ValWord 64(n2w 12-n2w j)%w)=Some(ValWord(n2w(12-j))));rewrite Sub;reflexivity.
Qed.

Import QfI Qag QarD Qb3.
Fixpoint find_j_loop(p:prog 64):option(prog 64):=match p with
|While(Cmp asm.Lower(Var Local k)_)b=>if bool_decide(k=strlit "j")then Some p else find_j_loop b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>find_j_loop b
|Seq a b=>match find_j_loop a with Some q=>Some q|None=>find_j_loop b end|_=>None end.
Definition YlGJ:=Cmp asm.Equal(Var Local(strlit "qz")) (panLang.Const(n2w 0)):exp 64.
Definition YddT:=Cmp asm.Lower(Var Local(strlit "j")) (panLang.Const(n2w 13)):exp 64.
Definition YlGE:=panLang.Assign Local(strlit "j") (Op asm.Add[Var Local(strlit "j");panLang.Const(n2w 1)]):prog 64.
Definition update_body:=Dec(strlit "qj")(Comb[One;One;One;One])
(panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "q");Panop Mul[Var Local(strlit "j");panLang.Const(n2w 32)]]))
(DecCall(strlit "qz")One(strlit "u256_is_zero") [Var Local(strlit "qj")]
(Seq(If YlGJ Yhl7 panLang.Skip)YlGE)).


Lemma YlGz {F} (s t:state 64 F)tmp j addr:
code s=Yi ->Ya s(strlit "tmp")tmp ->Ya s(strlit "j")(n2w j) ->j<13 ->
(forall i,i<13 ->YaCK tmp addr i) ->evaluate(update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away E.
destruct(YdH _ _ _ _ _ _ E)as(val & z & Read & Bind & ->).
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & b & ls & rt & zero & mid & last & Args & Look & Test & Tail & ->).
lazymatch type of Test with evaluate(_,?entry)=_=>set(st:=entry)in * end.
change(code(set_var(strlit "qj")val s))with(code s)in Look;rewrite C in Look.
assert(Mid:memory mid=memory s).
{ pose proof(@YsA F 2(strlit "u256_is_zero")eq_refl vs b ls rt Look st mid _ C Test)as P;exact(f_equal fst P). }
lazymatch type of Tail with evaluate(_,?entry)=_=>set(cont:=entry)in * end.
assert(Cc:code cont=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
assert(D:Ya cont(strlit "tmp")tmp /\ Ya cont(strlit "j")(n2w j))by
(unfold cont,Ya;cbn[locals upd_locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as(T & J);destruct(Ya3 _ _ _ _ Tail)as(u & Guard & Inc).
destruct(YcU _ _ _ _ Inc)as(v & _ & ->);change(memory u addr=memory s addr);rewrite <-Mid.
change(memory u addr=memory cont addr).
destruct(YpI _ _ _ _ Guard)as[(w & _ & _ & Step)| ->];[exact(YlGI _ _ _ _ _ Cc T J Cap Away Step)|reflexivity].
Qed.

Import Qdz QaFx.
Theorem Yhl4 {F} (s t:state 64 F)tmp addr :
code s=Yi ->Ya s(strlit "tmp")tmp ->(forall i,i<13 ->YaCK tmp addr i) ->
evaluate(While YddT update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t Fuel C Tmp Away E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YddT)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as <-;reflexivity].
assert(NZ:w<>n2w 0)by(intro Z;subst w;discriminate Active).
destruct(lower_true _ _ _ _ G NZ)as(index & upper & Idx & [= <-] & Less).
change(w2n index<13)in Less;pose proof Idx as J;rewrite <-(n2w_w2n index)in J.
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(update_body,dec_clock s))as[[res|]mid]eqn:Step.
{ pose proof(Yih update_body eq_refl _ _ _ Step);destruct res;contradiction || discriminate E. }
assert(Keep:Ya mid(strlit "tmp")tmp)by(unfold Ya;rewrite(Ybl(strlit "tmp")update_body eq_refl _ _ _ Step Logic.I);exact Tmp).
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
rewrite(IH(clock mid)ltac:(lia)mid t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep Away E).
exact(YlGz(dec_clock s)mid tmp(w2n index)addr C Tmp J Less Away Step).
Qed.
Corollary YlGG {F} (s t:state 64 F)tmp base :
code s=Yi ->Ya s(strlit "tmp")tmp ->Yzn tmp base ->
evaluate(While YddT update_body,s)=(None,t) ->
forall j k,j<13 ->k<4 ->YsR t base j k=YsR s base j k.
Proof.
intros C T Apart Loop j k J K;apply(Yhl4 _ _ tmp _ C T);[|exact Loop].
intros i I;exact(Apart i j k I J K).
Qed.
End Qcpl.

Module QcSL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QYr QaAJ QqD Qb6 Qb3 Qay QaH Qdx QQ Qdn QcE.
Import QaxK QmE QAi QdG.
Lemma YiNM {F} key : @Ycm F YI(YbdH key)
(YI(YbdH key)+Ybqh 13).
Proof.
intros s r t k M E Nt W;unfold YbdH in W,E;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
cbn[extra.OPT_MMAP eval]in E,W;destruct(FLOOKUP(locals s)key)as[ptr|];[|injection W as <-;change(4<=4+Ybqh 13);vm_compute;discriminate || reflexivity].
assert(D:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),D in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W;match type of W with context[if(?a && ?b)%bool then _ else _]=>destruct(a && b)%bool end;[|injection W as <-;change(4<=4+Ybqh 13);vm_compute;discriminate || reflexivity].
destruct(clock s=?0);[injection W as <-;change(4<=4+Ybqh 13);vm_compute;discriminate || reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?body,?st)]=>set(entry:=st)in *;destruct(evaluate(body,entry))as[out u]eqn:B;
destruct(YaQ YI body entry)as[h H];rewrite H in W end.
assert(Ok:out<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
assert(Nn:Ya entry(strlit "n") (n2w 13))by reflexivity.
pose proof(YiPw entry(n2w 13)M Nn out u h B Ok H)as Cost.
destruct out as[res|];[destruct res|];injection W as <-;change(YI(YbdH key)+(h+0)<=YI(YbdH key)+Ybqh 13).
all:change(h<=Ybqh 13)in Cost;lia.
Qed.
Definition YchQ:=panLang.Store YaDj(Var Local(strlit "cf")).
Definition YegY:=match division_iteration with Dec _ _ _ bind=>bind|_=>panLang.Skip end.
Definition Yem2:=YI(YbdH(strlit "r0"))+Ybqh 13.
End QcSL.

Module QbRo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QYr QaAJ QqD Qb6 Qb3 Qay QaH Qdx QQ Qdn QcE.
Import QaxK QmE QAi QdG.
Import QcSL QA7 Qu6.
Definition Ydks:=option_map(fun mul=>(1+operand_steps Yfez)+(YI YegY+(mul+
(1+(YI YchQ+(1+((YI Yb6v+44027)+Yem2))))))) (YaZ YGL(strlit "fq_mul")).
Lemma YhOp {F} (s:state 64 F)n price : Ydks=Some price -> n<13 ->
mapped s -> Ya s(strlit "d1") (n2w n) -> Qdx.YbV s division_iteration price.
Proof.
unfold Ydks;destruct(YaZ YGL(strlit "fq_mul"))as[mul|]eqn:Mq;[|discriminate];intros[= <-]Cap M D1.
set(rest:=1+(YI YchQ+(1+((YI Yb6v+44027)+Yem2)))).
refine(Ybcv(strlit "top")YgM Yfez YegY s(YI YegY+(mul+rest))_).
intros v V Shape;set(st:=set_var(strlit "top")v s).
refine(YcAE st(strlit "cf")YgM(strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")] (Seq YchQ division_tail)mul rest M _).
intros vs p ls sh Args Look entry.
assert(Decl:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_fq_mul,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code st)with(code s)in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
split;[intros r t k;exact(@Yalc F _ _ _ _ _ Decl Mq entry r t k M)|].
intros ret u Run;set(mid:=set_var(strlit "cf")ret(set_locals(locals st)u)).
assert(Mu:mapped mid)by exact(YP _ entry u _ Run M).
apply(Ys3 mid YchQ division_tail(YI YchQ) (1+((YI Yb6v+44027)+Yem2))).
- intros r t k;exact(@Ye7 F YvA Yy7 YchQ _ eq_refl mid r t k Mu).
- intros z Store;assert(Mz:mapped z)by exact(YP _ mid z _ Store Mu).
assert(Dz:Ya z(strlit "d1") (n2w n)).
{ unfold Ya;rewrite(proj1(Ybi _ _ _ _ Store));unfold mid,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact D1. }
apply YGN;[exact Mz|exact(Ylql z n Mz Cap Dz)|exact(@YiNM F(strlit "r0"))].
Qed.
End QbRo.

Module QaSe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QYr QaAJ QqD Qb6 Qb3 Qay QaH Qdx QQ Qdn QcE.
Import QaxK QmE QAi QdG.
Import QcSL QA7 Qu6.
Import QbRo.
Lemma YgKP {F} (s:state 64 F)base a b v : a<=b -> YXm s base a v -> YXm s base b v.
Proof. intros Le[Z|(d & D & E & NZ & H)];[left;exact Z|right;exists d;split;[lia|auto]]. Qed.
Lemma YdX7 {F} (s:state 64 F)d n : d<13 -> n<13 ->
Ya s(strlit "d0") (n2w d) -> Ya s(strlit "d1") (n2w n) ->
eval s YO4=Some(ValWord(if n<=?d then n2w 1 else n2w 0)).
Proof.
intros D Nn L R;cbn[YO4 eval];rewrite L,R;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 d);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N d) (Z.of_N n)),(N.leb_spec n d);lia || reflexivity.
Qed.
Lemma Ye6j {F} (s:state 64 F)n : n<13 ->
Ya s(strlit "d0") (n2w 0-n2w 1)%w -> Ya s(strlit "d1") (n2w n) ->
eval s YO4=Some(ValWord(n2w 0)).
Proof.
intros Nn L R;cbn[YO4 eval];rewrite L,R;cbn[word_cmp ValWord];rewrite word_lt_Zs.
change(Zs(n2w 0-n2w 1:word 64)%w)with(-1)%Z;unfold Zs;rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(-1) (Z.of_N n));[reflexivity|lia].
Qed.
Theorem YixA {F} (s t:state 64 F)dst src qb n lead inverse value :
n<13 -> lead<YgS -> YamW lead inverse -> Yzn dst src -> Yzn qb dst -> Yzn qb src ->
YcOQ s dst src qb n lead inverse -> FLOOKUP(locals s)(strlit "d0")=Some value -> YXm s dst 13 value ->
evaluate(While YO4 division_iteration,s)=(None,t) ->
YcOQ t dst src qb n lead inverse /\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ YXm t dst n v.
Proof.
intros Cap Lb Inv Apart Qd Qs;remember(clock s)as fuel eqn:Fuel;revert s value Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as(M & D & S & Q & D1 & LX & Lead & Rd & Rs & Ac).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct Cert as[(-> & Zero)|(d & Db & -> & NZ & High)].
- rewrite(Ye6j s n Cap D0 D1)in E;change((@None(result 64),s)=(None,t))in E;injection E as <-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead(conj Rd(conj Rs Ac)))))))))|eexists;split;[exact D0|left;auto]].
- rewrite(YdX7 s d n Db Cap D0 D1)in E;destruct(N.leb_spec n d)as[Active|Exit].
2:{ change((@None(result 64),s)=(None,t))in E;injection E as <-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead(conj Rd(conj Rs Ac)))))))))|exists(ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(Yih division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction || discriminate E. }
destruct(YixG(dec_clock s)u dst src qb d n lead inverse(proj1 M)D S Q D0 D1 LX Inv(conj Active Db)Lead Lb Rd Rs Apart Qd Qs Ac High Run)as(v & V & Next & Du & Su & Lu).
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u v eq_refl);[|exact V|apply(YgKP u dst d 13 v);[lia|exact Next]|exact E].
split;[exact(YP _ _ _ _ Run M)|].
repeat match goal with |- Ya _ ?key _ /\ _ =>split;[unfold Ya;rewrite(Ybl key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybl(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|split;[exact Du|split;[exact Su|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _);unfold YxS;rewrite Dom;exact Ac.
Qed.
End QaSe.

Module QaAv.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import QadL QaHg QaYr QcE QaP QYr QaY Qdr QaAY.
Local Opaque evaluate Yi.
Import Qcpl QnG Qbc QaFx QZ.
Import lemmas.
Import extra.
Import Qav.
Definition YbRD:=panLang.Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "tmp");Var Local(strlit "s0");Const(n2w 416)]:prog 64.
Definition YaKs:=Seq YbRD(Dec(strlit "j")One(Const(n2w 0))
(Seq(While YddT update_body)YeRU)).
Fixpoint after_division(p:prog 64):option(prog 64):=match p with
|Seq(While(Cmp _(Var Local k) (Var Local l))_)q =>
if bool_decide(k=strlit "d0") && bool_decide(l=strlit "d1")then Some q else after_division q
|Seq a b=>match after_division a with Some q=>Some q|None=>after_division b end
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>after_division q|_=>None end.


Definition YJy(a b:word 64):=w2n a+416<=w2n b \/ w2n b+416<=w2n a.
Lemma Ylxa {F} (s t:state 64 F)tmp base :
code s=Yi ->Ya s(strlit "tmp")tmp ->
w2n tmp+416<dimword 64 ->w2n base+416<dimword 64 ->YJy tmp base ->
evaluate(YbRD,s)=(None,t) ->forall j k,j<13 ->k<4 ->
YsR t base j k=YsR s base j k.
Proof.
intros C T Room Broom Sep E j k J K;destruct(YbI _ _ _ _ _ E Logic.I)
as(vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args.
destruct(FLOOKUP(locals s)(strlit "s0"))as[src|];[injection Args as <-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite C,D in Look. destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YVH st mid tmp 416 ret eq_refl eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Body)as Copy end.
apply Copy;rewrite Yq by lia;unfold YJy in Sep;lia.
Qed.

Definition Ydaq {F} (s t:state 64 F)base:=forall j k,j<13 ->k<4 ->
YsR t base j k=YsR s base j k.
Lemma Ykqi {F} (s t:state 64 F)base : Ydaq s t base ->YaQg t base=YaQg s base.
Proof.
intro Cells;unfold YaQg.
assert(E:forall n,(n<=13)%nat ->highest_slot t base n=highest_slot s base n).
{ induction n;intro B;[reflexivity|];cbn[highest_slot].
assert(L:N.of_nat n<13)by lia.
destruct(decide(YXu t base(N.of_nat n)))as[T|T],(decide(YXu s base(N.of_nat n)))as[S|S];try reflexivity;try solve[apply IHn;lia].
- exfalso;apply S;intros k K;rewrite <-(Cells _ _ L K);exact(T k K).
- exfalso;apply T;intros k K;rewrite(Cells _ _ L K);exact(S k K). }
rewrite E by lia;reflexivity.
Qed.
Theorem Ydt3 {F} (s t:state 64 F)a b x y tmp :
code s=Yi ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->
Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->
w2n tmp+416<dimword 64 ->evaluate(YaKs,s)=(None,t) ->
Ya t(strlit "r0")b /\Ya t(strlit "r1")a /\Ya t(strlit "s0")y /\
Ya t(strlit "s1")tmp /\Ya t(strlit "tmp")x /\
(forall base,w2n base+416<dimword 64 ->YJy tmp base ->Ydaq s t base).
Proof.
intros C A B X Y Tmp Room E;destruct(Ya3 _ _ _ _ E)as(v & Copy & Decl).
destruct(YdH _ _ _ _ _ _ Decl)as(j & z & [= <-] & Tail & ->).
set(st:=set_var(strlit "j") (ValWord(n2w 0))v)in *.
destruct(Ya3 _ _ _ _ Tail)as(u & Loop & Swap).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact C).
assert(Loc:forall k,framed k(While YddT update_body)=true -> k<>strlit "j" ->
FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Fr Diff;rewrite(Ybl _ _ Fr _ _ _ Loop Logic.I);unfold st;cbn[locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Same|_];[congruence|];exact(Ybl k YbRD eq_refl _ _ _ Copy Logic.I). }
assert(U:Ya u(strlit "r0")a /\Ya u(strlit "r1")b /\Ya u(strlit "s0")x /\Ya u(strlit "s1")y /\Ya u(strlit "tmp")tmp).
{ unfold Ya;repeat split;rewrite Loc by(reflexivity || discriminate);assumption. }
destruct U as(Au & Bu & Xu & Yu & Tu);destruct(YkaY _ _ _ _ _ _ _ Au Bu Xu Yu Tu Swap)as(A' & B' & X' & Y' & T' & Mem).
repeat split;try solve[eapply YcI;[discriminate|assumption]].
intros base R Sep i k I K;change(YsR z base i k=YsR s base i k).
unfold YsR at 1;rewrite Mem;fold(YsR u base i k).
assert(Tst:Ya st(strlit "tmp")tmp).
{ unfold Ya,st;cbn[locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybl(strlit "tmp")YbRD eq_refl _ _ _ Copy Logic.I);exact Tmp. }
assert(D:Yzn tmp base)by(apply Yea1;unfold YJy in *;lia).
rewrite(YlGG st u tmp base Cv Tst D Loop i k I K).
exact(Ylxa s v tmp base C Tmp Room R Sep Copy i k I K).
Qed.

Import QaSe QaxK Q9g Qas5 QaDf.
Definition YJr:=Seq(While YO4 division_iteration)YaKs.
Lemma YdYM {F} (s t:state 64 F)base:
Ydaq s t base ->YPM s base ->YPM t base.
Proof.
intros Same Valid i I;destruct(Valid i I)as(x & Slot & Bound);exists x;split;[|exact Bound].
exact(YatO s t base i x(fun k K=>Same i k I K)Slot).
Qed.
End QaAv.

Module Qcfs.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import QaAv QYr QaxK QbRo QYq QYg Q9g QaFx Qas5 QaAJ Qdn Qml Qb6 Qay Qb3 QAi Qdx QU.
Open Scope N_scope.
Abbreviation rotate_quote := (Yl0(YaZ YGL)2 YaKs).






Lemma YfRB {F} (s:state 64 F)base v :
FLOOKUP(locals s)(strlit "d0")=Some v -> YXm s base 13 v ->
exists fuel,YbFU s base fuel.
Proof.
intros D[(-> & _)|(j & Small & -> & _ & High)];[exists 0;left;auto|exists(j+1);right;exists j;auto].
Qed.
End Qcfs.

Module QaNK.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Definition YDj:=match first_while(Yh guestFn_fq12_inv)with Some(While _ b)=>b|_=>Skip end.
Definition YgP0(p:prog 64):option N:=match p with
|Seq(While(Cmp _(Var Local a)(Var Local b))_)_=>if bool_decide(a=strlit "d0") && bool_decide(b=strlit "d1")then Some 46612724385215 else None
|_=>None end.


Abbreviation euclid_pass_quote := (region_quote YgP0(fun _ _=>None) (YaZ YGL)YDj).
Import Qcfs Qb3 Qay QQ Qb6 QqD Qas5 QaFx Q9g.
Definition pass_cost:=12250165209153784684497018476009841210141.


Lemma YeLn {F} (valid:prog 64->state 64 F->Prop)p:
context_checks valid(fun _=>true)(fun _ _=>None)p.
Proof.
revert p;fix rec 1;intro p;destruct p;cbn[context_checks];split;try reflexivity;try exact Logic.I;try apply rec;try solve[split;apply rec|intros;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];cbn;try apply rec;exact Logic.I.
Qed.




Local Opaque region_quote YaZ YGL YDj YJr.
End QaNK.

Module QBz.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QpK QS9 QGy QVA Qsx Qfi Qrp.
Import QJ QzL QhZ QaNK.
Lemma reached_prefix_sound {F} root(start:state 64 F)fuel prices :@Ydk F prices ->forall p tail a b,
fine_prefix fuel prices p=(Some a,tail) ->Ycj root start tail b ->Ycj root start p(a+b).
Proof.
intro Env;induction fuel as[|d IH];intros p tail a b Q Right.
- injection Q as <- <-;exact Right.
- destruct p;try(injection Q as <- <-;exact Right).
cbn[fine_prefix]in Q;destruct(fine_prefix d prices p2)as[[n|]q]eqn:T;
destruct(YdL prices p1)as[v|]eqn:V;try discriminate Q;injection Q as <- <-.
change(Ycj root start(Seq p1 p2) (1+(v+n)+b)).
replace(1+(v+n)+b)with(1+(v+(n+b)))by lia;intros s r t k Reach M;apply Ys3.
+ intros o u h;exact(Ye7 _ Env _ _ V s o u h M).
+ intros mid E o u h;exact(IH _ _ _ _ T Right mid o u h(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ E)) (YP _ _ _ _ E M)).
Qed.
Lemma Ybi8 {F} root(s:state 64 F)p t:reached root s p t ->sh_memaddrs t=sh_memaddrs s.
Proof.
intros R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E)as(_ & Sh & _);exact Sh end.
Qed.
Definition main_marks(p:prog 64):option N:=match p with
| panLang.Call(Some(_,Some _))_ _=>Some caught_decode_price
| panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "memzero")then YbgO p else None
| DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result")then Some YbzO else None
| _=>None end.
Definition main_clear_price:=YI Ybpf+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks Ybg5=
[(Ybpf,main_clear_price);(Ygc,caught_decode_price);(YdbO,YbzO)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=
if bool_decide(f=strlit "htr_new_payload_request")then Some hash else
if bool_decide(f=strlit "verify_stateless_new_payload")then Some verify else YaZ Yavt f.
Definition main_tail_quote hash verify:=region_quote main_marks(fun _ _=>None) (main_callees hash verify)Ybg5.
Definition main_tail_fixed:=14554481074157155015782.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change(Some(2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+YbzO))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change caught_decode_price with 14554481074157155013896;change YbzO with 1317.
unfold main_tail_fixed;lia.
Qed.
Definition YdFw h v:=Yblk+(main_tail_fixed+h+v).
Local Opaque YaZ Yavt main_marks caught_decode_price Yblk mapped_host_price.
Theorem YjBn {F} root(start:state 64 F)hash verify:
sh_memaddrs start=sharedDomain ->
Ycj root start(Yh guestFn_htr_new_payload_request)hash ->
Ycj root start(Yh guestFn_verify_stateless_new_payload)verify ->
Ycj root start(Yh guestFn_main) (YdFw hash verify).
Proof.
intros Shared Hash Verify;unfold YdFw;apply(reached_prefix_sound root start 14 _ Ybq6 _ _ _ _ checked_startup_prefix).
apply(Yabo main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+ apply bool_decide_spec in H;subst f;injection Q as <-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact Hash.
+ destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
* apply bool_decide_spec in V;subst f;injection Q as <-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact Verify.
* apply Yfu;exact(Ybq6 _ _ _ _ _ D Q).
- apply Y3M;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as <- <-.
+ apply Yfu;intros s r t k M;exact(Ycig s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+ intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Ybi8 _ _ _ _ Reach)Shared)r t k).
+ apply Yfu,Yfb5.
- apply YeLn.
- exact(main_tail_affine hash verify).
Qed.
End QBz.
