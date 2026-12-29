From Candidate Require Import ProofBatch0013 ProofBatch0004 ProofBatch0010 ProofBatch0006 ProofBatch0000 ProofBatch0009 ProofBatch0003 ProofBatch0005 ProofBatch0002 ProofBatch0007 ProofBatch0001 ProofBatch0012 ProofBatch0011 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.coretypes Require option.

Module QQY.
Import Base Classical.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qa3G QbK QHD QbW QbS QcV QoW Qqt Q7k Qc2 QQ QN QT Qbm QaE Qat QU.
Open Scope N_scope.
Definition Yagy:Yox:=FEMPTY|+ (strlit "htab_find_leaf",167189148973).
Lemma Yagz {F}:@Yds F(YaX Yagy).
Proof.
assert(D:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
assert(Empty:@Yds F(YaX FEMPTY))by(intros f args p sh k Fn Q;apply(@YaK2 F f args p sh k Fn);unfold YaX in Q;rewrite FLOOKUP_EMPTY in Q;exact Q).
exact(@YmM F _ _ _ _ _ _ Empty D(YaJy _ _ _(f_equal(fun t=>fst(fst t))checked_access_prices)YaYK)).
Qed.
Definition Yah0:=List.map strlit[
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
Definition Yah1(m:Yox)f:=
if bool_decide(f=strlit "htab_set")then
match normal_quote_using Yaew(YaX m) (Yh guestFn_htab_set)with
|Some n=>m|+ (f,n)|None=>Yua m f end
else Yua m f.
Lemma Yah2 {F} m f: @Yds F(YaX m) ->
@Yds F(YaX(Yah1 m f)).
Proof.
intro S;unfold Yah1;destruct(bool_decide _)eqn:Is;[|exact(YI6 m f S)].
apply bool_decide_spec in Is;subst f.
destruct(normal_quote_using _ _ _)as[n|]eqn:Q;[|apply YI6,S].
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
exact(YmM m _ _ _ _ _ S D(YBe _ _ S _ _ Yaex Q)).
Qed.
Definition access_leaf_table:=List.fold_left Yah1 Yah0 Yagy.
Lemma Yah3 {F}:@Yds F(YaX access_leaf_table).
Proof. exact(Yoz Yah1(fun t=>@Yds F(YaX t)) (@Yah2 F)Yah0 Yagy(@Yagz F)). Qed.












Import Qgw Qak.
End QQY.

Module QEL.
Import Base.
Import string.
Import mlstring.
Import Ast.
Import QEG QcV QbS QQY QT.
Open Scope N_scope.




Import Qx0.
Import GasLimit.
Definition Yah4:=4971464577897956904325267353802505861107632379721827322409092.












 
End QEL.

Module QhY.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0.
Lemma Yah5:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YwW {F} (s t:state 64 F)ev ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
w2n ev+260<=dimword 64 ->
evaluate(Yh guestFn_to_address_masked,s)=(Some(panSem.Return ret),t) ->
YN0 s t(w2n ev+240)20.
Proof.
intros Code Ev Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Base&Body& ->).
change(eval s(Yfn(strlit "ev")240)=Some v)in Base.
rewrite(Ydx _ _ ev 240 Ev)in Base;injection Base as<-.
set(a:=(ev+n2w 240)%w)in*;set(entry:=set_var(strlit "a")(ValWord a)s)in*.
assert(A:w2n a=w2n ev+240)by(unfold a;apply Yq;lia).
assert(Aa:Ya entry(strlit "a")a)by apply YaS.
destruct(YaeV _ _ entry fin(Var Local(strlit "a"))_ _ _ a(w2n ev+240)20 YaeX Code Aa
(fun u z rv _ Pu B=>st_be32_writes u z a rv(w2n ev+240)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Body)
as(u&Lu&Cu&W&T).
assert(Au:Ya u(strlit "a")a)by(unfold Ya;rewrite Lu;exact Aa).
assert(O4:w2n(a+n2w 4)%w=w2n a+4)by(apply Yq;lia).
destruct(YaeV _ _ u fin _ _ _ _ _(w2n ev+240)20 Yah5 Cu(YaeQ u _ 4 a Au)
(fun v z rv C Pv B=>st_be64_writes v z _ rv(w2n ev+240)20 C Pv ltac:(lia)ltac:(lia)ltac:(lia)B)T)
as(v&Lv&Cv&V&T').
assert(Av:Ya v(strlit "a")a)by(unfold Ya;rewrite Lv;exact Au).
assert(O12:w2n(a+n2w 12)%w=w2n a+12)by(apply Yq;lia).
destruct(YaeV _ _ v fin _ _ _ _ _(w2n ev+240)20 Yah5 Cv(YaeQ v _ 12 a Av)
(fun w z rv C Pw B=>st_be64_writes w z _ rv(w2n ev+240)20 C Pw ltac:(lia)ltac:(lia)ltac:(lia)B)T')
as(w&_&_&Z&End).
exact(YaeW _ _ _ _ _ W(YaeW _ _ _ _ _ V(YaeW _ _ _ _ _ Z(YaeS _ _ _ _ _ _ End)))).
Qed.




Local Opaque QQY.access_leaf_table QcV.YaX balance_tail QbS.YdJ Yah4.
End QhY.

Module QaJ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Definition Yaq:exp 64:=LoadByte(Op Add[Yba(strlit "ev")48;Var Local(strlit "pc")]).
Definition YvR:prog 64:=Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err")].
Definition YA:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err",YvR))))
(strlit "op_dispatch")[Yaq].




Definition Ya0 {F} (s:state 64 F)op:=set_locals(FEMPTY|+ (strlit "op",ValWord op)) (dec_clock s).
Lemma Yhj {F} (s t:state 64 F)op k:
code s=Yi ->eval s Yaq=Some(ValWord op) ->
evaluate(YA,s)=(None,t) ->source_work YI YA s=Some k ->
let entry:=Ya0 s op in
exists z j,source_work YI dispatcher entry=Some j/\
((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ t=set_locals(locals s)z/\ k=8+j) \/
(exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
let u:=set_var(strlit "err")exn(set_locals(locals s)z)in
evaluate(YvR,u)=(None,t) /\ source_work YI YvR u=Some h/\ k=8+j+h)).
Proof.
intros Code Fetch E W entry.
assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY|+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite Code,Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
rewrite evaluate_eqn in E;cbn[YA evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
rewrite Ybb in W;cbn[YA work_layer]in W;unfold Yih in W;
cbn[extra.OPT_MMAP]in W;rewrite Fetch in W.
change(extra.OPT_MMAP(eval s) [])with(@Some(list(panSem.v 64)) [])in E,W.
cbn[option.OPTION_BIND]in E,W.
lazymatch type of E with context[lookup_code _ _ ?vs]=>change vs with[ValWord op]in E end.
lazymatch type of W with context[lookup_code _ _ ?vs]=>change vs with[ValWord op]in W end.
rewrite L in E,W;destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
change(set_locals(FEMPTY|+ (strlit "op",ValWord op)) (dec_clock s))with entry in E,W.
destruct(evaluate(dispatcher,entry))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
all:destruct(YaN YI dispatcher entry)as(j&J);rewrite J in W;exists z,j;split;[exact J|].
- destruct(negb _)in E;[discriminate E|];injection E as<-;left;eexists;split;[reflexivity|split;[reflexivity|]];injection W as<-;change(8+(j+0)=8+j);lia.
- destruct(bool_decide _)eqn:Tag in E,W;[|discriminate E];apply bool_decide_spec in Tag;subst.
destruct(FLOOKUP _ _)in E,W;[|discriminate E];destruct(_&&_)%bool in E,W;[|discriminate E].
lazymatch type of E with evaluate(_,?st)=_=>destruct(YaN YI YvR st)as(h&H)end.
rewrite H in W;injection W as<-;right;eexists _,h;split;[reflexivity|split;[exact E|split;[exact H|]]];change(8+(j+h)=8+j+h);lia.
Qed.
End QaJ.

Module Qwj.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.

Import Qap Qt6 Qc0 QY QhR QZ Qdt.
Theorem Yah6 {F} (s t:state 64 F)ev left spill ret:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Yba(strlit "ev")64)=Some(ValWord left) ->
eval s(Yba(strlit "ev")192)=Some(ValWord spill) ->
evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
memory t(ev+n2w 64)%w=panSem.Word(left+spill)%w/\
memory t(ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals t=globals s/\ Yj t ev 184=Yj s ev 184.
Proof.
intros Ev Left Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(msg&last&_&Body& ->).
set(entry:=set_var(strlit "msg")msg s)in*.
destruct(YcO _ _ _ _ _ _ Body)as(u&Add&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Copy&Tail').
destruct(YcO _ _ _ _ _ _ Tail')as(z&Clear&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
assert(L:eval entry(Yba(strlit "ev")64)=Some(ValWord left))by exact Left.
assert(S:eval entry(Yba(strlit "ev")192)=Some(ValWord spill))by exact Spill.
destruct(YbH _ _ _ _ _ _(Ydx entry _ ev 64 Ev) (YaL7 entry _ _ _ _ L S)Add)as(_&Credit&OtherAdd).
destruct(Ybj _ _ _ _ Add)as(_&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(Ybj _ _ _ _ Copy)as(_&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
destruct(YbH _ _ _ _ _ _(Ydx v _ ev 192 Evv) (eq_refl:eval v(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybj _ _ _ _ Clear)as(_&Gz).
assert(G:globals z=globals s)by(rewrite Gz,Gv,Gu;reflexivity).
pose proof(YaXM _ _ _ _ _(Ydx u _ ev 72 Eu)Copy)as OtherCopy.
change(memory z(ev+n2w 64)%w=panSem.Word(left+spill)%w/\ memory z(ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals z=globals s/\ memory z(ev+n2w 184)%w=memory s(ev+n2w 184)%w).
split;[rewrite Other,OtherCopy by frame_offsets;exact Credit|].
split;[exact Zero|split;[exact G|rewrite Other,OtherCopy,OtherAdd by frame_offsets;reflexivity]].
Qed.

Theorem Yah7 {F} (s t:state 64 F)ev spent left err ret:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "err")err ->
eval s(Yba(strlit "ev")184)=Some(ValWord spent) ->
eval s(Yba(strlit "ev")64)=Some(ValWord left) ->
evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
memory t(ev+n2w 64)%w=panSem.Word(n2w 0) /\
memory t(ev+n2w 184)%w=panSem.Word(spent+left)%w/\
memory t(ev+n2w 160)%w=panSem.Word err/\ globals t=globals s.
Proof.
intros Ev Err Spent Left Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Burn&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Clear&Tail').
destruct(YcO _ _ _ _ _ _ Tail')as(z&Flag&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
pose proof(Ydx s _ ev 184 Ev)as A.
destruct(YbH _ _ _ _ _ _ A(YaL7 s _ _ _ _ Spent Left)Burn)as(_&Charged&_).
destruct(Ybj _ _ _ _ Burn)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbH _ _ _ _ _ _(Ydx u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybj _ _ _ _ Clear)as(Lv&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbH _ _ _ _ _ _(Ydx v _ ev 160 Evv)Er Flag)as(_&Error&Rest).
destruct(Ybj _ _ _ _ Flag)as(_&Gz).
change(memory z(ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z(ev+n2w 184)%w=panSem.Word(spent+left)%w/\ memory z(ev+n2w 160)%w=panSem.Word err/\ globals z=globals s).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|split;[exact Error|rewrite Gz,Gv,Gu;reflexivity]]].
Qed.

Definition Yah8 {F} (s:state 64 F)ev balance spent:=
Yj s ev 64=panSem.Word balance/\ Yj s ev 184=panSem.Word spent.
Lemma Yah9 {F} (s t:state 64 F)ev balance spent addr value ptr w:
eval s addr=Some(ValWord ptr) ->eval s value=Some(ValWord w) ->
(ev+n2w 64)%w<>ptr -> (ev+n2w 184)%w<>ptr ->
Yah8 s ev balance spent ->evaluate(Store addr value,s)=(None,t) ->
Yah8 t ev balance spent/\ globals t=globals s.
Proof.
intros A V D1 D2[L B]E.
destruct(YbH _ _ _ _ _ _ A V E)as(_&_&Other).
unfold Yah8,Yj in*;rewrite !Other by assumption.
split;[auto|exact(proj2(Ybj _ _ _ _ E))].
Qed.
Definition YahA:prog 64:=Seq(Store(Yfn(strlit "cur_cont")32) (panLang.Const(n2w 1)))
(panLang.Return(panLang.Const(n2w 0))).
Lemma YahB {F} (s t:state 64 F)ev rec balance spent ret:
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
(ev+n2w 64)%w<>(rec+n2w 32)%w -> (ev+n2w 184)%w<>(rec+n2w 32)%w ->
Yah8 s ev balance spent ->evaluate(YahA,s)=(Some(panSem.Return ret),t) ->
Yah8 t ev balance spent.
Proof.
intros Rec D1 D2 Slots E;destruct(YcO _ _ _ _ _ _ E)as(u&Mark&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
exact(proj1(Yah9 s u ev balance spent _(panLang.Const(n2w 1))_(n2w 1) (Ydx _ _ _ _ Rec)eq_refl D1 D2 Slots Mark)).
Qed.
Lemma YahC {F} (s:state 64 F)a b c:
evaluate(Seq(Seq a b)c,s)=evaluate(Seq a(Seq b c),s).
Proof.
rewrite !(evaluate_eqn(Seq _ _)s);cbn[evaluate_body];rewrite !fix_clock_evaluate.
rewrite(evaluate_eqn(Seq a b));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[v|]u];[reflexivity|].
rewrite(evaluate_eqn(Seq b c));cbn[evaluate_body];rewrite fix_clock_evaluate;reflexivity.
Qed.
Definition YahD {F} (s:state 64 F)ev err left spill spent:=
if bool_decide(err=n2w 1:>word 64)
then Yah8 s ev(left+spill)%w spent
else Yah8 s ev(n2w 0) (spent+(left+spill))%w.
Theorem YahE {F} (s t:state 64 F)ev rec empty err left spill spent ret:
code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->
Ya s(strlit "err")err ->eval s(Ygk 64)=Some(ValWord left) ->
eval s(Ygk 192)=Some(ValWord spill) ->Yj s ev 184=panSem.Word spent ->
memaddrs s(ev+n2w 64)%w ->memaddrs s(ev+n2w 184)%w ->
evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
YahD t ev err left spill spent.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &Look&Refill&Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yah6(set_locals(FEMPTY|++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit&_&G&Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yj v ev 184=Yj s ev 184)in Same.
assert(Reg:Yah8 v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/i=184 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
unfold YahD;destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qap.Ymh write eq_refl _ _ _ Store). }
destruct(Yah9 v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(Ydx _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots&Gz).
apply(YahB z t ev rec _ _ ret);[rewrite Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Slots|exact Body].
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch YahA,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite YahC in Run.
destruct(Yql _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv' &z&A&L&Halt&Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as<-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(Yah7 entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero&Charged&_&Gz).
+apply(YeI _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+apply(YeI _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+exact Halt.
+lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite YahC in Clean.
destruct(YcO _ _ _ _ _ _ Clean)as(x&Put&Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(Yah9 w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(Ydx _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx&Gx).
destruct(YcO _ _ _ _ _ _ Tail)as(y&Put2&End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(Yah9 x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (Ydx _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy&Gy).
eapply(YahB y t ev rec);[rewrite Gy,Gx,Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Sy|exact End].
Qed.

 
End Qwj.

Module Qdh.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK.
Definition YRL {F} (s:state 64 F):=eval s(Yba(strlit "cur_cont")32)=Some(ValWord(n2w 1)).
Lemma YKW {F} (s:state 64 F)e p w:eval s e=Some(ValWord p) ->
memaddrs s p ->memory s p=panSem.Word w ->eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros A D M;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
Lemma YahF {F} (s t:state 64 F)ret:
evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->YRL t.
Proof.
intros E;cbv[Yh guestFn_frame_exception body]in E.
do 2(lazymatch type of E with evaluate(Seq ?a _,_)=_=>
destruct(Ydq _ _ _ _ _(fun st en v H=>Yio a eq_refl st en _ H)E)as(? &_&Tail);clear E;rename Tail into E end).
destruct(YcO _ _ _ _ _ _ E)as(u&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _<-.
lazymatch type of Write with evaluate(_,?st)=_=>rename st into z end.
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Write as Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval extra.OPT_MMAP]in Check.
destruct(FLOOKUP _ _)as[[[rec]| | ]|]eqn:R;try discriminate Check;try(eexists;reflexivity). }
destruct Rec as(rec&R).
destruct(YbH z u(Yfn(strlit "cur_cont")32) (Const(n2w 1))_(n2w 1) (Ydx _ _ _ _ R)eq_refl Write)as(D&Cell&_).
destruct(Ybj _ _ _ _ Write)as(_&G).
assert(R':FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite G;exact R).
assert(Du:memaddrs u(rec+n2w 32)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Write));exact D).
exact(YKW u _ _ _(Ydx u _ rec 32 R')Du Cell).
Qed.
Lemma YahG {F} (s t:state 64 F):
code s=Yi ->evaluate(YvR,s)=(None,t) ->YRL t.
Proof.
intros Code E;destruct(YaN YI YvR s)as(k&W).
destruct(YCu _ _ _ _ _ E W)as(vs&b&ls&sh&rv&z&j&_&L&Call&_& -> &_).
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
unfold YRL;exact(YahF _ _ _ Call).
Qed.

Definition YfU:prog 64:=
match Yh guestFn_run_frames with Dec _ _ _(Seq(While _(Dec _ _ _(Seq p _)))_) =>p|_=>panLang.Skip end.
Lemma YahH {F} (s t:state 64 F)k:
YRL s ->evaluate(YfU,s)=(None,t) ->source_work YI YfU s=Some k ->
t=set_var(strlit "done")(ValWord(n2w 1))s/\ k=9.
Proof.
intros St E W;cbv[YfU Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(On:eval s g=Some(ValWord(n2w 1)))by
(change(eval s(Cmp NotEqual(Yba(strlit "cur_cont")32) (Const(n2w 0)))=Some(ValWord(n2w 1)));
unfold YRL in St;cbn[eval]in*;rewrite St;reflexivity);rewrite On in E,W end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;try discriminate E;injection E as<-.
split;[reflexivity|injection W as<-;reflexivity].
Qed.
End Qdh.

Module Qb4.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL.
Definition YahI:prog 64:=Assign Local(strlit "done")(Const(n2w 1)).
Lemma YahJ {F} (s t:state 64 F)g p k:
evaluate(If g YahI p,s)=(None,t) ->
source_work YI(If g YahI p)s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1))s/\ k=1+operand_steps g+2) \/
(exists j,evaluate(p,s)=(None,t) /\ source_work YI p s=Some j/\ k=1+operand_steps g+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E,W.
- destruct(YcX _ _ _ _ E)as(v& [= <-] & ->);left;split;[reflexivity|].
injection W as<-;change(1+operand_steps g+(2+0)=1+operand_steps g+2);lia.
- destruct(YaN YI p s)as(j&J);rewrite<-Ybb,J in W.
right;exists j;split;[exact E|split;[exact J|injection W as<-;reflexivity]].
Qed.

Lemma YahK {F} (s t:state 64 F)key sh e p k:
evaluate(Dec key sh e p,s)=(None,t) ->source_work YI(Dec key sh e p)s=Some k ->
exists v u j,eval s e=Some v/\ evaluate(p,set_var key v s)=(None,u) /\
source_work YI p(set_var key v s)=Some j/\ t=YcQ s u key/\ k=1+operand_steps e+j.
Proof.
intros E W;destruct(YdU _ _ _ _ _ _ E)as(v&u&V&Run& ->).
rewrite Ybb in W;cbn[work_layer]in W;rewrite V in W.
assert(Shape:bool_decide(sh=shape_of v)=true).
{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(bool_decide _);[reflexivity|discriminate E]. }
rewrite Shape,<-Ybb in W;destruct(YaN YI p(set_var key v s))as(j&J).
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in W;rewrite J in W.
exists v,u,j;repeat split;assumption|| (injection W as<-;reflexivity).
Qed.
Definition Ybm {F} (s:state 64 F)pc:=set_var(strlit "err")(ValWord(n2w 0))(set_var(strlit "pc")pc s).
Theorem YahL {F} (s t:state 64 F)k:
evaluate(YfU,s)=(None,t) ->source_work YI YfU s=Some k ->
(Ya t(strlit "done")(n2w 1) /\ Yl t=Yl s/\ (k=9 \/k=16 \/k=28)) \/
(exists pc u j,eval s(Yba(strlit "ev")0)=Some pc/\
evaluate(YA,Ybm s pc)=(None,u) /\
source_work YI YA(Ybm s pc)=Some j/\
t=YcQ s(YcQ(set_var(strlit "pc")pc s)u(strlit "err")) (strlit "pc") /\ k=28+j).
Proof.
intros E W.
destruct(YahJ _ _ _ _ _ E W)as[(-> & ->)|(j&Next&J& ->)].
{ left;split;[apply YaS|split;[reflexivity|left;reflexivity]]. }
destruct(YahJ _ _ _ _ _ Next J)as[(-> & ->)|(h&More&H& ->)].
{ left;split;[apply YaS|split;[reflexivity|right;left;reflexivity]]. }
destruct(YahK _ _ _ _ _ _ _ More H)as(pc&z&g&Pc&Select&G& -> & ->).
destruct(YahJ _ _ _ _ _ Select G)as[(-> & ->)|(a&Execute&A& ->)].
{ left;split;[|split;[reflexivity|right;right;reflexivity]].
unfold Ya,YcQ;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(YahK _ _ _ _ _ _ _ Execute A)as(v&u&n& [= <-] &Call&N& -> & ->).
right;exists pc,u,n;repeat split;assumption|| (change(7+(7+(5+(7+(2+n))))=28+n);lia).
Qed.
End Qb4.

Module Qa3U.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.
Definition YahM:prog 64:=Call(Some(None,None))(strlit "op_balance") [].
Definition YahN:=Seq YahM(panLang.Return(Const(n2w 0))).
Lemma YahO:Ygc(n2w 49)dispatcher=Some(33,Some YahN).
Proof. vm_compute;reflexivity. Qed.
End Qa3U.

Module Qx4.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qa3U QD1 QQY QcV.





Lemma YahP:YaEF YI 3 YvR=Some 95.
Proof. vm_compute;reflexivity. Qed.
End Qx4.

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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
Definition YV:=match Yh guestFn_run_frames with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition Ybv:=match YV with Dec _ _ _(Seq _ p)=>p|_=>panLang.Skip end.
Definition Ya5 {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))s.
Lemma YahQ {F} (s t:state 64 F)p q k:
evaluate(Seq p q,s)=(None,t) ->source_work YI(Seq p q)s=Some k ->
exists u j h,evaluate(p,s)=(None,u) /\ source_work YI p s=Some j/\
evaluate(q,u)=(None,t) /\ source_work YI q u=Some h/\ k=1+j+h.
Proof.
intros E W;destruct(Ya4 _ _ _ _ E)as(u&P&Q).
rewrite Ybb in W;cbn[work_layer]in W;rewrite P,<-!Ybb in W.
destruct(YaN YI p s)as(j&J),(YaN YI q u)as(h&H).
rewrite J,H in W;injection W as<-;exists u,j,h;repeat split;assumption|| (change(1+(j+h)=1+j+h);lia).
Qed.
Lemma YahR {F} (s t:state 64 F)k:
Ya s(strlit "done")(n2w 0) ->evaluate(Ybv,s)=(None,t) ->
source_work YI Ybv s=Some k ->t=s/\ k=5.
Proof.
intros D E W;cbv[Ybv YV Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 0)))by
(cbn[eval];rewrite D;reflexivity);rewrite Off in E,W end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|injection W as<-;reflexivity].
Qed.
Lemma YRK {F} (s t:state 64 F):
evaluate(YA,s)=(None,t) ->
exists b:word 8,eval s Yaq=Some(ValWord(w2w b)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[YA evaluate_body extra.OPT_MMAP]in E.
destruct(eval s Yaq)as[v|]eqn:V;[|discriminate E].
assert(ByteVal:forall a,eval s(LoadByte a)=Some v ->exists b:word 8,v=ValWord(w2w b)).
{ intro a;cbn[eval];destruct(eval s a)as[[[p]| | ]|];try discriminate;destruct(mem_load_byte _ _ _ _)as[b|];try discriminate;intros[= <-];eexists;reflexivity. }
destruct(ByteVal _ V)as(b& ->);exists b;reflexivity.
Qed.
Lemma YahS {F} (s t:state 64 F)k:
code s=Yi ->evaluate(YA,s)=(None,t) ->source_work YI YA s=Some k ->
FLOOKUP(locals t)(strlit "done")=FLOOKUP(locals s)(strlit "done").
Proof.
intros C E W;destruct(YRK s t E)as(b&B).
destruct(Yhj _ _ _ _ C B E W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- reflexivity.
- destruct(YCu _ _ _ _ _ Handler H)as(vs&pc&ls&sh&rv&fin&n&_&_&_&_& -> &_).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YnJ {F} (s t:state 64 F)k:
code s=Yi ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->
((exists mid u j,evaluate(YfU,Ya5 s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yl mid=Yl s/\
evaluate(Ybv,mid)=(None,u) /\ source_work YI Ybv mid=Some j/\
Yl t=Yl u/\ (k=12+j \/k=19+j \/k=31+j)) \/
(exists pc u(b:word 8)j,let entry:=Ybm(Ya5 s)pc in
eval s(Yba(strlit "ev")0)=Some pc/\ eval entry Yaq=Some(ValWord(w2w b)) /\
evaluate(YA,entry)=(None,u) /\ source_work YI YA entry=Some j/\
Yl t=Yl u/\ k=36+j)).
Proof.
intros C E W.
destruct(YahK _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YahQ _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(YahL _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- left;exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(k=2+(1+j+h))in K;lia.
- right;destruct(YRK _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 s)pc)u n C Call N).
unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YahR last fin h Dl Finish H)as(-> & ->).
exists pc,u,byte,n;split;[exact Pc|split;[exact Byte|split;[exact Call|split;[exact N|split;[reflexivity|]]]]].
change(k=2+(1+(28+n)+5))in K;lia.
Qed.
End QaX.

Module Qbe.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0 QaX QfU Qa4.
Definition YahT {F} (p:prog 64):=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBc r.
Fixpoint handler_flow(depth:nat) (p:prog 64):bool:=
if falls_through p then true else
match depth with O=>false|S d=>match p with
|Dec _ _ _ q=>handler_flow d q
|Seq a b|If _ a b=>handler_flow d a&&handler_flow d b
|Call(Some(None,Some(_,(_,handler))))_ _=>handler_flow d handler
|_=>false end end.
Lemma YahU {F} tag key h f args:
@YahT F h -> @YahT F(Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
- destruct(negb _)in E;injection E as<- _;exact I.
- destruct(bool_decide _)in E;[|injection E as<- _;exact I].
destruct(FLOOKUP _ _)in E;[|injection E as<- _;exact I];destruct(_&&_)%bool in E;[exact(IH _ _ _ E)|injection E as<- _;exact I].
Qed.
Lemma YahV {F} depth p:handler_flow depth p=true -> @YahT F p.
Proof.
revert p;induction depth as[|d IH];intros p H;cbn[handler_flow]in H;destruct(falls_through p)eqn:Flow;try discriminate H;try exact(Yio p Flow).
destruct p;try discriminate H.
- intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IH _ H _ _ _ R).
- apply Bool.andb_true_iff in H as(A&B);intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[res|]u]eqn:R;[injection E as<- _;exact(IH _ A _ _ _ R)|exact(IH _ B _ _ _ E)].
- apply Bool.andb_true_iff in H as(A&B);intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _)in E;[exact(IH _ A _ _ _ E)|exact(IH _ B _ _ _ E)].
- destruct o as[[[dst|] [[tag[key h]]|]]|];try discriminate H;apply YahU;exact(IH _ H).
Qed.
Lemma Y9p {F}:@YahT F YV.
Proof. apply(YahV 16);vm_compute;reflexivity. Qed.

Definition Yar:exp 64:=Cmp NotEqual(Var Local(strlit "go")) (Const(n2w 0)).
Definition Yca:prog 64:=While Yar YV.
Inductive frame_trace {F}:state 64 F ->state 64 F ->N ->Prop:=
|frames_finished s:eval s Yar=Some(ValWord(n2w 0)) ->frame_trace s s 4
|frames_stepped s u t j rest:Yao Yar s=true ->
evaluate(YV,dec_clock s)=(None,u) ->source_work YI YV(dec_clock s)=Some j ->
frame_trace u t rest ->frame_trace s t(4+(j+rest)).
Lemma YahW {F} (s t:state 64 F)r k:
evaluate(Yca,s)=(r,t) ->source_work YI Yca s=Some k ->
YaBc r/\ (r=None ->frame_trace s t k).
Proof.
remember(clock s)as fuel eqn:Rank;revert s t r k Rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s t r k ->E W.
unfold Yca in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
destruct(eval s Yar)as[[[w]| | ]|]eqn:Guard;try solve[injection E as<- <-;split;[exact I|discriminate]].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W.
- apply bool_decide_spec in Z;subst w;injection E as<- <-;injection W as<-;split;[exact I|intros _;apply frames_finished;exact Guard].
- destruct(clock s=?0)eqn:Clock;[injection E as<- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct(evaluate(YV,dec_clock s))as[[v|]u]eqn:Run.
{ pose proof(Y9p _ _ _ Run)as Exit;destruct v;try contradiction;injection E as<- <-;split;try exact I;discriminate. }
cbn[negb andb Yli]in W;rewrite<-Ybb in W.
destruct(YaN YI YV(dec_clock s))as(j&J).
destruct(YaN YI Yca u)as(rest&H).
fold Yca in W;rewrite J,H in W;injection W as<-.
pose proof(evaluate_clock _ _ _ _ Run)as Less;cbn[clock dec_clock set_clock]in Less;apply N.eqb_neq in Clock.
destruct(IH(clock u)ltac:(lia)u t r rest eq_refl E H)as(Exit&Rec);split;[exact Exit|intro NoneR].
apply(frames_stepped s u t j rest);[unfold Yao;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact J|exact(Rec NoneR)].
Qed.

Import Quy.
Theorem YahX {F} (s t:state 64 F)rv k:
evaluate(Yh guestFn_run_frames,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_run_frames)s=Some k ->
exists fin j,frame_trace(set_var(strlit "go")(ValWord(n2w 1))s)fin j/\ Yl t=Yl fin/\ k=5+j.
Proof.
intros E W.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u& [= <-] &Body& ->).
destruct(YaaJ _ _ _ _ _ _ _ _ E W)as(v&u' &n& [= <-] &Body' &N&K).
rewrite Body in Body';injection Body' as<-.
assert(NoReturn:forall(a b:state 64 F)x,evaluate(Yca,a)<>(Some(panSem.Return x),b)).
{ intros a b x R;destruct(YaN YI Yca a)as(g&G);exact(proj1(YahW a b _ g R G)). }
destruct(YaaS _ _ _ _ _ _ NoReturn Body N)as(fin&j&h&Loop&J&End&H& ->).
exists fin,j;split;[exact(proj2(YahW _ _ _ j Loop J)eq_refl)|].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _<-.
split;[reflexivity|rewrite Ybb in H;injection H as<-;change(k=2+(1+(j+2)))in K;lia].
Qed.
 
End Qbe.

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
Import QaN Qc5 Qam Qat QaE Qag Qc7 QN QU QT QJ Qaa Qa4.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YiK:=Yh guestFn_execute_block.
Definition tx_guard:exp 64:=Cmp Less(loc "i") (loc "ntx").
Definition YJH:prog 64:=Call(Some(None,None))(strlit "process_transaction")[loc "tx";loc "i"].
Definition YahY:prog 64:=Assign Local(strlit "i") (increment(strlit "i")(n2w 1)).
Definition scaled_index:exp 64:=Panop Mul[loc "i";Const(n2w 16)].
Definition decode_args:list(exp 64):=[panLang.Load One(Op Add[loc "ptxs";scaled_index]);
panLang.Load One(Op Add[loc "ptxs";scaled_index;Const(n2w 8)])].
Definition YahZ:=Seq Skip(Seq YJH(Seq Skip YahY)).
Definition Ydv:=DecCall(strlit "tx")One(strlit "decode_transaction")decode_args YahZ.
Definition Yek:=While tx_guard Ydv.
Definition Yfp:=match declaration_named(strlit "ptxs")YiK with
|Some(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>Skip end.
Definition Yaha(p:prog 64):=match p with
|Seq(While _(DecCall _ _ f _ _))_=>bool_decide(f=strlit "decode_transaction") |_=>false end.



Lemma Yahb {F} (s t:state 64 F)k:
code s=Yi ->evaluate(YJH,s)=(None,t) ->
source_work YI YJH s=Some k ->
exists(entry z:state 64 F)ret j,evaluate(Yal,entry)=(Some(panSem.Return ret),z) /\
memaddrs entry=memaddrs s/\ Yy entry=Yy s/\ Yy t=Yy z/\
code entry=Yi/\ source_work YI Yal entry=Some j/\ reached YJH s Yal entry/\ k=3+j.
Proof.
intros C E W;unfold YJH in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yal,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yal,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(YaN YI Yal entry)as(j&J);rewrite J in W.
destruct(negb _)in E;[discriminate E|];injection E as<-.
assert(Enter:entry_call s(strlit "process_transaction") [loc "tx";loc "i"]Yal ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
assert(R:reached YJH s Yal entry)by(eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Enter)]).
exists entry,z,v,j;split;[exact B|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact C|];split;[exact J|];split;[exact R|];injection W as<-;change(3+(j+0)=3+j);lia.
Qed.

Lemma Yahc {F} (s t:state 64 F)k:
code s=Yi ->evaluate(YahZ,s)=(None,t) ->
source_work YI YahZ s=Some k ->
exists(entry z:state 64 F)ret j,evaluate(Yal,entry)=(Some(panSem.Return ret),z) /\
memaddrs entry=memaddrs s/\ Yy entry=Yy s/\ Yy t=Yy z/\
code entry=Yi/\ source_work YI Yal entry=Some j/\ reached YahZ s Yal entry/\ k=12+j.
Proof.
intros C E W;unfold YahZ in E,W.
assert(Sk:forall u:state 64 F,evaluate(Skip,u)=(None,u))by(intro u;rewrite evaluate_eqn;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W;rewrite Sk in W.
destruct(evaluate(YJH,s))as[[r|]u]eqn:Call;[discriminate E|].
rewrite Sk in W;rewrite<-Ybb in W.
destruct(YaN YI YJH s)as(j&J);rewrite J in W.
destruct(Yahb _ _ _ C Call J)as(entry&z&ret&h&B&EntryDom&InMem&OutMem&Code&H&Rc& ->).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E;cbn[YahY evaluate_body]in E.
destruct(eval u _)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
assert(CallReached:reached YahZ s YJH s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _(Sk s))]|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ CallReached Rc)as EntryReached.
exists entry,z,ret,h;repeat(split;[assumption|]);injection W as<-;change(1+(1+(1+((3+h)+(1+(1+4)))))=12+h);lia.
Qed.

Definition Yahd:=YI Ydv+12.
Theorem Yahe {F} (s t:state 64 F)k:
code s=Yi ->evaluate(Ydv,s)=(None,t) ->
source_work YI Ydv s=Some k ->
exists(decode decode_end entry z:state 64 F)tx ret d j,
evaluate(Yh guestFn_decode_transaction,decode)=(Some(panSem.Return tx),decode_end) /\
source_work YI(Yh guestFn_decode_transaction)decode=Some d/\
memaddrs entry=memaddrs s/\ memaddrs decode=memaddrs s/\ code decode=code s/\ Yy decode=Yy s/\ Yy entry=Yy decode_end/\
Yy t=Yy z/\ evaluate(Yal,entry)=(Some(panSem.Return ret),z) /\ code entry=Yi/\
source_work YI Yal entry=Some j/\ reached Ydv s Yal entry/\ k=Yahd+d+j.
Proof.
intros C E W;unfold Ydv in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(decode:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_decode_transaction,decode))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
lazymatch type of E with context[evaluate(YahZ,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YahZ,cont))as[o u]eqn:T;injection E as -> <-.
destruct(YaN YI(Yh guestFn_decode_transaction)decode)as(d&D);rewrite D in W.
destruct(YaN YI YahZ cont)as(h&H);rewrite H in W.
assert(Cc:code cont=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ B);exact C).
destruct(Yahc _ _ _ Cc T H)as(entry&last&ret&j&Run&EntryDom&InMem&OutMem&Code&J&Rc& ->).
assert(Me:memaddrs entry=memaddrs s)by(rewrite EntryDom;exact(proj1(evaluate_invariants _ _ _ _ B))).
assert(Enter:entry_call s(strlit "decode_transaction")decode_args(Yh guestFn_decode_transaction)ls rt)
by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh,Rt.
assert(Cont:reached Ydv s YahZ cont)by
(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact B|exact Sh|exact Rt]]).
pose proof(Yn _ _ _ _ _ _ Cont Rc)as EntryReached.
exists decode,z,entry,last,v,ret,d,j;repeat(split;[assumption||reflexivity|]);injection W as<-;change(YI Ydv+(d+(12+j))=Yahd+d+j);unfold Yahd;lia.
Qed.

Import Qbe QfU.
Lemma Yahf {F}:@YahT F Ydv.
Proof. apply(YahV 16);vm_compute;reflexivity. Qed.

 
Inductive block_transactions {F}:state 64 F ->state 64 F ->list N ->list N ->Prop:=
|transactions_finished s:eval s tx_guard=Some(ValWord(n2w 0)) ->block_transactions s s[] []
|transactions_stepped(s u t decode dz entry z:state 64 F)tx ret d j decoded processed:
Yao tx_guard s=true ->evaluate(Ydv,dec_clock s)=(None,u) ->
evaluate(Yh guestFn_decode_transaction,decode)=(Some(panSem.Return tx),dz) ->
source_work YI(Yh guestFn_decode_transaction)decode=Some d ->
memaddrs entry=memaddrs s ->memaddrs decode=memaddrs s ->code decode=code s ->Yy decode=Yy s ->Yy entry=Yy dz ->Yy u=Yy z ->
evaluate(Yal,entry)=(Some(panSem.Return ret),z) ->code entry=Yi ->
source_work YI Yal entry=Some j ->
reached Ydv(dec_clock s)Yal entry ->
block_transactions u t decoded processed ->block_transactions s t(d::decoded) (j::processed).

Definition loop_total decoded processed:=
4+(4+Yahd)*N.of_nat(List.length decoded)+fold_right N.add 0 decoded+fold_right N.add 0 processed.
Lemma Yahg {F} (s t:state 64 F)r k:
code s=Yi ->evaluate(Yek,s)=(r,t) ->source_work YI Yek s=Some k ->
YaBc r/\ (r=None ->exists decoded processed,block_transactions s t decoded processed/\ k=loop_total decoded processed).
Proof.
remember(clock s)as fuel eqn:Rank;revert s t r k Rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s t r k ->C E W.
unfold Yek in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
destruct(eval s tx_guard)as[[[w]| | ]|]eqn:Guard;try solve[injection E as<- <-;split;[exact I|discriminate]].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W.
- apply bool_decide_spec in Z;subst w;injection E as<- <-;injection W as<-;split;[exact I|intros _;exists[],[];split;[constructor;exact Guard|reflexivity]].
- destruct(clock s=?0)eqn:Clock;[injection E as<- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct(evaluate(Ydv,dec_clock s))as[[v|]u]eqn:Run.
{ pose proof(Yahf _ _ _ Run)as Exit;destruct v;try contradiction;injection E as<- <-;split;try exact I;discriminate. }
cbn[negb andb Yli]in W;rewrite<-Ybb in W.
destruct(YaN YI Ydv(dec_clock s))as(j&J).
destruct(YaN YI Yek u)as(rest&H).
fold Yek in W;rewrite J,H in W;injection W as<-.
pose proof(evaluate_clock _ _ _ _ Run)as Less;cbn[clock dec_clock set_clock]in Less;apply N.eqb_neq in Clock.
destruct(IH(clock u)ltac:(lia)u t r rest eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)E H)as(Exit&Rec);split;[exact Exit|intro NoneR].
destruct(Yahe(dec_clock s)u j C Run J)as
(decode&dz&entry&z&tx&ret&d&h&D&DW&EntryDom&Dom&DecCode&Begin&Middle&End&Tx&Code&TW&EntryReached& ->).
destruct(Rec NoneR)as(decoded&processed&Tail&Cost).
exists(d::decoded),(h::processed);split.
+econstructor;[unfold Yao;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact D|exact DW|exact EntryDom|exact Dom|exact DecCode|exact Begin|exact Middle|exact End|exact Tx|exact Code|exact TW|exact EntryReached|exact Tail].
+change(4+((Yahd+d+h)+rest)=loop_total(d::decoded) (h::processed));rewrite Cost;unfold loop_total;cbn[List.length fold_right];rewrite Nat2N.inj_succ;nia.
Qed.


Import Qa7 QeX.
End Qb0.

Module Qbi.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qb0 QU QdY Qhm QTv Qit QQ QJ Qa7 Qat QaE.
Open Scope N_scope.
Definition Yahh {F}:state 64 F ->N:=Y05(strlit "ptxs") (strlit "i")16 1.

Lemma Yahi {F} (s u:state 64 F) :
memaddrs s=ordinaryDomain ->evaluate(Ydv,dec_clock s)=(None,u) ->
Yahh u<Yahh s.
Proof.
intros Dom Run.
set(base:=strlit "ptxs");set(key:=strlit "i").
assert(Read:Ya9f Ydv=Some(false,indexed_address base key 16))by reflexivity.
destruct(Ya9g _ _ _ _ _ _ Read Run(or_introl eq_refl))as(v&V).
destruct(Y7y _ _(dec_clock s)_ Dom V)as(w&A&Inside).
destruct(Ya7H _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
pose proof(YhS base Ydv 0 eq_refl(dec_clock s)p P)as B.
pose proof(YhS key Ydv 1 eq_refl(dec_clock s)i I)as J.
rewrite Run,(proj1 WORD_ADD_0)in B;rewrite Run in J.
unfold Yahh,Y05;fold base key.
rewrite(Yus _ _ _ _ _ 16 B J),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A.
apply Ya24;[split;reflexivity||discriminate|exact Inside].
Qed.




Lemma YbD {F} root(s:state 64 F)p t:
reached root s p t ->memaddrs t=memaddrs s.
Proof.
intro R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(proj1(evaluate_invariants _ _ _ _ E))end.
Qed.

Definition Yahj:=(heapEnd-sourceBase+15)/16.
Lemma Yahk {F} (s:state 64 F):Yahh s<=Yahj.
Proof.
unfold Yahh,Y05,Yahj.
destruct(eval s _)as[[[w]| | ]|];try lia.
unfold Ywk;apply N.Div0.div_le_mono;lia.
Qed.
Example transaction_capacity_value:Yahj=1944059871.
Proof. vm_compute;reflexivity. Qed.
End Qbi.

Module Qa3V.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import QoW QcV.
Open Scope N_scope.
Import Qa0V QkJ QbS QN QT.
Import Ast.
Definition Yahl:=Ya9d++map strlit["decode_access_list";"decode_authorizations";"decode_transaction_rlp";"decode_transaction"].
Definition decoder_table:=fold_left Yua Yahl(affine_prices 1).

Import panLang.
Import panSem.
Import QbW Qat QaE QJ QQ Qbi Qb0.
Definition decode_price:=307582133172611052218743750397653797825150868645448723979938973624843983916836140109856866405671066.
Lemma Yahm {F}:@Yds F(YaX decoder_table).
Proof.
unfold decoder_table;generalize(@Y8S F 1);generalize(affine_prices 1).
induction Yahl as[|f fs IH];intros m Env;cbn[fold_left];[exact Env|apply IH,YI6,Env].
Qed.
End Qa3V.

Module QNr.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qa3C Qa3V QbS Qc2 QcV Qqt QN QT Qat QbW.
Open Scope N_scope.
Definition Yahn(m:Yox)f:Yox:=
match FLOOKUP Yi f with Some(_,(body,_))=>
match Yad3(YaX m)body with Some price=>m|+ (f,price)|None=>m end
|None=>m end.
Definition Yaho:=map strlit["decode_access_list";"decode_authorizations";"decode_blob_hashes";"decode_transaction_rlp";"decode_transaction"].
Definition Yahp:=fold_left Yahn Yaho decoder_table.

Lemma Yahq {F} m f: @Yds F(YaX m) ->List.In f Yaho ->
@Yds F(YaX(Yahn m f)).
Proof.
intros Env InF;unfold Yahn.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|exact Env].
destruct(Yad3(YaX m)body)as[n|]eqn:Q;[|exact Env].
apply(YmM m f ps body sh n Env D).
unfold Yaho in InF;cbn[map List.In]in InF.
destruct InF as[<- | [<- | [<- | [<- | [<- | []]]]]].
all:lazymatch type of D with FLOOKUP Yi(strlit ?key)=_=>
let decl:=lazymatch key with
| "decode_access_list"=>constr:(guestFn_decode_access_list)
| "decode_authorizations"=>constr:(guestFn_decode_authorizations)
| "decode_blob_hashes"=>constr:(guestFn_decode_blob_hashes)
| "decode_transaction_rlp"=>constr:(guestFn_decode_transaction_rlp)
| "decode_transaction"=>constr:(guestFn_decode_transaction)end in
assert(Body:body=Yh decl)by
(let project:=constr:(fun row:option(list(mlstring*shape)*(prog 64*shape))=>match row with Some(_, (p,_))=>p|None=>Skip end)in
change(project(Some(ps,(body,sh)))=Yh decl);rewrite<-D;vm_compute;reflexivity);
subst body end.
1-3:eapply Yad5;[exact Env|auto|exact Q].
all:refine(YBe _ _ Env _ _ _ Q);
unfold Yh;cbn[guestFn_decode_transaction_rlp guestFn_decode_transaction panLang.body loop_obligations];
repeat split.
Qed.

Lemma Yahr {A B:Type} (step:A->B->A) (P:A->Prop) (selected:list B) :
(forall a b,P a ->List.In b selected ->P(step a b)) ->
forall xs a,(forall b,List.In b xs ->List.In b selected) ->P a ->P(fold_left step xs a).
Proof.
intros S xs;induction xs as[|x xs IH];intros a Sub H;[exact H|].
cbn[fold_left];apply IH;[intros b Member;apply Sub;right;exact Member|apply S;[exact H|apply Sub;left;reflexivity]].
Qed.


Definition Yahs:=3416181482492218807043679984839084058151677260038763581040568869306845348784890.


Local Opaque Yahp YaX Yahs.


Local Transparent Yahs.
End QNr.

Module QO9.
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
Import Qa1 QU QT Qa01 QbS QeX QtP Qc9 Qat QQ QN Qc2.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qis Qa0i QpD QcV Qmk.
Import panProps.
Import Qa31 QaZ Qaw Qay Qyo QxH Qa00.
Local Opaque evaluate Yi.
Import Qa1h Qa4 QbW Qa0m QaE Qdl Qat Qc7 Qa32 Qa33 QoW QbS.
Definition Yaht:=map strlit["trap_with";"alloc";"ssz_fail";"ssz_split_var_list";
"decode_bytes_list";"ssz_check_offsets";"ssz_fixed_list_count";"decode_payload";"decode_requests";"decode_stateless_input"].
Definition Yahu:=fold_left Yua Yaht FEMPTY.
Import Qa39 QNr.
Definition Yahv {F}:@Yds F(YaX Yahu):=
Yahr Yua(fun m=>@Yds F(YaX m))Yaht
(fun a b H _=>YI6 a b H)Yaht FEMPTY(fun b H=>H)YaK2.
Definition Yahw:=match Yaci with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition decoder_call_price:=14554481074156836243531.
Example decoder_call_quote:YdJ(YaX Yahu)Yahw=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((YI Y7Q+1823)+(YI Yaci+(Yab3+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->
Qc9.YbL s(Yh guestFn_decode_host_input)mapped_host_price.
Proof.
intros M Dom;change(Yh guestFn_decode_host_input)with(Seq Y7Q Yaci).
apply YsB.
- apply YaXD;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
intros r t k;exact(Yaau(set_locals ls(dec_clock s))r t k M).
- intros mid A;pose proof(YQ _ _ _ _ A M)as Mm;destruct(evaluate_invariants _ _ _ _ A)as(_&Sh&_).
unfold Yaci;apply YaKs with(post:=fun _=>True);[exact Mm| |].
+intros ps p ret ls D;rewrite input_blob_decl in D;injection D as<- <- <-;split;[|auto].
exact(Yab4(set_locals ls(dec_clock mid))Mm(eq_trans Sh Dom)).
+intros u ls Mu _ r t k;exact(Ye6 _ Yahv _ _ decoder_call_quote(set_locals ls u)r t k Mu).
Qed.
End QO9.

Module QMG.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Lemma Yahx {F} key sh f args tail a b(s:state 64 F) (post:panSem.v 64 ->state 64 F ->Prop) :
mapped s ->
(forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->
let entry:=set_locals ls(dec_clock s)in Qc9.YbL entry body a/\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) ->post v u) ->
(forall(u:state 64 F)v,mapped u ->post v u ->Qc9.YbL(set_var key v(set_locals(locals s)u))tail b) ->
Qc9.YbL s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
lazymatch entry with set_locals ?ls _=>destruct(call ps body ret ls eq_refl)as[paid returns]end;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaN YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;
pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as<-;lia.
Qed.
Definition Yahy:=YaK6(YaK6 FEMPTY(strlit "st_le32")) (strlit "st_le64").
Lemma Yahz {F}:@Yds F(YaX Yahy).
Proof. repeat apply YaK8;exact YaK2. Qed.
Definition Yai0:=scan_site_quote(YaX Yahy)serializer.
Definition Yai1:=loop_prices YI(Yh guestFn_output_write).
Example output_prices_checked:(Yai0,Yai1)=(Some 531,Some(9,17)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yai2 {F} (s:state 64 F)src len w:
mapped s ->eval s len=Some(ValWord w) ->let site:=discard "output_write" [src;len]in
Qc9.YbL s site(YI site+(9+17*w2n w)).
Proof.
intros M Len site;apply YaXD;intros vs b ls sh Args L.
cbn[OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s src)as[v|];[|discriminate Args];injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(proj1 output_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros r t k E Nt W.
lazymatch type of W with source_work _ _ ?st=Some k=>set(entry:=st)in*end.
pose proof(Ya0R entry w eq_refl)as Clock.
pose proof(YaEC YI _ _ _ entry k(f_equal snd output_prices_checked)W)as Bound.
change(clock entry<=w2n w+clock(snd(evaluate(Yh guestFn_output_write,entry))))in Clock.
nia.
Qed.
Definition Yai3:=discard "output_write" [local_arg "out";increment(strlit "n")(n2w 1)].
Definition Yai4 args st halt a b:=
YI(DecCall(strlit "n")One(strlit "serialize_result")args(Ya1b st halt))+
(531+(1+(a+(1+((YI Yai3+(9+17*44))+b))))).
Lemma Yai5 {F} args st halt a b:
YdJ Yvz st=Some a ->counter_effect(strlit "n")st=Some 0 ->YdJ Yvz halt=Some b ->
@Ycm F YI(DecCall(strlit "n")One(strlit "serialize_result")args(Ya1b st halt))
(Yai4 args st halt a b).
Proof.
intros S Keeps H s r t k M;apply Yahx with(post:=fun v _=>v=ValWord(n2w 43));[exact M| |].
- intros ps p sh ls D;rewrite(proj2 output_code_lookup)in D;injection D as<- <- <-;split.
+intros o u j;exact(YaXL _ Yahz _ _(f_equal fst output_prices_checked) (set_locals ls(dec_clock s))o u j M).
+intros v u;exact(Ya1Y _ _ serializer_result _ u v).
- intros u v Mu ->;unfold Ya1b;apply YsB.
+intros o last j;exact(Ye6 _ Yy5 _ _ S(set_var(strlit "n")(ValWord(n2w 43))(set_locals(locals s)u))o last j Mu).
+intros z R;pose proof(YQ _ _ _ _ R Mu)as Mz.
lazymatch type of R with evaluate(_,?start)=_=>assert(N:Ya start(strlit "n")(n2w 43))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YoX _ _ _ Keeps start _ N)as Preserve end.
rewrite R,(proj1 WORD_ADD_0)in Preserve.
apply YGU;[exact Mz| |exact(@Ye6 F _ Yy5 _ _ H)].
exact(Yai2 z _ _(n2w 44)Mz(Ybd _ _ _(n2w 1)Preserve)).
Qed.
Definition Yai6:=Yai4
[local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]
(fst(fst Ya1a)) (snd Ya1a) (YI(fst(fst Ya1a)))8.
Lemma Yai7 {F}:@Ycm F YI Ya1Z Yai6.
Proof. exact(@Yai5 F[local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)] (fst(fst Ya1a)) (snd Ya1a)5 8 eq_refl eq_refl eq_refl). Qed.
Definition Yai8:=Yai4(fst(fst Ya1d)) (snd(fst Ya1d)) (snd Ya1d) (YI(snd(fst Ya1d)))8.
Lemma Yai9 {F}:@Ycm F YI Ya1c Yai8.
Proof. exact(@Yai5 F(fst(fst Ya1d)) (snd(fst Ya1d)) (snd Ya1d)5 8 eq_refl eq_refl eq_refl). Qed.
End QMG.

Module Qvx.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import QbS QJ.
Section Regions.
Variable marks:prog 64->option N.
Variable loop:exp 64->prog 64->option N.
Variable callee:mlstring->option N.
Fixpoint region_quote(p:prog 64) :=
match marks p with Some n=>Some n|None=>
YjB(YI p) (match p with
|Dec _ _ _ b=>region_quote b
|Seq a b=>Yp7(region_quote a) (region_quote b)
|If _ a b=>YAz N.max(region_quote a) (region_quote b)
|DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>Yp7(callee f) (region_quote b)
|panLang.Call _ f _=>callee f
|While g b=>loop g b
|_=>Some 0 end)end.
Lemma Y5W {F} valid safe
(step:forall p(s:state 64 F)q u,safe p=true ->mapped s ->valid p s ->child_run p s q u ->valid q u):
YaN2 valid callee ->forall p n,region_checks valid marks p ->context_checks valid safe loop p ->
region_quote p=Some n ->YDx valid p n.
Proof. apply(YaN4 valid safe step marks loop callee region_quote);intros[];reflexivity. Qed.
End Regions.
Fixpoint marked_regions(marks:prog 64->option N) (p:prog 64) :list(prog 64*N) :=
match marks p with Some n=>[(p,n)]|None=>match p with
|Seq a b|If _ a b=>marked_regions marks a++marked_regions marks b
|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>marked_regions marks b
|_=>[]end end.
Lemma YUJ {F} (valid:prog 64->state 64 F->Prop)marks:
forall p,(forall q n,In(q,n) (marked_regions marks p) ->YDx valid q n) ->
region_checks valid marks p.
Proof.
fix IH 1;intros p;destruct p;cbn[marked_regions region_checks];destruct(marks _)eqn:M;intros All;
try solve[apply All;left;reflexivity|exact I|apply IH,All|split;apply IH;intros;apply All,in_or_app;auto].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH,All.
Qed.
End Qvx.

Module Qgq.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QoW QNr QBr QOZ Qp1 QeX QpD.
Definition YaiA:=map strlit["mem_init";"trap_with";"alloc";"sha256_init";"keccak_init";"ssz_init";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init";"heap_mark";"heap_release";"evm_init";"st_be32";"bswap64";"st_be64";"addr_from_words";"fork_init"].
Definition YaiB:=fold_left Yua YaiA FEMPTY.
Definition YaiC {F}:@Yds F(YaX YaiB):=
Yahr Yua(fun m=>@Yds F(YaX m))YaiA
(fun a b H _=>YI6 a b H)YaiA FEMPTY(fun b H=>H)YaK2.
Definition YaiD {F} p n:=forall s:state 64 F,mapped s ->sh_memaddrs s=sharedDomain ->Qc9.YbL s p n.
Fixpoint fine_prefix(fuel:nat)prices(p:prog 64):option N*prog 64:=
match fuel,p with S d,Seq a b=>let '(n,tail):=fine_prefix d prices b in
(YjB 1(Yp7(YdJ prices a)n),tail)
|_,_=>(Some 0,p)end.


Definition YaiE:=fine_prefix 14(YaX YaiB) (Yh guestFn_main).
Definition YaiF:=3262348592921021522241898629782.
Example checked_startup_prefix:YaiE=(Some YaiF,Ya1m).
Proof. vm_compute;reflexivity. Qed.
Definition caught_decode_price:=YI Ygn+(mapped_host_price+Yai6).
Lemma caught_decoder_work {F}:@YaiD F Ygn caught_decode_price.
Proof.
intros s M D;apply YaKk;[exact M| |exact Yai7].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)))by(vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _<- _;exact(mapped_host_decoder_work(set_locals ls(dec_clock s))M D).
Qed.
End Qgq.

Module Qa3W.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Fixpoint find_swap(p:prog 64):option(prog 64):=match p with
|Dec k _ _ q=>if bool_decide(k=strlit "t")then Some p else find_swap q
|DecCall _ _ _ _ q|While _ q=>find_swap q
|Seq a b=>match find_swap a with Some s=>Some s|None=>find_swap b end
|_=>None end.
Definition YaiG dst src:prog 64:=Assign Local(strlit dst) (Var Local(strlit src)).
Definition YaiH:=Dec(strlit "t")One(Var Local(strlit "r0"))
(Seq(YaiG "r0" "r1")(Seq(YaiG "r1" "t")(Seq(YaiG "t" "s0")
(Seq(YaiG "s0" "s1")(Seq(YaiG "s1" "tmp")(YaiG "tmp" "t")))))).



Import Qa0 QaZ.
Local Opaque evaluate.
Lemma YaiI {F} dst src w(s t:state 64 F):
Ya s(strlit src)w ->evaluate(YaiG dst src,s)=(None,t) ->
t=set_var(strlit dst)(ValWord w)s.
Proof. intros W E;destruct(YcX _ _ _ _ E)as(v&Read& ->);change(FLOOKUP(locals s)(strlit src)=Some v)in Read;rewrite W in Read;congruence. Qed.
Ltac swap_lookup:=unfold Ya in*;cbn[set_var upd_locals locals set_locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity.
Lemma YaiJ {F} (s t:state 64 F)a b x y temp:
Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "s0")x ->
Ya s(strlit "s1")y ->Ya s(strlit "tmp")temp ->
evaluate(YaiH,s)=(None,t) ->
Ya t(strlit "r0")b/\Ya t(strlit "r1")a/\Ya t(strlit "s0")y/\
Ya t(strlit "s1")temp/\Ya t(strlit "tmp")x/\ memory t=memory s.
Proof.
intros A B X Y Tmp E;destruct(YdU _ _ _ _ _ _ E)as(v&u&V&Steps& ->).
change(FLOOKUP(locals s)(strlit "r0")=Some v)in V;rewrite A in V;injection V as<-.
repeat lazymatch type of Steps with evaluate(Seq(YaiG ?dst ?src) ?tail,?st)=(None,?last)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let Tail:=fresh "Tail" in destruct(Ya4 _ _ _ _ Steps)as(mid&Step&Tail);clear Steps;rename Tail into Steps;
let w:=lazymatch src with "r1"=>constr:(b)|"t"=>constr:(a)|"s0"=>constr:(x)|"s1"=>constr:(y)|"tmp"=>constr:(temp)end in
let L:=fresh in assert(L:Ya st(strlit src)w)by swap_lookup;
rewrite(YaiI dst src w st mid L Step)in Steps;clear Step L end.
lazymatch type of Steps with evaluate(YaiG ?dst ?src,?st)=(None,u)=>
let L:=fresh in assert(L:Ya st(strlit src)x)by swap_lookup;
rewrite(YaiI dst src x st u L Steps)end.
unfold Ya,YcQ;cbn[locals set_locals];repeat split;
rewrite FLOOKUP_pan_res_var_thm;cbn[locals set_var upd_locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition YaiK {F} (s:state 64 F)base:=
match highest_slot s base 13 with Some j=>j+1|None=>0 end.
Lemma YaiL {F} (s:state 64 F)base cutoff:YVv s base cutoff ->YaiK s base<=cutoff.
Proof.
intros High;unfold YaiK;pose proof(YaVK s base 13)as Spec.
destruct(highest_slot s base 13)as[d|];[destruct Spec as(Small&Nonzero&_)|lia].
change(d<13)in Small;destruct(N.lt_ge_cases d cutoff);[lia|];exfalso;apply Nonzero;intros k K;apply High;lia.
Qed.
Lemma YaiM {F} (s:state 64 F)base n:n<13 -> ~YYU s base n ->n<YaiK s base.
Proof.
intros Small NZ;unfold YaiK;pose proof(YaVK s base 13)as Spec.
destruct(highest_slot s base 13)as[d|].
- destruct Spec as(_&_&High);destruct(N.le_gt_cases n d);[lia|];contradiction(NZ(High n ltac:(change(d<n<13);lia))).
- exact(False_rect _(NZ(Spec n Small))).
Qed.
Lemma YaiN {F} (s:state 64 F)base n v:
YYM s base n v ->YaiK s base<=n.
Proof.
intros[(_&Zero)|(d&Smaller&_&_&High)].
- pose proof(YaiL _ _ _ Zero);lia.
- pose proof(YaiL _ _ _ High);lia.
Qed.
Definition YVW {F} (s:state 64 F):=match FLOOKUP(locals s)(strlit "r1")with
|Some(Val(Word b))=>YaiK s b|_=>0 end.
Lemma YaiO {F} (s t:state 64 F)base:memory s=memory t ->YaiK s base=YaiK t base.
Proof.
intro Mem;unfold YaiK;assert(E:forall n,highest_slot s base n=highest_slot t base n).
{ induction n;[reflexivity|];cbn[highest_slot];destruct(decide(YYU s base(N.of_nat n)))as[Es|Ns], (decide(YYU t base(N.of_nat n)))as[Et|Nt];try congruence.
- exfalso;apply Nt;intros k K;specialize(Es k K);unfold Ytr in Es|-*;rewrite<-Mem;exact Es.
- exfalso;apply Ns;intros k K;specialize(Et k K);unfold Ytr in Et|-*;rewrite Mem;exact Et. }
rewrite E;reflexivity.
Qed.
 
End Qa3W.

Module Qa3X.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Qa2b Qa2c Qa2U QcK QaP QTZ Qa0 Qdt Qa3W.
Local Opaque evaluate Yi.
Lemma YaiP {F} (s t:state 64 F)dst shift n ret addr:
code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "s")(n2w shift) ->
Ya s(strlit "db")(n2w n) ->shift+n<13 ->
(forall j,j<13 ->YaUN dst addr j) ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C A S Db Cap Away E.
set(P:=fun(_:N)(u:state 64 F)=>code u=Yi/\ Ya u(strlit "a")dst/\
Ya u(strlit "s")(n2w shift) /\ memory u addr=memory s addr).
assert(Start:P 0(set_var(strlit "i")(ValWord(n2w 0))s)).
{ unfold P,Ya;cbn[set_var upd_locals set_locals locals code];try rewrite !FLOOKUP_UPDATE;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i")(n2w i) ->P i u ->
evaluate(snd YJE,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Le Idx(Cod&Ptr&Sh&Keep)Run;unfold P.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cod)|].
split;[unfold Ya;rewrite(Ybk(strlit "a") (snd YJE)eq_refl _ _ _ Run Logic.I);exact Ptr|].
split;[unfold Ya;rewrite(Ybk(strlit "s") (snd YJE)eq_refl _ _ _ Run Logic.I);exact Sh|].
rewrite<-Keep;exact(YaUP(dec_clock u)v dst shift i Cod Ptr Sh Idx Run addr(Away(shift+i)ltac:(lia))). }
destruct(YaUZ n P s t ret ltac:(lia)Db Start Step E)as(last& (_&_&_&K) &Mem);rewrite Mem;exact K.
Qed.

Import asm.

Import lemmas.
Import extra.
Import Qay Qig.
Definition YaiQ:prog 64:=panLang.Call(Some(None,None))(strlit "fq_poly_submul")
[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");
Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]].
Lemma YaiR {F} (s t:state 64 F)tmp j addr:
code s=Yi ->Ya s(strlit "tmp")tmp ->Ya s(strlit "j")(n2w j) ->j<13 ->
(forall i,i<13 ->YaUN tmp addr i) ->evaluate(YaiQ,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away Run;destruct(YbC _ _ _ _ _ Run Logic.I)
as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tmp,Idx in Args.
destruct(FLOOKUP(locals s)(strlit "s1"))as[s1|],(FLOOKUP(locals s)(strlit "qj"))as[qj|];try discriminate Args;injection Args as<-.
assert(Sub:(n2w 12-n2w j:word 64)%w=n2w(12-j))by(replace 12 with((12-j)+j)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring).
assert(Decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb[One;One;One;One]);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>refine(YaiP entry mid tmp j(12-j)ret addr C eq_refl eq_refl _ ltac:(lia)Away Body)end.
change(Some(@ValWord 64(n2w 12-n2w j)%w)=Some(ValWord(n2w(12-j))));rewrite Sub;reflexivity.
Qed.

Import QfI Qag Qa1b QbW.
Fixpoint find_j_loop(p:prog 64):option(prog 64):=match p with
|While(Cmp asm.Lower(Var Local k)_)b=>if bool_decide(k=strlit "j")then Some p else find_j_loop b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>find_j_loop b
|Seq a b=>match find_j_loop a with Some q=>Some q|None=>find_j_loop b end|_=>None end.
Definition YaiS:=Cmp asm.Equal(Var Local(strlit "qz")) (panLang.Const(n2w 0)):exp 64.
Definition YaiT:=Cmp asm.Lower(Var Local(strlit "j")) (panLang.Const(n2w 13)):exp 64.
Definition YaiU:=panLang.Assign Local(strlit "j") (Op asm.Add[Var Local(strlit "j");panLang.Const(n2w 1)]):prog 64.
Definition update_body:=Dec(strlit "qj")(Comb[One;One;One;One])
(panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "q");Panop Mul[Var Local(strlit "j");panLang.Const(n2w 32)]]))
(DecCall(strlit "qz")One(strlit "u256_is_zero") [Var Local(strlit "qj")]
(Seq(If YaiS YaiQ panLang.Skip)YaiU)).


Lemma YaiV {F} (s t:state 64 F)tmp j addr:
code s=Yi ->Ya s(strlit "tmp")tmp ->Ya s(strlit "j")(n2w j) ->j<13 ->
(forall i,i<13 ->YaUN tmp addr i) ->evaluate(update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away E.
destruct(YdU _ _ _ _ _ _ E)as(val&z&Read&Bind& ->).
destruct(Yhk _ _ _ _ _ _ _ Bind)as(vs&b&ls&rt&zero&mid&last&Args&Look&Test&Tail& ->).
lazymatch type of Test with evaluate(_,?entry)=_=>set(st:=entry)in*end.
change(code(set_var(strlit "qj")val s))with(code s)in Look;rewrite C in Look.
assert(Mid:memory mid=memory s).
{ pose proof(@Yta F 2(strlit "u256_is_zero")eq_refl vs b ls rt Look st mid _ C Test)as P;exact(f_equal fst P). }
lazymatch type of Tail with evaluate(_,?entry)=_=>set(cont:=entry)in*end.
assert(Cc:code cont=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
assert(D:Ya cont(strlit "tmp")tmp/\ Ya cont(strlit "j")(n2w j))by
(unfold cont,Ya;cbn[locals upd_locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as(T&J);destruct(Ya4 _ _ _ _ Tail)as(u&Guard&Inc).
destruct(YcX _ _ _ _ Inc)as(v&_& ->);change(memory u addr=memory s addr);rewrite<-Mid.
change(memory u addr=memory cont addr).
destruct(Yqd _ _ _ _ Guard)as[(w&_&_&Step)| ->];[exact(YaiR _ _ _ _ _ Cc T J Cap Away Step)|reflexivity].
Qed.

Import Qdl Qa2d.
Theorem YaiW {F} (s t:state 64 F)tmp addr:
code s=Yi ->Ya s(strlit "tmp")tmp ->(forall i,i<13 ->YaUN tmp addr i) ->
evaluate(While YaiT update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t Fuel C Tmp Away E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YaiT)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as<-;reflexivity].
assert(NZ:w<>n2w 0)by(intro Z;subst w;discriminate Active).
destruct(lower_true _ _ _ _ G NZ)as(index&upper&Idx& [= <-] &Less).
change(w2n index<13)in Less;pose proof Idx as J;rewrite<-(n2w_w2n index)in J.
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(update_body,dec_clock s))as[[res|]mid]eqn:Step.
{ pose proof(Yio update_body eq_refl _ _ _ Step);destruct res;contradiction||discriminate E. }
assert(Keep:Ya mid(strlit "tmp")tmp)by(unfold Ya;rewrite(Ybk(strlit "tmp")update_body eq_refl _ _ _ Step Logic.I);exact Tmp).
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
rewrite(IH(clock mid)ltac:(lia)mid t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep Away E).
exact(YaiV(dec_clock s)mid tmp(w2n index)addr C Tmp J Less Away Step).
Qed.
Corollary YaiX {F} (s t:state 64 F)tmp base:
code s=Yi ->Ya s(strlit "tmp")tmp ->Yz9 tmp base ->
evaluate(While YaiT update_body,s)=(None,t) ->
forall j k,j<13 ->k<4 ->Ytr t base j k=Ytr s base j k.
Proof.
intros C T Apart Loop j k J K;apply(YaiW _ _ tmp _ C T);[|exact Loop].
intros i I;exact(Apart i j k I J K).
Qed.
End Qa3X.

Module Qa3Y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK QTZ Qa2u Qqt QbS QbW Qat QaE Qc9 QQ QcV QcK Qa2v Qmk QxH Qc7.
Lemma YaiY {F} key: @Ycm F YI(YaVN key)
(YI(YaVN key)+YaPo 13).
Proof.
intros s r t k M E Nt W;unfold YaVN in W,E;rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
cbn[extra.OPT_MMAP eval]in E,W;destruct(FLOOKUP(locals s)key)as[ptr|];[|injection W as<-;change(4<=4+YaPo 13);vm_compute;discriminate||reflexivity].
assert(D:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),D in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W;match type of W with context[if(?a&& ?b)%bool then _ else _]=>destruct(a&&b)%bool end;[|injection W as<-;change(4<=4+YaPo 13);vm_compute;discriminate||reflexivity].
destruct(clock s=?0);[injection W as<-;change(4<=4+YaPo 13);vm_compute;discriminate||reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?body,?st)]=>set(entry:=st)in*;destruct(evaluate(body,entry))as[out u]eqn:B;
destruct(YaN YI body entry)as[h H];rewrite H in W end.
assert(Ok:out<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
assert(Nn:Ya entry(strlit "n") (n2w 13))by reflexivity.
pose proof(YaPp entry(n2w 13)M Nn out u h B Ok H)as Cost.
destruct out as[res|];[destruct res|];injection W as<-;change(YI(YaVN key)+(h+0)<=YI(YaVN key)+YaPo 13).
all:change(h<=YaPo 13)in Cost;lia.
Qed.
Definition YaiZ:=panLang.Store YaVW(Var Local(strlit "cf")).
Definition Yaia:=match division_iteration with Dec _ _ _ bind=>bind|_=>panLang.Skip end.
Definition Yaib:=YI(YaVN(strlit "r0"))+YaPo 13.
End Qa3Y.

Module Qa3Z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK QTZ Qa2u Qqt QbS QbW Qat QaE Qc9 QQ QcV QcK Qa2v Qmk QxH Qc7 Qa3Y Qyo QtP.
Definition Yaic:=option_map(fun mul=>(1+operand_steps YaVU)+(YI Yaia+(mul+
(1+(YI YaiZ+(1+((YI YaVQ+44027)+Yaib))))))) (YaX YCP(strlit "fq_mul")).
Lemma Yaid {F} (s:state 64 F)n price:Yaic=Some price ->n<13 ->
mapped s ->Ya s(strlit "d1") (n2w n) ->Qc9.YbL s division_iteration price.
Proof.
unfold Yaic;destruct(YaX YCP(strlit "fq_mul"))as[mul|]eqn:Mq;[|discriminate];intros[= <-]Cap M D1.
set(rest:=1+(YI YaiZ+(1+((YI YaVQ+44027)+Yaib)))).
refine(YaPd(strlit "top")Yg9 YaVU Yaia s(YI Yaia+(mul+rest))_).
intros v V Shape;set(st:=set_var(strlit "top")v s).
refine(YaPX st(strlit "cf")Yg9(strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")] (Seq YaiZ division_tail)mul rest M _).
intros vs p ls sh Args Look entry.
assert(Decl:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_fq_mul,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code st)with(code s)in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
split;[intros r t k;exact(@YaX6 F _ _ _ _ _ Decl Mq entry r t k M)|].
intros ret u Run;set(mid:=set_var(strlit "cf")ret(set_locals(locals st)u)).
assert(Mu:mapped mid)by exact(YQ _ entry u _ Run M).
apply(YsB mid YaiZ division_tail(YI YaiZ) (1+((YI YaVQ+44027)+Yaib))).
- intros r t k;exact(@Ye6 F Yvz Yy5 YaiZ _ eq_refl mid r t k Mu).
- intros z Store;assert(Mz:mapped z)by exact(YQ _ mid z _ Store Mu).
assert(Dz:Ya z(strlit "d1") (n2w n)).
{ unfold Ya;rewrite(proj1(Ybj _ _ _ _ Store));unfold mid,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact D1. }
apply YGU;[exact Mz|exact(YaXE z n Mz Cap Dz)|exact(@YaiY F(strlit "r0"))].
Qed.
End Qa3Z.

Module Qa3a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK QTZ Qa2u Qqt QbS QbW Qat QaE Qc9 QQ QcV QcK Qa2v Qmk QxH Qc7 Qa3Y Qyo QtP Qa3Z.
Lemma Yaie {F} (s:state 64 F)base a b v:a<=b ->YYM s base a v ->YYM s base b v.
Proof. intros Le[Z|(d&D&E&NZ&H)];[left;exact Z|right;exists d;split;[lia|auto]]. Qed.
Lemma Yaif {F} (s:state 64 F)d n:d<13 ->n<13 ->
Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->
eval s YQf=Some(ValWord(if n<=?d then n2w 1 else n2w 0)).
Proof.
intros D Nn L R;cbn[YQf eval];rewrite L,R;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 d);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N d) (Z.of_N n)),(N.leb_spec n d);lia||reflexivity.
Qed.
Lemma Yaig {F} (s:state 64 F)n:n<13 ->
Ya s(strlit "d0") (n2w 0-n2w 1)%w ->Ya s(strlit "d1") (n2w n) ->
eval s YQf=Some(ValWord(n2w 0)).
Proof.
intros Nn L R;cbn[YQf eval];rewrite L,R;cbn[word_cmp ValWord];rewrite word_lt_Zs.
change(Zs(n2w 0-n2w 1:word 64)%w)with(-1)%Z;unfold Zs;rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(-1) (Z.of_N n));[reflexivity|lia].
Qed.
Theorem Yaih {F} (s t:state 64 F)dst src qb n lead inverse value:
n<13 ->lead<Yhi ->YaUG lead inverse ->Yz9 dst src ->Yz9 qb dst ->Yz9 qb src ->
YaX7 s dst src qb n lead inverse ->FLOOKUP(locals s)(strlit "d0")=Some value ->YYM s dst 13 value ->
evaluate(While YQf division_iteration,s)=(None,t) ->
YaX7 t dst src qb n lead inverse/\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ YYM t dst n v.
Proof.
intros Cap Lb Inv Apart Qd Qs;remember(clock s)as fuel eqn:Fuel;revert s value Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as(M&D&S&Q&D1&LX&Lead&Rd&Rs&Ac).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct Cert as[(-> &Zero)|(d&Db& -> &NZ&High)].
- rewrite(Yaig s n Cap D0 D1)in E;change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead(conj Rd(conj Rs Ac)))))))))|eexists;split;[exact D0|left;auto]].
- rewrite(Yaif s d n Db Cap D0 D1)in E;destruct(N.leb_spec n d)as[Active|Exit].
2:{ change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead(conj Rd(conj Rs Ac)))))))))|exists(ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(Yio division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction||discriminate E. }
destruct(YaVb(dec_clock s)u dst src qb d n lead inverse(proj1 M)D S Q D0 D1 LX Inv(conj Active Db)Lead Lb Rd Rs Apart Qd Qs Ac High Run)as(v&V&Next&Du&Su&Lu).
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u v eq_refl);[|exact V|apply(Yaie u dst d 13 v);[lia|exact Next]|exact E].
split;[exact(YQ _ _ _ _ Run M)|].
repeat match goal with|- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybk key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybk(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|split;[exact Du|split;[exact Su|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_);unfold Yyz;rewrite Dom;exact Ac.
Qed.
End Qa3a.

Module Qa3b.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Qa2b Qa2c Qa2U QcK QaP QTZ Qa0 Qdt Qa3W.
Local Opaque evaluate Yi.
Import Qa3X Qo0 Qbc Qa2d QZ.
Import lemmas.
Import extra.
Import Qay.
Definition Yaii:=panLang.Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "tmp");Var Local(strlit "s0");Const(n2w 416)]:prog 64.
Definition Yaij:=Seq Yaii(Dec(strlit "j")One(Const(n2w 0))
(Seq(While YaiT update_body)YaiH)).
Fixpoint after_division(p:prog 64):option(prog 64):=match p with
|Seq(While(Cmp _(Var Local k) (Var Local l))_)q=>
if bool_decide(k=strlit "d0") &&bool_decide(l=strlit "d1")then Some q else after_division q
|Seq a b=>match after_division a with Some q=>Some q|None=>after_division b end
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>after_division q|_=>None end.


Definition YKh(a b:word 64):=w2n a+416<=w2n b \/w2n b+416<=w2n a.
Lemma Yaik {F} (s t:state 64 F)tmp base:
code s=Yi ->Ya s(strlit "tmp")tmp ->
w2n tmp+416<dimword 64 ->w2n base+416<dimword 64 ->YKh tmp base ->
evaluate(Yaii,s)=(None,t) ->forall j k,j<13 ->k<4 ->
Ytr t base j k=Ytr s base j k.
Proof.
intros C T Room Broom Sep E j k J K;destruct(YbC _ _ _ _ _ E Logic.I)
as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args.
destruct(FLOOKUP(locals s)(strlit "s0"))as[src|];[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite C,D in Look. destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YW9 st mid tmp 416 ret eq_refl eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Body)as Copy end.
apply Copy;rewrite Yq by lia;unfold YKh in Sep;lia.
Qed.

Definition Yail {F} (s t:state 64 F)base:=forall j k,j<13 ->k<4 ->
Ytr t base j k=Ytr s base j k.
Lemma Yaim {F} (s t:state 64 F)base:Yail s t base ->YaiK t base=YaiK s base.
Proof.
intro Cells;unfold YaiK.
assert(E:forall n,(n<=13)%nat ->highest_slot t base n=highest_slot s base n).
{ induction n;intro B;[reflexivity|];cbn[highest_slot].
assert(L:N.of_nat n<13)by lia.
destruct(decide(YYU t base(N.of_nat n)))as[T|T],(decide(YYU s base(N.of_nat n)))as[S|S];try reflexivity;try solve[apply IHn;lia].
- exfalso;apply S;intros k K;rewrite<-(Cells _ _ L K);exact(T k K).
- exfalso;apply T;intros k K;rewrite(Cells _ _ L K);exact(S k K). }
rewrite E by lia;reflexivity.
Qed.
Theorem Yain {F} (s t:state 64 F)a b x y tmp:
code s=Yi ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->
Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->
w2n tmp+416<dimword 64 ->evaluate(Yaij,s)=(None,t) ->
Ya t(strlit "r0")b/\Ya t(strlit "r1")a/\Ya t(strlit "s0")y/\
Ya t(strlit "s1")tmp/\Ya t(strlit "tmp")x/\
(forall base,w2n base+416<dimword 64 ->YKh tmp base ->Yail s t base).
Proof.
intros C A B X Y Tmp Room E;destruct(Ya4 _ _ _ _ E)as(v&Copy&Decl).
destruct(YdU _ _ _ _ _ _ Decl)as(j&z& [= <-] &Tail& ->).
set(st:=set_var(strlit "j") (ValWord(n2w 0))v)in*.
destruct(Ya4 _ _ _ _ Tail)as(u&Loop&Swap).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact C).
assert(Loc:forall k,framed k(While YaiT update_body)=true ->k<>strlit "j" ->
FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Fr Diff;rewrite(Ybk _ _ Fr _ _ _ Loop Logic.I);unfold st;cbn[locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Same|_];[congruence|];exact(Ybk k Yaii eq_refl _ _ _ Copy Logic.I). }
assert(U:Ya u(strlit "r0")a/\Ya u(strlit "r1")b/\Ya u(strlit "s0")x/\Ya u(strlit "s1")y/\Ya u(strlit "tmp")tmp).
{ unfold Ya;repeat split;rewrite Loc by(reflexivity||discriminate);assumption. }
destruct U as(Au&Bu&Xu&Yu&Tu);destruct(YaiJ _ _ _ _ _ _ _ Au Bu Xu Yu Tu Swap)as(A' &B' &X' &Y' &T' &Mem).
repeat split;try solve[eapply YcJ;[discriminate|assumption]].
intros base R Sep i k I K;change(Ytr z base i k=Ytr s base i k).
unfold Ytr at 1;rewrite Mem;fold(Ytr u base i k).
assert(Tst:Ya st(strlit "tmp")tmp).
{ unfold Ya,st;cbn[locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybk(strlit "tmp")Yaii eq_refl _ _ _ Copy Logic.I);exact Tmp. }
assert(D:Yz9 tmp base)by(apply YaUb;unfold YKh in*;lia).
rewrite(YaiX st u tmp base Cv Tst D Loop i k I K).
exact(Yaik s v tmp base C Tmp Room R Sep Copy i k I K).
Qed.

Import Qa3a Qa2v Qa2Z Qa24 Qa2i.
Definition YKa:=Seq(While YQf division_iteration)Yaij.
Lemma Yaio {F} (s t:state 64 F)base:
Yail s t base ->YQY s base ->YQY t base.
Proof.
intros Same Valid i I;destruct(Valid i I)as(x&Slot&Bound);exists x;split;[|exact Bound].
exact(YaUc s t base i x(fun k K=>Same i k I K)Slot).
Qed.
End Qa3b.

Module Qa3c.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3b QTZ Qa2v Qa3Z QTY QTP Qa2Z Qa2d Qa24 Qa2u QcV QkJ QbS Qat QbW QxH Qc9 QU.
Open Scope N_scope.
Abbreviation rotate_quote:= (Ymv(YaX YCP)2 Yaij).






Lemma Yaip {F} (s:state 64 F)base v:
FLOOKUP(locals s)(strlit "d0")=Some v ->YYM s base 13 v ->
exists fuel,YaX8 s base fuel.
Proof.
intros D[(-> &_)|(j&Small& -> &_&High)];[exists 0;left;auto|exists(j+1);right;exists j;auto].
Qed.
End Qa3c.

Module Qa3d.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ.
Definition YD6:=match first_while(Yh guestFn_fq12_inv)with Some(While _ b)=>b|_=>Skip end.
Definition Yaiq(p:prog 64):option N:=match p with
|Seq(While(Cmp _(Var Local a)(Var Local b))_)_=>if bool_decide(a=strlit "d0") &&bool_decide(b=strlit "d1")then Some 46612724385215 else None
|_=>None end.


Abbreviation euclid_pass_quote:= (region_quote Yaiq(fun _ _=>None) (YaX YCP)YD6).
Import Qa3c QbW Qat QQ QbS Qqt Qa24 Qa2d Qa2Z.
Definition pass_cost:=12250165209153784684497018476009841210141.


Lemma Yair {F} (valid:prog 64->state 64 F->Prop)p:
context_checks valid(fun _=>true)(fun _ _=>None)p.
Proof.
revert p;fix rec 1;intro p;destruct p;cbn[context_checks];split;try reflexivity;try exact Logic.I;try apply rec;try solve[split;apply rec|intros;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];cbn;try apply rec;exact Logic.I.
Qed.




Local Opaque region_quote YaX YCP YD6 YKa.
End Qa3d.

Module Qa3e.
Import Base.
Import words.
Import list.
Import extra.
Import option.
Import finite_map alist.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.

Import mlstring.
 
Definition Yais(p:prog 64) :=
match p with Call _ f[] |DecCall _ _ f[]_=>Some f|_=>None end.
Definition Yait f:N:=
match FLOOKUP Yi f with
|Some(_, (p,_)) =>match Yais p with None=>1|Some _=>0 end
|None=>0 end.
Definition Yaiu(p:prog 64) :=
match Yais p with None=>2|Some f=>Yait f end.
Fixpoint paired_body(p:prog 64) :bool:=
match p with
|Tick=>false
|Seq a b|If _ a b=>paired_body a&&paired_body b
|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b
|Call(Some(_,Some(_,(_,b))))_ _=>paired_body b
|_=>true end.










Local Opaque Yi.














Local Opaque Yait Yaiu YI evaluate.
 
Section Simulation.
Context {F:Type}.






End Simulation.

Definition clock_quote fine:= (3*fine)/4.
End Qa3e.

Module QNY.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.

Fixpoint segment_base(p:prog 64):N:=YI p+match p with
|Seq x y=>segment_base x+segment_base y|If _ x y=>N.max(segment_base x)(segment_base y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>segment_base q
|_=>0 end.
Fixpoint loop_maximum(p:prog 64):N:=match p with
|Seq x y|If _ x y=>N.max(loop_maximum x)(loop_maximum y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>loop_maximum q
|While _ q=>N.max(YI p+segment_base q) (loop_maximum q)
|_=>0 end.




Local Abbreviation rate:=13580.
Fixpoint segments_ok(p:prog 64):bool:=match p with
|Seq x y|If _ x y=>segments_ok x&&segments_ok y
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>segments_ok q
|While _ q=>(YI p+segment_base q<=?rate)&&segments_ok q
|_=>true end.
Definition function_ok(fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(_,(_, (p,_))):=fn in segments_ok p&& (segment_base p<=?rate).
Example guest_segments_checked:List.forallb function_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yaiv fs f args p sh:List.forallb function_ok fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(args,(p,sh)) ->segments_ok p=true/\ segment_base p<=rate.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:A;[|discriminate].
intros[= ->];apply ALOOKUP_In in A;apply List.in_rev in A;rewrite List.forallb_forall in H.
specialize(H _ A);apply Bool.andb_true_iff in H as[Ok B];split;[exact Ok|apply N.leb_le,B].
Qed.
Lemma Yaiw f args p sh:FLOOKUP Yi f=Some(args,(p,sh)) ->segments_ok p=true/\ segment_base p<=rate.
Proof. exact(Yaiv(functions guestAst)f args p sh guest_segments_checked). Qed.
Local Opaque Yi guestAst.
Lemma Yaix {F} (s:state 64 F)f(vs:list(panSem.v 64))p ls rt:code s=Yi ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->
segments_ok p=true/\ segment_base p<=rate.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP Yi f)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- _<-].
exact(Yaiw f args q sh L).
Qed.
Local Opaque evaluate Yi YI.
Section Work.
Context {F:Type}.
Definition Yaiy(f:@subrun F)p:=forall(st:state 64 F)k,segments_ok p=true ->code st=Yi ->f p st=Some k ->
k+rate*clock(snd(evaluate(p,st)))<=segment_base p+rate*clock st.
Lemma Yaiz lower:(forall p,Yaiy lower p)->forall p,Yaiy(work_layer YI lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try solve[cbn[work_layer]in W;injection W as<-;lazymatch goal with|-context[evaluate(?q,?state0)]=>
destruct(evaluate(q,state0))as[outcome_ final_]eqn:E;pose proof(evaluate_clock _ _ _ _ E)end;cbn[segment_base snd];lia].
all:lazymatch type of W with work_layer _ _ ?q _=_=>assert(Own:YI q<=segment_base q)by(cbn[segment_base];lia)end.
all:pose proof V as Whole;cbn[segments_ok]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:try match type of V1 with(_<=?_)=true=>apply N.leb_le in V1 end.
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.

- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(try injection W as<-;cbn[snd];cbn[segment_base];lia).
destruct(work_layer YI lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cbn[snd clock set_locals]in*;cbn[segment_base];lia.
- destruct(work_layer YI lower p1 st)as[n|]eqn:A;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;
pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cbn[segment_base];lia.
+destruct(work_layer YI lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cbn[segment_base];lia.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cbn[snd];cbn[segment_base];lia).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer YI lower q t)eqn:A; [|discriminate W];
match goal with IH:Yaiy _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;
injection W as<-;cbn[segment_base];lia.
- unfold Yao in W. destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cbn[snd];cbn[segment_base];lia).
destruct(negb(bool_decide _)); [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia|apply N.eqb_neq in Z].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer YI lower p(dec_clock st))as[n|]eqn:A;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C. change(n+rate*clock t<=segment_base p+rate*(clock st-1))in C.
destruct r as[[]|];cbn[Yli]in W;
try solve[injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];
pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as Tail;cbn[segment_base]in Tail;injection W as<-;cbn[segment_base];lia.
- unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia|apply N.eqb_neq in Z].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(Yaix _ _ _ _ _ _ M L)as[valid credit].
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. change(n+rate*clock t<=segment_base body+rate*(clock st-1))in C.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V;
try solve[injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia].
all:repeat match goal with
| |- context[if ?test then _ else _] =>destruct test
|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)
end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;
try solve[injection W as<-;cbn[snd clock set_kvar set_var set_global upd_locals set_locals set_globals empty_locals];cbn[segment_base];lia].
all:match goal with|- context[evaluate(?h,?u)] =>
destruct(lower h u)as[more|]eqn:B; [|discriminate W];
pose proof(low h u _ V(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;
injection W as<-;cbn[clock set_var upd_locals set_locals]in D;cbn[segment_base];lia.
- unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia|apply N.eqb_neq in Z].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(Yaix _ _ _ _ _ _ M L)as[valid credit].
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. change(n+rate*clock t<=segment_base body+rate*(clock st-1))in C.
destruct r as[[]|];cbn beta iota in W;
try solve[injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia].
destruct(andb _ _); [|injection W as<-;cbn[snd];cbn[segment_base];lia].
match type of W with context[lower ?q ?u] =>
destruct(lower q u)as[more|]eqn:B; [|discriminate W];
pose proof(low q u _ V(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cbn[snd clock set_var upd_locals set_locals]in*;cbn[segment_base];lia.
Qed.
Theorem Yaj0 p(s:state 64 F)k:
segments_ok p=true ->code s=Yi ->source_work YI p s=Some k ->
k+rate*clock(snd(evaluate(p,s)))<=segment_base p+rate*clock s.
Proof.
assert(H:forall d p,Yaiy(YbL YI d)p).
{ induction d;apply Yaiz;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Work.
End QNY.

Module Qei.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Definition Yme p ticks:=segment_base p+13580*ticks.
Lemma Yaj1 {F} p n:segments_ok p=true ->@YsN F p n ->@Ycm F YI p(Yme p n).
Proof.
intros Checked Budget s r t k M E Nt W;pose proof(Yaj0 p s k Checked(proj1 M)W)as Bound;
rewrite E in Bound;cbn[snd]in Bound;specialize(Budget s r t M E Nt);unfold Yme;lia.
Qed.
Lemma Yaj2 {F} f args p ret ticks:
FLOOKUP Yi f=Some(args,(p,ret)) ->ALL_DISTINCT(List.map fst args)=true ->
@Y4e F f ticks ->@Ycm F YI p(Yme p ticks).
Proof.
intros Decl Distinct Paid;set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi f vs=Some(p,(FEMPTY|++ZIP(List.map fst args,vs),ret))).
{ unfold lookup_code;rewrite Decl,Distinct;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YaKE);rewrite B end;reflexivity. }
apply Yaj1;[exact(proj1(Yaiw f args p ret Decl))|exact(Paid vs _ _ _ L)].
Qed.
Definition Yaj3:=Yme(Yh guestFn_htr_new_payload_request)Ya4N.
Lemma Yaj4 {F}:@Ycm F YI(Yh guestFn_htr_new_payload_request)Yaj3.
Proof.
eapply(Yaj2(strlit "htr_new_payload_request") [(strlit "si",One);(strlit "out",One)]_ One);[vm_compute;reflexivity|reflexivity|].
intros vs p ls sh L;apply Ya4P;exact(@Ya4O F _ _ _ _ L).
Qed.
End Qei.

Module Qa3f.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QoW QNr QBr QOZ Qp1 QeX QpD QJ Qa02.
Definition Yaj5(f:mlstring) (price:N) (g:mlstring):=if bool_decide(g=f)then Some price else None.
Definition Yaj6 child price decl:=normal_quote_using(fun _ _=>None) (Yaj5(strlit child)price) (Yh decl).
Lemma Yaj7 {F} root(s:state 64 F)child child_decl args shape price decl n:
FLOOKUP Yi(strlit child)=Some(args,(Yh child_decl,shape)) ->
Yb2 root s(Yh child_decl)price ->
Yaj6 child price decl=Some n ->Yb2 root s(Yh decl)n.
Proof.
intros D Pay Q;apply(YWx root s(fun _ _=>None) (Yaj5(strlit child)price));[| |exact Q].
- intros f ps p ret k Fn P;unfold Yaj5 in P;destruct(bool_decide _)eqn:B;[|discriminate P].
apply bool_decide_spec in B;subst f;rewrite D in Fn;injection Fn as _<- _;injection P as<-;exact Pay.
- clear Q D Pay;generalize(Yh decl);fix IH 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;
try solve[split;apply IH|apply IH|intros;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply IH.
Qed.
Theorem Yaj8 {F} root(s:state 64 F)n:
Yb2 root s(Yh guestFn_run_attempt)n ->
Yb2 root s(Yh guestFn_verify_stateless_new_payload) (n+119).
Proof.
intro Base.
Local Ltac next_wrapper child body caller:=
lazymatch goal with Pay:Yb2 ?root ?s(Yh body) ?cost|- _=>
let D:=fresh "Decl" in let Q:=fresh "Quote" in let Next:=fresh "Paid" in
assert(D:FLOOKUP Yi(strlit child)=Some([(strlit "si",One)],(Yh body,One)))by(vm_compute;reflexivity);
first[assert(Q:Yaj6 child cost caller=Some(cost+15))by(change(Some(2+(1+((2+(cost+8))+2)))=Some(cost+15));f_equal;lia)
|assert(Q:Yaj6 child cost caller=Some(cost+14))by(change(Some(2+(2+(1+((2+(cost+5))+2))))=Some(cost+14));f_equal;lia)];
pose proof(Yaj7 root s child body _ _ cost caller _ D Pay Q)as Next;clear D Q
end.
next_wrapper "run_attempt" guestFn_run_attempt guestFn_attempt_l1.
next_wrapper "attempt_l1" guestFn_attempt_l1 guestFn_attempt_l2.
next_wrapper "attempt_l2" guestFn_attempt_l2 guestFn_attempt_l3.
next_wrapper "attempt_l3" guestFn_attempt_l3 guestFn_attempt_l4.
next_wrapper "attempt_l4" guestFn_attempt_l4 guestFn_attempt_l5.
next_wrapper "attempt_l5" guestFn_attempt_l5 guestFn_attempt_l6.
next_wrapper "attempt_l6" guestFn_attempt_l6 guestFn_attempt_l7.
next_wrapper "attempt_l7" guestFn_attempt_l7 guestFn_verify_stateless_new_payload.
match goal with Paid:Yb2 _ _(Yh guestFn_verify_stateless_new_payload) ?cost|- _=>
replace(n+119)with cost by lia;exact Paid end.
Qed.
End Qa3f.

Module Qzl.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QoW QNr QBr QOZ Qp1 QeX QpD QJ Qvx Qgq Qa3d.
Lemma reached_prefix_sound {F} root(start:state 64 F)fuel prices:@Yds F prices ->forall p tail a b,
fine_prefix fuel prices p=(Some a,tail) ->Yb2 root start tail b ->Yb2 root start p(a+b).
Proof.
intro Env;induction fuel as[|d IH];intros p tail a b Q Right.
- injection Q as<- <-;exact Right.
- destruct p;try(injection Q as<- <-;exact Right).
cbn[fine_prefix]in Q;destruct(fine_prefix d prices p2)as[[n|]q]eqn:T;
destruct(YdJ prices p1)as[v|]eqn:V;try discriminate Q;injection Q as<- <-.
change(Yb2 root start(Seq p1 p2) (1+(v+n)+b)).
replace(1+(v+n)+b)with(1+(v+(n+b)))by lia;intros s r t k Reach M;apply YsB.
+intros o u h;exact(Ye6 _ Env _ _ V s o u h M).
+intros mid E o u h;exact(IH _ _ _ _ T Right mid o u h(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ E)) (YQ _ _ _ _ E M)).
Qed.
Lemma Yaj9 {F} root(s:state 64 F)p t:reached root s p t ->sh_memaddrs t=sh_memaddrs s.
Proof.
intros R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_);exact Sh end.
Qed.
Definition main_marks(p:prog 64):option N:=match p with
|panLang.Call(Some(_,Some _))_ _=>Some caught_decode_price
|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "memzero")then YaXJ p else None
|DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result")then Some Yai8 else None
|_=>None end.
Definition main_clear_price:=YI Ya1l+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks Ya1m=
[(Ya1l,main_clear_price);(Ygn,caught_decode_price);(Ya1c,Yai8)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=
if bool_decide(f=strlit "htr_new_payload_request")then Some hash else
if bool_decide(f=strlit "verify_stateless_new_payload")then Some verify else YaX YaiB f.
Definition main_tail_quote hash verify:=region_quote main_marks(fun _ _=>None) (main_callees hash verify)Ya1m.
Definition main_tail_fixed:=14554481074157155015782.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change(Some(2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+Yai8))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change caught_decode_price with 14554481074157155013896;change Yai8 with 1317.
unfold main_tail_fixed;lia.
Qed.
Definition YajA h v:=YaiF+(main_tail_fixed+h+v).
Local Opaque YaX YaiB main_marks caught_decode_price YaiF mapped_host_price.
Theorem YajB {F} root(start:state 64 F)hash verify:
sh_memaddrs start=sharedDomain ->
Yb2 root start(Yh guestFn_htr_new_payload_request)hash ->
Yb2 root start(Yh guestFn_verify_stateless_new_payload)verify ->
Yb2 root start(Yh guestFn_main) (YajA hash verify).
Proof.
intros Shared Hash Verify;unfold YajA;apply(reached_prefix_sound root start 14 _ YaiC _ _ _ _ checked_startup_prefix).
apply(Y5W main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Yfi;exact(YaiC _ _ _ _ _ D Q).
- apply YUJ;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Yfi;intros s r t k M;exact(YaXH s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yaj9 _ _ _ _ Reach)Shared)r t k).
+apply Yfi,Yai9.
- apply Yair.
- exact(main_tail_affine hash verify).
Qed.
End Qzl.
