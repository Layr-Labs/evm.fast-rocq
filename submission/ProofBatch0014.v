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
Module QB0.
Import Base Classical.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qa3H Qbr QKD Qbf QbQ Qmg Qpn QbR QN QT.
Open Scope N_scope.
Definition Yaha:YoJ:=FEMPTY|+ (strlit "htab_find_leaf",167189148973).
Lemma Yahb {F}:@Yds F(YaN Yaha).
Proof.
assert(D:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
assert(Empty:@Yds F(YaN FEMPTY))by(intros f args p sh k Fn Q;apply(@YaK0 F f args p sh k Fn);unfold YaN in Q;rewrite FLOOKUP_EMPTY in Q;exact Q).
exact(@Ylu F _ _ _ _ _ _ Empty D(YaJw _ _ _(f_equal(fun t=>fst(fst t))checked_access_prices)YaYK)).
Qed.
Definition Yahc:=List.map strlit[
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
Definition Yahd(m:YoJ)f:=if bool_decide(f=strlit "htab_set")then match normal_quote_using YafY(YaN m) (Yh guestFn_htab_set)with|Some n=>m|+ (f,n)|None=>Yu6 m f end else Yu6 m f.
Lemma Yahe {F} m f: @Yds F(YaN m) -> @Yds F(YaN(Yahd m f)).
Proof.
intro S;unfold Yahd;destruct(bool_decide _)eqn:Is;[|exact(YKD m f S)].
apply bool_decide_spec in Is;subst f.
destruct(normal_quote_using _ _ _)as[n|]eqn:Q;[|apply YKD,S].
assert(D:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
exact(Ylu m _ _ _ _ _ S D(YBK _ _ S _ _ YafZ Q)).
Qed.
Definition access_leaf_table:=List.fold_left Yahd Yahc Yaha.
Lemma Yahf {F}:@Yds F(YaN access_leaf_table).
Proof. exact(Ypn Yahd(fun t=>@Yds F(YaN t)) (@Yahe F)Yahc Yaha(@Yahb F)). Qed.
End QB0.
Module Qzo.
Import Base.
Import string.
Import mlstring.
Import Ast.
Import QT.
Open Scope N_scope.
Import QuX.
Import GasLimit.
Definition Yahg:=4971464577897956904325267353802505861107632379721827322409092.
  End Qzo.
Module QgS.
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
Import Qbb QT QU Qaa Qao QN Qam Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhm Qa1 Qa6 Qzj Qzo QuX.
Lemma Yahh:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yxl {F} (s t:state 64 F)ev ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+260<=dimword 64 ->evaluate(Yh guestFn_to_address_masked,s)=(Some(panSem.Return ret),t) ->YQf s t(w2n ev+240)20.
Proof.
intros Code Ev Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Base&Body& ->).
change(eval s(YfH(strlit "ev")240)=Some v)in Base.
rewrite(YdJ _ _ ev 240 Ev)in Base;injection Base as<-.
set(a:=(ev+n2w 240)%w)in*;set(entry:=set_var(strlit "a")(ValWord a)s)in*.
assert(A:w2n a=w2n ev+240)by(unfold a;apply Yo;lia).
assert(Aa:Ya entry(strlit "a")a)by apply YaT.
destruct(Yaf7 _ _ entry fin(Var Local(strlit "a"))_ _ _ a(w2n ev+240)20 Yaf9 Code Aa(fun u z rv _ Pu B=>st_be32_writes u z a rv(w2n ev+240)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Body)as(u&Lu&Cu&W&T).
assert(Au:Ya u(strlit "a")a)by(unfold Ya;rewrite Lu;exact Aa).
assert(O4:w2n(a+n2w 4)%w=w2n a+4)by(apply Yo;lia).
destruct(Yaf7 _ _ u fin _ _ _ _ _(w2n ev+240)20 Yahh Cu(Yaf2 u _ 4 a Au) (fun v z rv C Pv B=>st_be64_writes v z _ rv(w2n ev+240)20 C Pv ltac:(lia)ltac:(lia)ltac:(lia)B)T)as(v&Lv&Cv&V&T').
assert(Av:Ya v(strlit "a")a)by(unfold Ya;rewrite Lv;exact Au).
assert(O12:w2n(a+n2w 12)%w=w2n a+12)by(apply Yo;lia).
destruct(Yaf7 _ _ v fin _ _ _ _ _(w2n ev+240)20 Yahh Cv(Yaf2 v _ 12 a Av) (fun w z rv C Pw B=>st_be64_writes w z _ rv(w2n ev+240)20 C Pw ltac:(lia)ltac:(lia)ltac:(lia)B)T')as(w&_&_&Z&End).
exact(Yaf8 _ _ _ _ _ W(Yaf8 _ _ _ _ _ V(Yaf8 _ _ _ _ _ Z(Yaf4 _ _ _ _ _ _ End)))).
Qed.
Local Opaque QB0.access_leaf_table QbQ.YaN balance_tail Qbf.Ydp Yahg.
End QgS.
Module QaF.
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
Import Qbb QT Qao QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa6 QuX Qbd QbZ.
Definition Yaq:exp 64:=LoadByte(Op Add[Ybb(strlit "ev")48;Var Local(strlit "pc")]).
Definition YwR:prog 64:=Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err")].
Definition Yz:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err",YwR)))) (strlit "op_dispatch")[Yaq].
Definition YaY {F} (s:state 64 F)op:=set_locals(FEMPTY|+ (strlit "op",ValWord op)) (dec_clock s).
Lemma Yg2 {F} (s t:state 64 F)op k:code s=Yi ->eval s Yaq=Some(ValWord op) ->evaluate(Yz,s)=(None,t) ->source_work YE Yz s=Some k ->let entry:=YaY s op in exists z j,source_work YE dispatcher entry=Some j/\ ((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ t=set_locals(locals s)z/\ k=8+j) \/ (exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ let u:=set_var(strlit "err")exn(set_locals(locals s)z)in evaluate(YwR,u)=(None,t) /\ source_work YE YwR u=Some h/\ k=8+j+h)).
Proof.
intros Code Fetch E W entry.
assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY|+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite Code,Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
rewrite YaR in W;cbn[Yz work_layer]in W;unfold YgT in W;cbn[extra.OPT_MMAP]in W;rewrite Fetch in W.
change(extra.OPT_MMAP(eval s) [])with(@Some(list(panSem.v 64)) [])in E,W.
cbn[option.OPTION_BIND]in E,W.
lazymatch type of E with context[lookup_code _ _ ?vs]=>change vs with[ValWord op]in E end.
lazymatch type of W with context[lookup_code _ _ ?vs]=>change vs with[ValWord op]in W end.
rewrite L in E,W;destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
change(set_locals(FEMPTY|+ (strlit "op",ValWord op)) (dec_clock s))with entry in E,W.
destruct(evaluate(dispatcher,entry))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
all:destruct(YaB YE dispatcher entry)as(j&J);rewrite J in W;exists z,j;split;[exact J|].
- destruct(negb _)in E;[discriminate E|];injection E as<-;left;eexists;split;[reflexivity|split;[reflexivity|]];injection W as<-;change(8+(j+0)=8+j);lia.
- destruct(bool_decide _)eqn:Tag in E,W;[|discriminate E];apply bool_decide_spec in Tag;subst.
destruct(FLOOKUP _ _)in E,W;[|discriminate E];destruct(_&&_)%bool in E,W;[|discriminate E].
lazymatch type of E with evaluate(_,?st)=_=>destruct(YaB YE YwR st)as(h&H)end.
rewrite H in W;injection W as<-;right;eexists _,h;split;[reflexivity|split;[exact E|split;[exact H|]]];change(8+(j+h)=8+j+h);lia.
Qed.
End QaF.
Module Qqx.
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
Import QT QN QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa1 Qam QaI QaN Qa6 Qmk.
Local Opaque evaluate.
Import Qao QxU Qc2 QZ QiF Qaa QdF.
Theorem Yahi {F} (s t:state 64 F)ev left spill ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Ybb(strlit "ev")64)=Some(ValWord left) ->eval s(Ybb(strlit "ev")192)=Some(ValWord spill) ->evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->memory t(ev+n2w 64)%w=panSem.Word(left+spill)%w/\ memory t(ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals t=globals s/\ Yl t ev 184=Yl s ev 184.
Proof.
intros Ev Left Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(msg&last&_&Body& ->).
set(entry:=set_var(strlit "msg")msg s)in*.
destruct(YcV _ _ _ _ _ _ Body)as(u&Add&Tail).
destruct(YcV _ _ _ _ _ _ Tail)as(v&Copy&Tail').
destruct(YcV _ _ _ _ _ _ Tail')as(z&Clear&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
assert(L:eval entry(Ybb(strlit "ev")64)=Some(ValWord left))by exact Left.
assert(S:eval entry(Ybb(strlit "ev")192)=Some(ValWord spill))by exact Spill.
destruct(YbQ _ _ _ _ _ _(YdJ entry _ ev 64 Ev) (YaL4 entry _ _ _ _ L S)Add)as(_&Credit&OtherAdd).
destruct(Ybm _ _ _ _ Add)as(_&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(Ybm _ _ _ _ Copy)as(_&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
destruct(YbQ _ _ _ _ _ _(YdJ v _ ev 192 Evv) (eq_refl:eval v(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybm _ _ _ _ Clear)as(_&Gz).
assert(G:globals z=globals s)by(rewrite Gz,Gv,Gu;reflexivity).
pose proof(YaXL _ _ _ _ _(YdJ u _ ev 72 Eu)Copy)as OtherCopy.
change(memory z(ev+n2w 64)%w=panSem.Word(left+spill)%w/\ memory z(ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals z=globals s/\ memory z(ev+n2w 184)%w=memory s(ev+n2w 184)%w).
split;[rewrite Other,OtherCopy by frame_offsets;exact Credit|].
split;[exact Zero|split;[exact G|rewrite Other,OtherCopy,OtherAdd by frame_offsets;reflexivity]].
Qed.
Theorem Yahj {F} (s t:state 64 F)ev spent left err ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "err")err ->eval s(Ybb(strlit "ev")184)=Some(ValWord spent) ->eval s(Ybb(strlit "ev")64)=Some(ValWord left) ->evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->memory t(ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory t(ev+n2w 184)%w=panSem.Word(spent+left)%w/\ memory t(ev+n2w 160)%w=panSem.Word err/\ globals t=globals s.
Proof.
intros Ev Err Spent Left Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&Burn&Tail).
destruct(YcV _ _ _ _ _ _ Tail)as(v&Clear&Tail').
destruct(YcV _ _ _ _ _ _ Tail')as(z&Flag&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
pose proof(YdJ s _ ev 184 Ev)as A.
destruct(YbQ _ _ _ _ _ _ A(YaL4 s _ _ _ _ Spent Left)Burn)as(_&Charged&_).
destruct(Ybm _ _ _ _ Burn)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbQ _ _ _ _ _ _(YdJ u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybm _ _ _ _ Clear)as(Lv&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbQ _ _ _ _ _ _(YdJ v _ ev 160 Evv)Er Flag)as(_&Error&Rest).
destruct(Ybm _ _ _ _ Flag)as(_&Gz).
change(memory z(ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z(ev+n2w 184)%w=panSem.Word(spent+left)%w/\ memory z(ev+n2w 160)%w=panSem.Word err/\ globals z=globals s).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|split;[exact Error|rewrite Gz,Gv,Gu;reflexivity]]].
Qed.
Definition Yahk {F} (s:state 64 F)ev balance spent:=Yl s ev 64=panSem.Word balance/\ Yl s ev 184=panSem.Word spent.
Lemma Yahl {F} (s t:state 64 F)ev balance spent addr value ptr w:eval s addr=Some(ValWord ptr) ->eval s value=Some(ValWord w) -> (ev+n2w 64)%w<>ptr -> (ev+n2w 184)%w<>ptr ->Yahk s ev balance spent ->evaluate(Store addr value,s)=(None,t) ->Yahk t ev balance spent/\ globals t=globals s.
Proof.
intros A V D1 D2[L B]E.
destruct(YbQ _ _ _ _ _ _ A V E)as(_&_&Other).
unfold Yahk,Yl in*;rewrite !Other by assumption.
split;[auto|exact(proj2(Ybm _ _ _ _ E))].
Qed.
Definition Yahm:prog 64:=Seq(Store(YfH(strlit "cur_cont")32) (panLang.Const(n2w 1))) (panLang.Return(panLang.Const(n2w 0))).
Lemma Yahn {F} (s t:state 64 F)ev rec balance spent ret:FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) -> (ev+n2w 64)%w<>(rec+n2w 32)%w -> (ev+n2w 184)%w<>(rec+n2w 32)%w ->Yahk s ev balance spent ->evaluate(Yahm,s)=(Some(panSem.Return ret),t) ->Yahk t ev balance spent.
Proof.
intros Rec D1 D2 Slots E;destruct(YcV _ _ _ _ _ _ E)as(u&Mark&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
exact(proj1(Yahl s u ev balance spent _(panLang.Const(n2w 1))_(n2w 1) (YdJ _ _ _ _ Rec)eq_refl D1 D2 Slots Mark)).
Qed.
Lemma Yaho {F} (s:state 64 F)a b c:evaluate(Seq(Seq a b)c,s)=evaluate(Seq a(Seq b c),s).
Proof.
rewrite !(evaluate_eqn(Seq _ _)s);cbn[evaluate_body];rewrite !fix_clock_evaluate.
rewrite(evaluate_eqn(Seq a b));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[v|]u];[reflexivity|].
rewrite(evaluate_eqn(Seq b c));cbn[evaluate_body];rewrite fix_clock_evaluate;reflexivity.
Qed.
Definition Yahp {F} (s:state 64 F)ev err left spill spent:=if bool_decide(err=n2w 1:>word 64)then Yahk s ev(left+spill)%w spent else Yahk s ev(n2w 0) (spent+(left+spill))%w.
Theorem Yahq {F} (s t:state 64 F)ev rec empty err left spill spent ret:code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->eval s(YgZ 64)=Some(ValWord left) ->eval s(YgZ 192)=Some(ValWord spill) ->Yl s ev 184=panSem.Word spent ->memaddrs s(ev+n2w 64)%w ->memaddrs s(ev+n2w 184)%w ->evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->Yahp t ev err left spill spent.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct(Yrk _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &Look&Refill&Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yahi(set_locals(FEMPTY|++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit&_&G&Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yl v ev 184=Yl s ev 184)in Same.
assert(Reg:Yahk v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/i=184 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
unfold Yahp;destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qao.Ynh write eq_refl _ _ _ Store). }
destruct(Yahl v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(YdJ _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots&Gz).
apply(Yahn z t ev rec _ _ ret);[rewrite Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Slots|exact Body].
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch Yahm,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite Yaho in Run.
destruct(Yrk _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv' &z&A&L&Halt&Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as<-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(Yahj entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero&Charged&_&Gz).
+apply(Ye4 _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+apply(Ye4 _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+exact Halt.
+lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite Yaho in Clean.
destruct(YcV _ _ _ _ _ _ Clean)as(x&Put&Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(Yahl w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(YdJ _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx&Gx).
destruct(YcV _ _ _ _ _ _ Tail)as(y&Put2&End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(Yahl x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (YdJ _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy&Gy).
eapply(Yahn y t ev rec);[rewrite Gy,Gx,Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Sy|exact End].
Qed.
  End Qqx.
Module QcR.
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
Import Qbb QT QaA Qao QN Qam QaI QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa6 QuX Qlk QbZ.
Import QaF QcG.
Definition YUc {F} (s:state 64 F):=eval s(Ybb(strlit "cur_cont")32)=Some(ValWord(n2w 1)).
Lemma YMY {F} (s:state 64 F)e p w:eval s e=Some(ValWord p) ->memaddrs s p ->memory s p=panSem.Word w ->eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros A D M;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
Lemma Yahr {F} (s t:state 64 F)ret:evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->YUc t.
Proof.
intros E;cbv[Yh guestFn_frame_exception body]in E.
do 2(lazymatch type of E with evaluate(Seq ?a _,_)=_=>destruct(YdA _ _ _ _ _(fun st en v H=>YiD a eq_refl st en _ H)E)as(? &_&Tail);clear E;rename Tail into E end).
destruct(YcV _ _ _ _ _ _ E)as(u&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _<-.
lazymatch type of Write with evaluate(_,?st)=_=>rename st into z end.
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Write as Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval extra.OPT_MMAP]in Check.
destruct(FLOOKUP _ _)as[[[rec]| | ]|]eqn:R;try discriminate Check;try(eexists;reflexivity). }
destruct Rec as(rec&R).
destruct(YbQ z u(YfH(strlit "cur_cont")32) (Const(n2w 1))_(n2w 1) (YdJ _ _ _ _ R)eq_refl Write)as(D&Cell&_).
destruct(Ybm _ _ _ _ Write)as(_&G).
assert(R':FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite G;exact R).
assert(Du:memaddrs u(rec+n2w 32)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Write));exact D).
exact(YMY u _ _ _(YdJ u _ rec 32 R')Du Cell).
Qed.
Lemma Yahs {F} (s t:state 64 F):code s=Yi ->evaluate(YwR,s)=(None,t) ->YUc t.
Proof.
intros Code E;destruct(YaB YE YwR s)as(k&W).
destruct(YBE _ _ _ _ _ E W)as(vs&b&ls&sh&rv&z&j&_&L&Call&_& -> &_).
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
unfold YUc;exact(Yahr _ _ _ Call).
Qed.
Definition YeC:prog 64:=match Yh guestFn_run_frames with Dec _ _ _(Seq(While _(Dec _ _ _(Seq p _)))_) =>p|_=>panLang.Skip end.
Lemma Yaht {F} (s t:state 64 F)k:YUc s ->evaluate(YeC,s)=(None,t) ->source_work YE YeC s=Some k ->t=set_var(strlit "done")(ValWord(n2w 1))s/\ k=9.
Proof.
intros St E W;cbv[YeC Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(On:eval s g=Some(ValWord(n2w 1)))by(change(eval s(Cmp NotEqual(Ybb(strlit "cur_cont")32) (Const(n2w 0)))=Some(ValWord(n2w 1)));unfold YUc in St;cbn[eval]in*;rewrite St;reflexivity);rewrite On in E,W end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;try discriminate E;injection E as<-.
split;[reflexivity|injection W as<-;reflexivity].
Qed.
End QcR.
Module QbT.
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
Import Qbb QT QU Qao QaB QN Qam Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa6 QuX QbZ.
Import QaF QcR Qab QbB.
Definition Yahu:prog 64:=Assign Local(strlit "done")(Const(n2w 1)).
Lemma Yahv {F} (s t:state 64 F)g p k:evaluate(If g Yahu p,s)=(None,t) ->source_work YE(If g Yahu p)s=Some k -> (t=set_var(strlit "done")(ValWord(n2w 1))s/\ k=1+operand_steps g+2) \/ (exists j,evaluate(p,s)=(None,t) /\ source_work YE p s=Some j/\ k=1+operand_steps g+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E,W.
- destruct(YcZ _ _ _ _ E)as(v& [= <-] & ->);left;split;[reflexivity|].
injection W as<-;change(1+operand_steps g+(2+0)=1+operand_steps g+2);lia.
- destruct(YaB YE p s)as(j&J);rewrite<-YaR,J in W.
right;exists j;split;[exact E|split;[exact J|injection W as<-;reflexivity]].
Qed.
Lemma Yahw {F} (s t:state 64 F)key sh e p k:evaluate(Dec key sh e p,s)=(None,t) ->source_work YE(Dec key sh e p)s=Some k ->exists v u j,eval s e=Some v/\ evaluate(p,set_var key v s)=(None,u) /\ source_work YE p(set_var key v s)=Some j/\ t=YcU s u key/\ k=1+operand_steps e+j.
Proof.
intros E W;destruct(YdW _ _ _ _ _ _ E)as(v&u&V&Run& ->).
rewrite YaR in W;cbn[work_layer]in W;rewrite V in W.
assert(Shape:bool_decide(sh=shape_of v)=true).
{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(bool_decide _);[reflexivity|discriminate E]. }
rewrite Shape,<-YaR in W;destruct(YaB YE p(set_var key v s))as(j&J).
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in W;rewrite J in W.
exists v,u,j;repeat split;assumption|| (injection W as<-;reflexivity).
Qed.
Definition Ybj {F} (s:state 64 F)pc:=set_var(strlit "err")(ValWord(n2w 0))(set_var(strlit "pc")pc s).
Theorem Yahx {F} (s t:state 64 F)k:evaluate(YeC,s)=(None,t) ->source_work YE YeC s=Some k -> (Ya t(strlit "done")(n2w 1) /\ Yj t=Yj s/\ (k=9 \/k=16 \/k=28)) \/ (exists pc u j,eval s(Ybb(strlit "ev")0)=Some pc/\ evaluate(Yz,Ybj s pc)=(None,u) /\ source_work YE Yz(Ybj s pc)=Some j/\ t=YcU s(YcU(set_var(strlit "pc")pc s)u(strlit "err")) (strlit "pc") /\ k=28+j).
Proof.
intros E W.
destruct(Yahv _ _ _ _ _ E W)as[(-> & ->)|(j&Next&J& ->)].
{ left;split;[apply YaT|split;[reflexivity|left;reflexivity]]. }
destruct(Yahv _ _ _ _ _ Next J)as[(-> & ->)|(h&More&H& ->)].
{ left;split;[apply YaT|split;[reflexivity|right;left;reflexivity]]. }
destruct(Yahw _ _ _ _ _ _ _ More H)as(pc&z&g&Pc&Select&G& -> & ->).
destruct(Yahv _ _ _ _ _ Select G)as[(-> & ->)|(a&Execute&A& ->)].
{ left;split;[|split;[reflexivity|right;right;reflexivity]].
unfold Ya,YcU;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(Yahw _ _ _ _ _ _ _ Execute A)as(v&u&n& [= <-] &Call&N& -> & ->).
right;exists pc,u,n;repeat split;assumption|| (change(7+(7+(5+(7+(2+n))))=28+n);lia).
Qed.
End QbT.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 QuX Qbd QbZ.
Definition Yahy:prog 64:=Call(Some(None,None))(strlit "op_balance") [].
Definition Yahz:=Seq Yahy(panLang.Return(Const(n2w 0))).
Lemma Yai0:Yge(n2w 49)dispatcher=Some(33,Some Yahz).
Proof. vm_compute;reflexivity. Qed.
End Qa3U.
Module Qsb.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qa6 QuX QbZ.
Import QaF QA6.
Lemma YKS:YaEE YE 3 YwR=Some 95.
Proof. vm_compute;reflexivity. Qed.
End Qsb.
Module FrameIterationWork.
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
Import Qbb QwU QT Qax QU Qaa QaA Qao QaB QN QQ QdF Qam QaI QaN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qhm Qa1 QaL QZ Qa6 QoC Qe8 Qzj Qzo QuX Qc2 QgS Qbd Qek Qlk QbZ.
Import QaF Qqx QcG QcR Qab QbB QbT Qsb QaZ.
Definition YR:=match Yh guestFn_run_frames with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition Ybo:=match YR with Dec _ _ _(Seq _ p)=>p|_=>panLang.Skip end.
Definition YaX {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))s.
Lemma YPR {F} (s t:state 64 F)p q k:evaluate(Seq p q,s)=(None,t) ->source_work YE(Seq p q)s=Some k ->exists u j h,evaluate(p,s)=(None,u) /\ source_work YE p s=Some j/\ evaluate(q,u)=(None,t) /\ source_work YE q u=Some h/\ k=1+j+h.
Proof.
intros E W;destruct(Ya2 _ _ _ _ E)as(u&P&Q).
rewrite YaR in W;cbn[work_layer]in W;rewrite P,<-!YaR in W.
destruct(YaB YE p s)as(j&J),(YaB YE q u)as(h&H).
rewrite J,H in W;injection W as<-;exists u,j,h;repeat split;assumption|| (change(1+(j+h)=1+j+h);lia).
Qed.
Lemma Yai1 {F} (s t:state 64 F)k:Ya s(strlit "done")(n2w 0) ->evaluate(Ybo,s)=(None,t) ->source_work YE Ybo s=Some k ->t=s/\ k=5.
Proof.
intros D E W;cbv[Ybo YR Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaR in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite D;reflexivity);rewrite Off in E,W end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|injection W as<-;reflexivity].
Qed.
Lemma YUb {F} (s t:state 64 F):evaluate(Yz,s)=(None,t) ->exists b:word 8,eval s Yaq=Some(ValWord(w2w b)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E.
destruct(eval s Yaq)as[v|]eqn:V;[|discriminate E].
assert(ByteVal:forall a,eval s(LoadByte a)=Some v ->exists b:word 8,v=ValWord(w2w b)).
{ intro a;cbn[eval];destruct(eval s a)as[[[p]| | ]|];try discriminate;destruct(mem_load_byte _ _ _ _)as[b|];try discriminate;intros[= <-];eexists;reflexivity. }
destruct(ByteVal _ V)as(b& ->);exists b;reflexivity.
Qed.
Lemma Yai2 {F} (s t:state 64 F)k:code s=Yi ->evaluate(Yz,s)=(None,t) ->source_work YE Yz s=Some k ->FLOOKUP(locals t)(strlit "done")=FLOOKUP(locals s)(strlit "done").
Proof.
intros C E W;destruct(YUb s t E)as(b&B).
destruct(Yg2 _ _ _ _ C B E W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- reflexivity.
- destruct(YBE _ _ _ _ _ Handler H)as(vs&pc&ls&sh&rv&fin&n&_&_&_&_& -> &_).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YlZ {F} (s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k -> ((exists mid u j,evaluate(YeC,YaX s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yj mid=Yj s/\ evaluate(Ybo,mid)=(None,u) /\ source_work YE Ybo mid=Some j/\ Yj t=Yj u/\ (k=12+j \/k=19+j \/k=31+j)) \/ (exists pc u(b:word 8)j,let entry:=Ybj(YaX s)pc in eval s(Ybb(strlit "ev")0)=Some pc/\ eval entry Yaq=Some(ValWord(w2w b)) /\ evaluate(Yz,entry)=(None,u) /\ source_work YE Yz entry=Some j/\ Yj t=Yj u/\ k=36+j)).
Proof.
intros C E W.
destruct(Yahw _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YPR _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(Yahx _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- left;exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(k=2+(1+j+h))in K;lia.
- right;destruct(YUb _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yai2(Ybj(YaX s)pc)u n C Call N).
unfold Ybj,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcU,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(Yai1 last fin h Dl Finish H)as(-> & ->).
exists pc,u,byte,n;split;[exact Pc|split;[exact Byte|split;[exact Call|split;[exact N|split;[reflexivity|]]]]].
change(k=2+(1+(28+n)+5))in K;lia.
Qed.
End FrameIterationWork.
Module Qa4.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa1 Qa6 QuX Qek QbZ.
Import QcG Qab.
Import FrameIterationWork QfR QaR.
Definition Yai3 {F} (p:prog 64):=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBb r.
Fixpoint handler_flow(depth:nat) (p:prog 64):bool:=if falls_through p then true else match depth with O=>false|S d=>match p with|Dec _ _ _ q=>handler_flow d q|Seq a b|If _ a b=>handler_flow d a&&handler_flow d b|Call(Some(None,Some(_,(_,handler))))_ _=>handler_flow d handler|_=>false end end.
Lemma Yai4 {F} tag key h f args: @Yai3 F h -> @Yai3 F(Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
- destruct(negb _)in E;injection E as<- _;exact I.
- destruct(bool_decide _)in E;[|injection E as<- _;exact I].
destruct(FLOOKUP _ _)in E;[|injection E as<- _;exact I];destruct(_&&_)%bool in E;[exact(IH _ _ _ E)|injection E as<- _;exact I].
Qed.
Lemma Yai5 {F} depth p:handler_flow depth p=true -> @Yai3 F p.
Proof.
revert p;induction depth as[|d IH];intros p H;cbn[handler_flow]in H;destruct(falls_through p)eqn:Flow;try discriminate H;try exact(YiD p Flow).
destruct p;try discriminate H.
- intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IH _ H _ _ _ R).
- apply Bool.andb_true_iff in H as(A&B);intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[res|]u]eqn:R;[injection E as<- _;exact(IH _ A _ _ _ R)|exact(IH _ B _ _ _ E)].
- apply Bool.andb_true_iff in H as(A&B);intros st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _)in E;[exact(IH _ A _ _ _ E)|exact(IH _ B _ _ _ E)].
- destruct o as[[[dst|] [[tag[key h]]|]]|];try discriminate H;apply Yai4;exact(IH _ H).
Qed.
Lemma Yai6 {F}:@Yai3 F YR.
Proof. apply(Yai5 16);vm_compute;reflexivity. Qed.
Definition Yar:exp 64:=Cmp NotEqual(Var Local(strlit "go")) (Const(n2w 0)).
Definition Yb9:prog 64:=While Yar YR.
Inductive frame_trace {F}:state 64 F ->state 64 F ->N ->Prop:= |frames_finished s:eval s Yar=Some(ValWord(n2w 0)) ->frame_trace s s 4|frames_stepped s u t j rest:Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,u) ->source_work YE YR(dec_clock s)=Some j ->frame_trace u t rest ->frame_trace s t(4+(j+rest)).
Lemma Yai7 {F} (s t:state 64 F)r k:evaluate(Yb9,s)=(r,t) ->source_work YE Yb9 s=Some k ->YaBb r/\ (r=None ->frame_trace s t k).
Proof.
remember(clock s)as fuel eqn:Rank;revert s t r k Rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s t r k ->E W.
unfold Yb9 in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
destruct(eval s Yar)as[[[w]| | ]|]eqn:Guard;try solve[injection E as<- <-;split;[exact I|discriminate]].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W.
- apply bool_decide_spec in Z;subst w;injection E as<- <-;injection W as<-;split;[exact I|intros _;apply frames_finished;exact Guard].
- destruct(clock s=?0)eqn:Clock;[injection E as<- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct(evaluate(YR,dec_clock s))as[[v|]u]eqn:Run.
{ pose proof(Yai6 _ _ _ Run)as Exit;destruct v;try contradiction;injection E as<- <-;split;try exact I;discriminate. }
cbn[negb andb Ykp]in W;rewrite<-YaR in W.
destruct(YaB YE YR(dec_clock s))as(j&J).
destruct(YaB YE Yb9 u)as(rest&H).
fold Yb9 in W;rewrite J,H in W;injection W as<-.
pose proof(evaluate_clock _ _ _ _ Run)as Less;cbn[clock dec_clock set_clock]in Less;apply N.eqb_neq in Clock.
destruct(IH(clock u)ltac:(lia)u t r rest eq_refl E H)as(Exit&Rec);split;[exact Exit|intro NoneR].
apply(frames_stepped s u t j rest);[unfold Yan;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact J|exact(Rec NoneR)].
Qed.
Import QxY.
Theorem Yai8 {F} (s t:state 64 F)rv k:evaluate(Yh guestFn_run_frames,s)=(Some(panSem.Return rv),t) ->source_work YE(Yh guestFn_run_frames)s=Some k ->exists fin j,frame_trace(set_var(strlit "go")(ValWord(n2w 1))s)fin j/\ Yj t=Yj fin/\ k=5+j.
Proof.
intros E W.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u& [= <-] &Body& ->).
destruct(Y2w _ _ _ _ _ _ _ _ E W)as(v&u' &n& [= <-] &Body' &N&K).
rewrite Body in Body';injection Body' as<-.
assert(NoReturn:forall(a b:state 64 F)x,evaluate(Yb9,a)<>(Some(panSem.Return x),b)).
{ intros a b x R;destruct(YaB YE Yb9 a)as(g&G);exact(proj1(Yai7 a b _ g R G)). }
destruct(YaaY _ _ _ _ _ _ NoReturn Body N)as(fin&j&h&Loop&J&End&H& ->).
exists fin,j;split;[exact(proj2(Yai7 _ _ _ j Loop J)eq_refl)|].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _<-.
split;[reflexivity|rewrite YaR in H;injection H as<-;change(k=2+(1+(j+2)))in K;lia].
Qed.
  End Qa4.
Module QbY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qdc Qak Qap Qaz Qaj QbZ QN QU QT QJ QY QaR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yi8:=Yh guestFn_execute_block.
Definition tx_guard:exp 64:=Cmp Less(loc "i") (loc "ntx").
Definition YLs:prog 64:=Call(Some(None,None))(strlit "process_transaction")[loc "tx";loc "i"].
Definition Yai9:prog 64:=Assign Local(strlit "i") (increment(strlit "i")(n2w 1)).
Definition scaled_index:exp 64:=Panop Mul[loc "i";Const(n2w 16)].
Definition decode_args:list(exp 64):=[panLang.Load One(Op Add[loc "ptxs";scaled_index]);panLang.Load One(Op Add[loc "ptxs";scaled_index;Const(n2w 8)])].
Definition YaiA:=Seq Skip(Seq YLs(Seq Skip Yai9)).
Definition YdI:=DecCall(strlit "tx")One(strlit "decode_transaction")decode_args YaiA.
Definition Yet:=While tx_guard YdI.
Definition YfC:=match declaration_named(strlit "ptxs")Yi8 with|Some(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>Skip end.
Definition YaiB(p:prog 64):=match p with|Seq(While _(DecCall _ _ f _ _))_=>bool_decide(f=strlit "decode_transaction") |_=>false end.
Lemma YaiC {F} (s t:state 64 F)k:code s=Yi ->evaluate(YLs,s)=(None,t) ->source_work YE YLs s=Some k ->exists(entry z:state 64 F)ret j,evaluate(Yaf,entry)=(Some(panSem.Return ret),z) /\ memaddrs entry=memaddrs s/\ Yx entry=Yx s/\ Yx t=Yx z/\ code entry=Yi/\ source_work YE Yaf entry=Some j/\ reached YLs s Yaf entry/\ k=3+j.
Proof.
intros C E W;unfold YLs in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yaf,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yaf,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(YaB YE Yaf entry)as(j&J);rewrite J in W.
destruct(negb _)in E;[discriminate E|];injection E as<-.
assert(Enter:entry_call s(strlit "process_transaction") [loc "tx";loc "i"]Yaf ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
assert(R:reached YLs s Yaf entry)by(eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Enter)]).
exists entry,z,v,j;split;[exact B|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact C|];split;[exact J|];split;[exact R|];injection W as<-;change(3+(j+0)=3+j);lia.
Qed.
Lemma YaiD {F} (s t:state 64 F)k:code s=Yi ->evaluate(YaiA,s)=(None,t) ->source_work YE YaiA s=Some k ->exists(entry z:state 64 F)ret j,evaluate(Yaf,entry)=(Some(panSem.Return ret),z) /\ memaddrs entry=memaddrs s/\ Yx entry=Yx s/\ Yx t=Yx z/\ code entry=Yi/\ source_work YE Yaf entry=Some j/\ reached YaiA s Yaf entry/\ k=12+j.
Proof.
intros C E W;unfold YaiA in E,W.
assert(Sk:forall u:state 64 F,evaluate(Skip,u)=(None,u))by(intro u;rewrite evaluate_eqn;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaR in W;cbn[work_layer]in W;rewrite Sk in W.
destruct(evaluate(YLs,s))as[[r|]u]eqn:Call;[discriminate E|].
rewrite Sk in W;rewrite<-YaR in W.
destruct(YaB YE YLs s)as(j&J);rewrite J in W.
destruct(YaiC _ _ _ C Call J)as(entry&z&ret&h&B&EntryDom&InMem&OutMem&Code&H&Rc& ->).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E;cbn[Yai9 evaluate_body]in E.
destruct(eval u _)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
assert(CallReached:reached YaiA s YLs s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _(Sk s))]|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ CallReached Rc)as EntryReached.
exists entry,z,ret,h;repeat(split;[assumption|]);injection W as<-;change(1+(1+(1+((3+h)+(1+(1+4)))))=12+h);lia.
Qed.
Definition YaiE:=YE YdI+12.
Theorem YaiF {F} (s t:state 64 F)k:code s=Yi ->evaluate(YdI,s)=(None,t) ->source_work YE YdI s=Some k ->exists(decode decode_end entry z:state 64 F)tx ret d j,evaluate(Yh guestFn_decode_transaction,decode)=(Some(panSem.Return tx),decode_end) /\ source_work YE(Yh guestFn_decode_transaction)decode=Some d/\ memaddrs entry=memaddrs s/\ memaddrs decode=memaddrs s/\ code decode=code s/\ Yx decode=Yx s/\ Yx entry=Yx decode_end/\ Yx t=Yx z/\ evaluate(Yaf,entry)=(Some(panSem.Return ret),z) /\ code entry=Yi/\ source_work YE Yaf entry=Some j/\ reached YdI s Yaf entry/\ k=YaiE+d+j.
Proof.
intros C E W;unfold YdI in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(decode:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_decode_transaction,decode))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
lazymatch type of E with context[evaluate(YaiA,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YaiA,cont))as[o u]eqn:T;injection E as -> <-.
destruct(YaB YE(Yh guestFn_decode_transaction)decode)as(d&D);rewrite D in W.
destruct(YaB YE YaiA cont)as(h&H);rewrite H in W.
assert(Cc:code cont=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ B);exact C).
destruct(YaiD _ _ _ Cc T H)as(entry&last&ret&j&Run&EntryDom&InMem&OutMem&Code&J&Rc& ->).
assert(Me:memaddrs entry=memaddrs s)by(rewrite EntryDom;exact(proj1(evaluate_invariants _ _ _ _ B))).
assert(Enter:entry_call s(strlit "decode_transaction")decode_args(Yh guestFn_decode_transaction)ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh,Rt.
assert(Cont:reached YdI s YaiA cont)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact B|exact Sh|exact Rt]]).
pose proof(reached_trans _ _ _ _ _ _ Cont Rc)as EntryReached.
exists decode,z,entry,last,v,ret,d,j;repeat(split;[assumption||reflexivity|]);injection W as<-;change(YE YdI+(d+(12+j))=YaiE+d+j);unfold YaiE;lia.
Qed.
Import Qa4 QfR.
Lemma YaiG {F}:@Yai3 F YdI.
Proof. apply(Yai5 16);vm_compute;reflexivity. Qed.
  Inductive block_transactions {F}:state 64 F ->state 64 F ->list N ->list N ->Prop:= |transactions_finished s:eval s tx_guard=Some(ValWord(n2w 0)) ->block_transactions s s[] [] |transactions_stepped(s u t decode dz entry z:state 64 F)tx ret d j decoded processed:Yan tx_guard s=true ->evaluate(YdI,dec_clock s)=(None,u) ->evaluate(Yh guestFn_decode_transaction,decode)=(Some(panSem.Return tx),dz) ->source_work YE(Yh guestFn_decode_transaction)decode=Some d ->memaddrs entry=memaddrs s ->memaddrs decode=memaddrs s ->code decode=code s ->Yx decode=Yx s ->Yx entry=Yx dz ->Yx u=Yx z ->evaluate(Yaf,entry)=(Some(panSem.Return ret),z) ->code entry=Yi ->source_work YE Yaf entry=Some j ->reached YdI(dec_clock s)Yaf entry ->block_transactions u t decoded processed ->block_transactions s t(d::decoded) (j::processed).
Definition loop_total decoded processed:=4+(4+YaiE)*N.of_nat(List.length decoded)+fold_right N.add 0 decoded+fold_right N.add 0 processed.
Lemma YaiH {F} (s t:state 64 F)r k:code s=Yi ->evaluate(Yet,s)=(r,t) ->source_work YE Yet s=Some k ->YaBb r/\ (r=None ->exists decoded processed,block_transactions s t decoded processed/\ k=loop_total decoded processed).
Proof.
remember(clock s)as fuel eqn:Rank;revert s t r k Rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s t r k ->C E W.
unfold Yet in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
destruct(eval s tx_guard)as[[[w]| | ]|]eqn:Guard;try solve[injection E as<- <-;split;[exact I|discriminate]].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W.
- apply bool_decide_spec in Z;subst w;injection E as<- <-;injection W as<-;split;[exact I|intros _;exists[],[];split;[constructor;exact Guard|reflexivity]].
- destruct(clock s=?0)eqn:Clock;[injection E as<- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct(evaluate(YdI,dec_clock s))as[[v|]u]eqn:Run.
{ pose proof(YaiG _ _ _ Run)as Exit;destruct v;try contradiction;injection E as<- <-;split;try exact I;discriminate. }
cbn[negb andb Ykp]in W;rewrite<-YaR in W.
destruct(YaB YE YdI(dec_clock s))as(j&J).
destruct(YaB YE Yet u)as(rest&H).
fold Yet in W;rewrite J,H in W;injection W as<-.
pose proof(evaluate_clock _ _ _ _ Run)as Less;cbn[clock dec_clock set_clock]in Less;apply N.eqb_neq in Clock.
destruct(IH(clock u)ltac:(lia)u t r rest eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)E H)as(Exit&Rec);split;[exact Exit|intro NoneR].
destruct(YaiF(dec_clock s)u j C Run J)as(decode&dz&entry&z&tx&ret&d&h&D&DW&EntryDom&Dom&DecCode&Begin&Middle&End&Tx&Code&TW&EntryReached& ->).
destruct(Rec NoneR)as(decoded&processed&Tail&Cost).
exists(d::decoded),(h::processed);split.
+econstructor;[unfold Yan;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact D|exact DW|exact EntryDom|exact Dom|exact DecCode|exact Begin|exact Middle|exact End|exact Tx|exact Code|exact TW|exact EntryReached|exact Tail].
+change(4+((YaiE+d+h)+rest)=loop_total(d::decoded) (h::processed));rewrite Cost;unfold loop_total;cbn[List.length fold_right];rewrite Nat2N.inj_succ;nia.
Qed.
End QbY.
Module Qba.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import QbY Qdx QhC QOd QfA QJ.
Open Scope N_scope.
Definition YaiI {F}:state 64 F ->N:=Y3K(strlit "ptxs") (strlit "i")16 1.
Lemma YaiJ {F} (s u:state 64 F) :memaddrs s=ordinaryDomain ->evaluate(YdI,dec_clock s)=(None,u) ->YaiI u<YaiI s.
Proof.
intros Dom Run.
set(base:=strlit "ptxs");set(key:=strlit "i").
assert(Read:Ya9f YdI=Some(false,indexed_address base key 16))by reflexivity.
destruct(Ya9g _ _ _ _ _ _ Read Run(or_introl eq_refl))as(v&V).
destruct(Ya7K _ _(dec_clock s)_ Dom V)as(w&A&Inside).
destruct(Ya7I _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
pose proof(Yhx base YdI 0 eq_refl(dec_clock s)p P)as B.
pose proof(Yhx key YdI 1 eq_refl(dec_clock s)i I)as J.
rewrite Run,(proj1 WORD_ADD_0)in B;rewrite Run in J.
unfold YaiI,Y3K;fold base key.
rewrite(YuZ _ _ _ _ _ 16 B J),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A.
apply Ya25;[split;reflexivity||discriminate|exact Inside].
Qed.
Lemma YbJ {F} root(s:state 64 F)p t:reached root s p t ->memaddrs t=memaddrs s.
Proof.
intro R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact(proj1(evaluate_invariants _ _ _ _ E))end.
Qed.
Definition YaiK:=(heapEnd-sourceBase+15)/16.
Lemma YaiL {F} (s:state 64 F):YaiI s<=YaiK.
Proof.
unfold YaiI,Y3K,YaiK.
destruct(eval s _)as[[[w]| | ]|];try lia.
unfold Yxq;apply N.Div0.div_le_mono;lia.
Qed.
Example transaction_capacity_value:YaiK=1944059871.
Proof. vm_compute;reflexivity. Qed.
End Qba.
Module Qa3V.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qmg QbQ.
Open Scope N_scope.
Import Qa0V Qbf QT.
Import Ast.
Definition YaiM:=Ya9d++map strlit["decode_access_list";"decode_authorizations";"decode_transaction_rlp";"decode_transaction"].
Definition decoder_table:=fold_left Yu6 YaiM(affine_prices 1).
Import panLang.
Import panSem.
Import QJ QbY.
Definition decode_price:=307582133172611052218743750397653797825150868645448723979938973624843983916836140109856866405671066.
Lemma YaiN {F}:@Yds F(YaN decoder_table).
Proof.
unfold decoder_table;generalize(@YWz F 1);generalize(affine_prices 1).
induction YaiM as[|f fs IH];intros m Env;cbn[fold_left];[exact Env|apply IH,YKD,Env].
Qed.
End Qa3V.
Module QAH.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qa3C Qa3V Qbf QbR QbQ Qpn QN QT.
Open Scope N_scope.
Definition YaiO(m:YoJ)f:YoJ:=match FLOOKUP Yi f with Some(_,(body,_))=>match Yade(YaN m)body with Some price=>m|+ (f,price)|None=>m end|None=>m end.
Definition YaiP:=map strlit["decode_access_list";"decode_authorizations";"decode_blob_hashes";"decode_transaction_rlp";"decode_transaction"].
Definition YaiQ:=fold_left YaiO YaiP decoder_table.
Lemma YaiR {F} m f: @Yds F(YaN m) ->List.In f YaiP -> @Yds F(YaN(YaiO m f)).
Proof.
intros Env InF;unfold YaiO.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|exact Env].
destruct(Yade(YaN m)body)as[n|]eqn:Q;[|exact Env].
apply(Ylu m f ps body sh n Env D).
unfold YaiP in InF;cbn[map List.In]in InF.
destruct InF as[<- | [<- | [<- | [<- | [<- | []]]]]].
all:lazymatch type of D with FLOOKUP Yi(strlit ?key)=_=>let decl:=lazymatch key with| "decode_access_list"=>constr:(guestFn_decode_access_list) | "decode_authorizations"=>constr:(guestFn_decode_authorizations) | "decode_blob_hashes"=>constr:(guestFn_decode_blob_hashes) | "decode_transaction_rlp"=>constr:(guestFn_decode_transaction_rlp) | "decode_transaction"=>constr:(guestFn_decode_transaction)end in assert(Body:body=Yh decl)by(let project:=constr:(fun row:option(list(mlstring*shape)*(prog 64*shape))=>match row with Some(_, (p,_))=>p|None=>Skip end)in change(project(Some(ps,(body,sh)))=Yh decl);rewrite<-D;vm_compute;reflexivity);subst body end.
1-3:eapply Yadg;[exact Env|auto|exact Q].
all:refine(YBK _ _ Env _ _ _ Q);unfold Yh;cbn[guestFn_decode_transaction_rlp guestFn_decode_transaction panLang.body loop_obligations];repeat split.
Qed.
Lemma YaiS {A B:Type} (step:A->B->A) (P:A->Prop) (selected:list B) : (forall a b,P a ->List.In b selected ->P(step a b)) ->forall xs a,(forall b,List.In b xs ->List.In b selected) ->P a ->P(fold_left step xs a).
Proof.
intros S xs;induction xs as[|x xs IH];intros a Sub H;[exact H|].
cbn[fold_left];apply IH;[intros b Member;apply Sub;right;exact Member|apply S;[exact H|apply Sub;left;reflexivity]].
Qed.
Definition YaiT:=3416181482492218807043679984839084058151677260038763581040568869306845348784890.
Local Opaque YaiQ YaN YaiT.
Local Transparent YaiT.
End QAH.
Module QBq.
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
Import QT Qa01 Qbf QpF Qb4 Qap QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import QbQ.
Import panProps.
Import Qtv QqJ Qa00.
Local Opaque evaluate Yi.
Import QaR Qaz Qap QbZ Qa32 Qa33 Qmg Qbf.
Definition YaiU:=map strlit["trap_with";"alloc";"ssz_fail";"ssz_split_var_list";
"decode_bytes_list";"ssz_check_offsets";"ssz_fixed_list_count";"decode_payload";"decode_requests";"decode_stateless_input"].
Definition YaiV:=fold_left Yu6 YaiU FEMPTY.
Import Qa39 QAH.
Definition YaiW {F}:@Yds F(YaN YaiV):=YaiS Yu6(fun m=>@Yds F(YaN m))YaiU(fun a b H _=>YKD a b H)YaiU FEMPTY(fun b H=>H)YaK0.
Definition YaiX:=match YadJ with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition decoder_call_price:=14554481074156836243531.
Example decoder_call_quote:Ydp(YaN YaiV)YaiX=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((YE Y6n+1823)+(YE YadJ+(Yab9+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->Qb4.Ybr s(Yh guestFn_decode_host_input)mapped_host_price.
Proof.
intros M Dom;change(Yh guestFn_decode_host_input)with(Seq Y6n YadJ).
apply Yr7.
- apply YaXC;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
intros r t k;exact(Yab0(set_locals ls(dec_clock s))r t k M).
- intros mid A;pose proof(YI _ _ _ _ A M)as Mm;destruct(evaluate_invariants _ _ _ _ A)as(_&Sh&_).
unfold YadJ;apply YaKp with(post:=fun _=>True);[exact Mm| |].
+intros ps p ret ls D;rewrite input_blob_decl in D;injection D as<- <- <-;split;[|auto].
exact(YabA(set_locals ls(dec_clock mid))Mm(eq_trans Sh Dom)).
+intros u ls Mu _ r t k;exact(Yeg _ YaiW _ _ decoder_call_quote(set_locals ls u)r t k Mu).
Qed.
End QBq.
Module QAC.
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
Import QaY QU QT Qbf QpF Qb4 Qap QQ QN QbQ QlO Qtv QqJ Qbt Qls QvU QcW QkR QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Lemma YaiY {F} key sh f args tail a b(s:state 64 F) (post:panSem.v 64 ->state 64 F ->Prop) :mapped s -> (forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->let entry:=set_locals ls(dec_clock s)in Qb4.Ybr entry body a/\ forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) ->post v u) -> (forall(u:state 64 F)v,mapped u ->post v u ->Qb4.Ybr(set_var key v(set_locals(locals s)u))tail b) ->Qb4.Ybr s(DecCall key sh f args tail) (YE(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaB YE callee_body entry)as[j J];rewrite J in W;lazymatch entry with set_locals ?ls _=>destruct(call ps body ret ls eq_refl)as[paid returns]end;pose proof(paid res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaB YE tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as<-;lia.
Qed.
Definition YaiZ:=YaK4(YaK4 FEMPTY(strlit "st_le32")) (strlit "st_le64").
Lemma Yaia {F}:@Yds F(YaN YaiZ).
Proof. repeat apply YaK6;exact YaK0. Qed.
Definition Yaib:=scan_site_quote(YaN YaiZ)serializer.
Definition Yaic:=loop_prices YE(Yh guestFn_output_write).
Example output_prices_checked:(Yaib,Yaic)=(Some 531,Some(9,17)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yaid {F} (s:state 64 F)src len w:mapped s ->eval s len=Some(ValWord w) ->let site:=discard "output_write" [src;len]in Qb4.Ybr s site(YE site+(9+17*w2n w)).
Proof.
intros M Len site;apply YaXC;intros vs b ls sh Args L.
cbn[OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s src)as[v|];[|discriminate Args];injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(proj1 output_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros r t k E Nt W.
lazymatch type of W with source_work _ _ ?st=Some k=>set(entry:=st)in*end.
pose proof(Ya0R entry w eq_refl)as Clock.
pose proof(YaEB YE _ _ _ entry k(f_equal snd output_prices_checked)W)as Bound.
change(clock entry<=w2n w+clock(snd(evaluate(Yh guestFn_output_write,entry))))in Clock.
nia.
Qed.
Definition Yaie:=discard "output_write" [local_arg "out";increment(strlit "n")(n2w 1)].
Definition Yaif args st halt a b:=YE(DecCall(strlit "n")One(strlit "serialize_result")args(Ya1c st halt))+ (531+(1+(a+(1+((YE Yaie+(9+17*44))+b))))).
Lemma Yaig {F} args st halt a b:Ydp Yta st=Some a ->counter_effect(strlit "n")st=Some 0 ->Ydp Yta halt=Some b -> @Yb7 F YE(DecCall(strlit "n")One(strlit "serialize_result")args(Ya1c st halt)) (Yaif args st halt a b).
Proof.
intros S Keeps H s r t k M;apply YaiY with(post:=fun v _=>v=ValWord(n2w 43));[exact M| |].
- intros ps p sh ls D;rewrite(proj2 output_code_lookup)in D;injection D as<- <- <-;split.
+intros o u j;exact(YaXK _ Yaia _ _(f_equal fst output_prices_checked) (set_locals ls(dec_clock s))o u j M).
+intros v u;exact(Ya1Z _ _ serializer_result _ u v).
- intros u v Mu ->;unfold Ya1c;apply Yr7.
+intros o last j;exact(Yeg _ Yvz _ _ S(set_var(strlit "n")(ValWord(n2w 43))(set_locals(locals s)u))o last j Mu).
+intros z R;pose proof(YI _ _ _ _ R Mu)as Mz.
lazymatch type of R with evaluate(_,?start)=_=>assert(N:Ya start(strlit "n")(n2w 43))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(Yp1 _ _ _ Keeps start _ N)as Preserve end.
rewrite R,(proj1 WORD_ADD_0)in Preserve.
apply YGr;[exact Mz| |exact(@Yeg F _ Yvz _ _ H)].
exact(Yaid z _ _(n2w 44)Mz(Ybg _ _ _(n2w 1)Preserve)).
Qed.
Definition Yaih:=Yaif[local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)] (fst(fst Ya1b)) (snd Ya1b) (YE(fst(fst Ya1b)))8.
Lemma Yaii {F}:@Yb7 F YE Ya1a Yaih.
Proof. exact(@Yaig F[local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)] (fst(fst Ya1b)) (snd Ya1b)5 8 eq_refl eq_refl eq_refl). Qed.
Definition Yaij:=Yaif(fst(fst Ya1e)) (snd(fst Ya1e)) (snd Ya1e) (YE(snd(fst Ya1e)))8.
Lemma Yaik {F}:@Yb7 F YE Ya1d Yaij.
Proof. exact(@Yaig F(fst(fst Ya1e)) (snd(fst Ya1e)) (snd Ya1e)5 8 eq_refl eq_refl eq_refl). Qed.
End QAC.
Module QmF.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbZ Qap QbR QT QQ.
Open Scope N_scope.
Import QJ.
Section Regions.
Variable marks:prog 64->option N.
Variable loop:exp 64->prog 64->option N.
Variable callee:mlstring->option N.
Fixpoint region_quote(p:prog 64) :=match marks p with Some n=>Some n|None=>YiK(YE p) (match p with|Dec _ _ _ b=>region_quote b|Seq a b=>YnW(region_quote a) (region_quote b) |If _ a b=>Yyj N.max(region_quote a) (region_quote b) |DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>YnW(callee f) (region_quote b) |panLang.Call _ f _=>callee f|While g b=>loop g b|_=>Some 0 end)end.
Lemma Y2t {F} valid safe(step:forall p(s:state 64 F)q u,safe p=true ->mapped s ->valid p s ->child_run p s q u ->valid q u):YaN1 valid callee ->forall p n,region_checks valid marks p ->context_checks valid safe loop p ->region_quote p=Some n ->YCV valid p n.
Proof. apply(YaN3 valid safe step marks loop callee region_quote);intros[];reflexivity. Qed.
End Regions.
Fixpoint marked_regions(marks:prog 64->option N) (p:prog 64) :list(prog 64*N) :=match marks p with Some n=>[(p,n)]|None=>match p with|Seq a b|If _ a b=>marked_regions marks a++marked_regions marks b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>marked_regions marks b|_=>[]end end.
Lemma YRW {F} (valid:prog 64->state 64 F->Prop)marks:forall p,(forall q n,In(q,n) (marked_regions marks p) ->YCV valid q n) ->region_checks valid marks p.
Proof.
fix IH 1;intros p;destruct p;cbn[marked_regions region_checks];destruct(marks _)eqn:M;intros All;try solve[apply All;left;reflexivity|exact I|apply IH,All|split;apply IH;intros;apply All,in_or_app;auto].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH,All.
Qed.
End QmF.
Module Qd9.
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
Import QT Qbf Qb4 Qap QQ QN QbQ Qke QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QBq QAC Qmg QAH QsI.
Definition Yail:=map strlit["mem_init";"trap_with";"alloc";"sha256_init";"keccak_init";"ssz_init";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init";"heap_mark";"heap_release";"evm_init";"st_be32";"bswap64";"st_be64";"addr_from_words";"fork_init"].
Definition Yaim:=fold_left Yu6 Yail FEMPTY.
Definition Yain {F}:@Yds F(YaN Yaim):=YaiS Yu6(fun m=>@Yds F(YaN m))Yail(fun a b H _=>YKD a b H)Yail FEMPTY(fun b H=>H)YaK0.
Definition Yaio {F} p n:=forall s:state 64 F,mapped s ->sh_memaddrs s=sharedDomain ->Qb4.Ybr s p n.
Fixpoint fine_prefix(fuel:nat)prices(p:prog 64):option N*prog 64:=match fuel,p with S d,Seq a b=>let '(n,tail):=fine_prefix d prices b in(YiK 1(YnW(Ydp prices a)n),tail) |_,_=>(Some 0,p)end.
Definition Yaip:=fine_prefix 14(YaN Yaim) (Yh guestFn_main).
Definition Yaiq:=3262348592921021522241898629782.
Example checked_startup_prefix:Yaip=(Some Yaiq,Ya1n).
Proof. vm_compute;reflexivity. Qed.
Definition caught_decode_price:=YE Yga+(mapped_host_price+Yaih).
Lemma caught_decoder_work {F}:@Yaio F Yga caught_decode_price.
Proof.
intros s M D;apply YaKi;[exact M| |exact Yaii].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)))by(vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _<- _;exact(mapped_host_decoder_work(set_locals ls(dec_clock s))M D).
Qed.
End Qd9.
Module Qa3W.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaB QbB QO9 QvT QPd QPn QPe.
Open Scope N_scope.
Fixpoint find_swap(p:prog 64):option(prog 64):=match p with|Dec k _ _ q=>if bool_decide(k=strlit "t")then Some p else find_swap q|DecCall _ _ _ _ q|While _ q=>find_swap q|Seq a b=>match find_swap a with Some s=>Some s|None=>find_swap b end|_=>None end.
Definition Yair dst src:prog 64:=Assign Local(strlit dst) (Var Local(strlit src)).
Definition Yais:=Dec(strlit "t")One(Var Local(strlit "r0")) (Seq(Yair "r0" "r1")(Seq(Yair "r1" "t")(Seq(Yair "t" "s0") (Seq(Yair "s0" "s1")(Seq(Yair "s1" "tmp")(Yair "tmp" "t")))))).
Import QaZ.
Local Opaque evaluate.
Lemma Yait {F} dst src w(s t:state 64 F):Ya s(strlit src)w ->evaluate(Yair dst src,s)=(None,t) ->t=set_var(strlit dst)(ValWord w)s.
Proof. intros W E;destruct(YcZ _ _ _ _ E)as(v&Read& ->);change(FLOOKUP(locals s)(strlit src)=Some v)in Read;rewrite W in Read;congruence. Qed.
Ltac swap_lookup:=unfold Ya in*;cbn[set_var upd_locals locals set_locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity.
Lemma Yaiu {F} (s t:state 64 F)a b x y temp:Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")temp ->evaluate(Yais,s)=(None,t) ->Ya t(strlit "r0")b/\Ya t(strlit "r1")a/\Ya t(strlit "s0")y/\ Ya t(strlit "s1")temp/\Ya t(strlit "tmp")x/\ memory t=memory s.
Proof.
intros A B X Y Tmp E;destruct(YdW _ _ _ _ _ _ E)as(v&u&V&Steps& ->).
change(FLOOKUP(locals s)(strlit "r0")=Some v)in V;rewrite A in V;injection V as<-.
repeat lazymatch type of Steps with evaluate(Seq(Yair ?dst ?src) ?tail,?st)=(None,?last)=>let mid:=fresh "mid" in let Step:=fresh "Step" in let Tail:=fresh "Tail" in destruct(Ya2 _ _ _ _ Steps)as(mid&Step&Tail);clear Steps;rename Tail into Steps;let w:=lazymatch src with "r1"=>constr:(b)|"t"=>constr:(a)|"s0"=>constr:(x)|"s1"=>constr:(y)|"tmp"=>constr:(temp)end in let L:=fresh in assert(L:Ya st(strlit src)w)by swap_lookup;rewrite(Yait dst src w st mid L Step)in Steps;clear Step L end.
lazymatch type of Steps with evaluate(Yair ?dst ?src,?st)=(None,u)=>let L:=fresh in assert(L:Ya st(strlit src)x)by swap_lookup;rewrite(Yait dst src x st u L Steps)end.
unfold Ya,YcU;cbn[locals set_locals];repeat split;rewrite FLOOKUP_pan_res_var_thm;cbn[locals set_var upd_locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Yaiv {F} (s:state 64 F)base:=match highest_slot s base 13 with Some j=>j+1|None=>0 end.
Lemma Yaiw {F} (s:state 64 F)base cutoff:YXQ s base cutoff ->Yaiv s base<=cutoff.
Proof.
intros High;unfold Yaiv;pose proof(YaVJ s base 13)as Spec.
destruct(highest_slot s base 13)as[d|];[destruct Spec as(Small&Nonzero&_)|lia].
change(d<13)in Small;destruct(N.lt_ge_cases d cutoff);[lia|];exfalso;apply Nonzero;intros k K;apply High;lia.
Qed.
Lemma Yaix {F} (s:state 64 F)base n:n<13 -> ~Y1s s base n ->n<Yaiv s base.
Proof.
intros Small NZ;unfold Yaiv;pose proof(YaVJ s base 13)as Spec.
destruct(highest_slot s base 13)as[d|].
- destruct Spec as(_&_&High);destruct(N.le_gt_cases n d);[lia|];contradiction(NZ(High n ltac:(change(d<n<13);lia))).
- exact(False_rect _(NZ(Spec n Small))).
Qed.
Lemma Yaiy {F} (s:state 64 F)base n v:Y1j s base n v ->Yaiv s base<=n.
Proof.
intros[(_&Zero)|(d&Smaller&_&_&High)].
- pose proof(Yaiw _ _ _ Zero);lia.
- pose proof(Yaiw _ _ _ High);lia.
Qed.
Definition YYe {F} (s:state 64 F):=match FLOOKUP(locals s)(strlit "r1")with|Some(Val(Word b))=>Yaiv s b|_=>0 end.
Lemma Yaiz {F} (s t:state 64 F)base:memory s=memory t ->Yaiv s base=Yaiv t base.
Proof.
intro Mem;unfold Yaiv;assert(E:forall n,highest_slot s base n=highest_slot t base n).
{ induction n;[reflexivity|];cbn[highest_slot];destruct(decide(Y1s s base(N.of_nat n)))as[Es|Ns], (decide(Y1s t base(N.of_nat n)))as[Et|Nt];try congruence.
- exfalso;apply Nt;intros k K;specialize(Es k K);unfold Yuv in Es|-*;rewrite<-Mem;exact Es.
- exfalso;apply Ns;intros k K;specialize(Et k K);unfold Yuv in Et|-*;rewrite Mem;exact Et. }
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
Import QT QN QU QaB QbB QvT.
Open Scope N_scope.
Import Qa2b Qa2c Qa2U QcG QaO QaZ Qa3W.
Local Opaque evaluate Yi.
Lemma Yaj0 {F} (s t:state 64 F)dst shift n ret addr:code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "s")(n2w shift) ->Ya s(strlit "db")(n2w n) ->shift+n<13 -> (forall j,j<13 ->YaUM dst addr j) ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C A S Db Cap Away E.
set(P:=fun(_:N)(u:state 64 F)=>code u=Yi/\ Ya u(strlit "a")dst/\ Ya u(strlit "s")(n2w shift) /\ memory u addr=memory s addr).
assert(Start:P 0(set_var(strlit "i")(ValWord(n2w 0))s)).
{ unfold P,Ya;cbn[set_var upd_locals set_locals locals code];try rewrite !FLOOKUP_UPDATE;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i")(n2w i) ->P i u ->evaluate(snd YLo,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Le Idx(Cod&Ptr&Sh&Keep)Run;unfold P.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cod)|].
split;[unfold Ya;rewrite(Ybf(strlit "a") (snd YLo)eq_refl _ _ _ Run Logic.I);exact Ptr|].
split;[unfold Ya;rewrite(Ybf(strlit "s") (snd YLo)eq_refl _ _ _ Run Logic.I);exact Sh|].
rewrite<-Keep;exact(YaUO(dec_clock u)v dst shift i Cod Ptr Sh Idx Run addr(Away(shift+i)ltac:(lia))). }
destruct(YaUY n P s t ret ltac:(lia)Db Start Step E)as(last& (_&_&_&K) &Mem);rewrite Mem;exact K.
Qed.
Import asm.
Import lemmas.
Import extra.
Import QaA Qj4.
Definition Yaj1:prog 64:=panLang.Call(Some(None,None))(strlit "fq_poly_submul") [Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]].
Lemma Yaj2 {F} (s t:state 64 F)tmp j addr:code s=Yi ->Ya s(strlit "tmp")tmp ->Ya s(strlit "j")(n2w j) ->j<13 -> (forall i,i<13 ->YaUM tmp addr i) ->evaluate(Yaj1,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tmp,Idx in Args.
destruct(FLOOKUP(locals s)(strlit "s1"))as[s1|],(FLOOKUP(locals s)(strlit "qj"))as[qj|];try discriminate Args;injection Args as<-.
assert(Sub:(n2w 12-n2w j:word 64)%w=n2w(12-j))by(replace 12 with((12-j)+j)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring).
assert(Decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb[One;One;One;One]);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>refine(Yaj0 entry mid tmp j(12-j)ret addr C eq_refl eq_refl _ ltac:(lia)Away Body)end.
change(Some(@ValWord 64(n2w 12-n2w j)%w)=Some(ValWord(n2w(12-j))));rewrite Sub;reflexivity.
Qed.
Import QfI.
Fixpoint find_j_loop(p:prog 64):option(prog 64):=match p with|While(Cmp asm.Lower(Var Local k)_)b=>if bool_decide(k=strlit "j")then Some p else find_j_loop b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>find_j_loop b|Seq a b=>match find_j_loop a with Some q=>Some q|None=>find_j_loop b end|_=>None end.
Definition Yaj3:=Cmp asm.Equal(Var Local(strlit "qz")) (panLang.Const(n2w 0)):exp 64.
Definition Yaj4:=Cmp asm.Lower(Var Local(strlit "j")) (panLang.Const(n2w 13)):exp 64.
Definition Yaj5:=panLang.Assign Local(strlit "j") (Op asm.Add[Var Local(strlit "j");panLang.Const(n2w 1)]):prog 64.
Definition update_body:=Dec(strlit "qj")(Comb[One;One;One;One]) (panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "q");Panop Mul[Var Local(strlit "j");panLang.Const(n2w 32)]])) (DecCall(strlit "qz")One(strlit "u256_is_zero") [Var Local(strlit "qj")] (Seq(If Yaj3 Yaj1 panLang.Skip)Yaj5)).
Lemma Yaj6 {F} (s t:state 64 F)tmp j addr:code s=Yi ->Ya s(strlit "tmp")tmp ->Ya s(strlit "j")(n2w j) ->j<13 -> (forall i,i<13 ->YaUM tmp addr i) ->evaluate(update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away E.
destruct(YdW _ _ _ _ _ _ E)as(val&z&Read&Bind& ->).
destruct(Yhp _ _ _ _ _ _ _ Bind)as(vs&b&ls&rt&zero&mid&last&Args&Look&Test&Tail& ->).
lazymatch type of Test with evaluate(_,?entry)=_=>set(st:=entry)in*end.
change(code(set_var(strlit "qj")val s))with(code s)in Look;rewrite C in Look.
assert(Mid:memory mid=memory s).
{ pose proof(@YtZ F 2(strlit "u256_is_zero")eq_refl vs b ls rt Look st mid _ C Test)as P;exact(f_equal fst P). }
lazymatch type of Tail with evaluate(_,?entry)=_=>set(cont:=entry)in*end.
assert(Cc:code cont=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
assert(D:Ya cont(strlit "tmp")tmp/\ Ya cont(strlit "j")(n2w j))by(unfold cont,Ya;cbn[locals upd_locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as(T&J);destruct(Ya2 _ _ _ _ Tail)as(u&Guard&Inc).
destruct(YcZ _ _ _ _ Inc)as(v&_& ->);change(memory u addr=memory s addr);rewrite<-Mid.
change(memory u addr=memory cont addr).
destruct(Yq9 _ _ _ _ Guard)as[(w&_&_&Step)| ->];[exact(Yaj2 _ _ _ _ _ Cc T J Cap Away Step)|reflexivity].
Qed.
Import QcW Qa2d.
Theorem Yaj7 {F} (s t:state 64 F)tmp addr:code s=Yi ->Ya s(strlit "tmp")tmp ->(forall i,i<13 ->YaUM tmp addr i) ->evaluate(While Yaj4 update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t Fuel C Tmp Away E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yaj4)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as<-;reflexivity].
assert(NZ:w<>n2w 0)by(intro Z;subst w;discriminate Active).
destruct(lower_true _ _ _ _ G NZ)as(index&upper&Idx& [= <-] &Less).
change(w2n index<13)in Less;pose proof Idx as J;rewrite<-(n2w_w2n index)in J.
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(update_body,dec_clock s))as[[res|]mid]eqn:Step.
{ pose proof(YiD update_body eq_refl _ _ _ Step);destruct res;contradiction||discriminate E. }
assert(Keep:Ya mid(strlit "tmp")tmp)by(unfold Ya;rewrite(Ybf(strlit "tmp")update_body eq_refl _ _ _ Step Logic.I);exact Tmp).
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
rewrite(IH(clock mid)ltac:(lia)mid t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep Away E).
exact(Yaj6(dec_clock s)mid tmp(w2n index)addr C Tmp J Less Away Step).
Qed.
Corollary Yaj8 {F} (s t:state 64 F)tmp base:code s=Yi ->Ya s(strlit "tmp")tmp ->YBw tmp base ->evaluate(While Yaj4 update_body,s)=(None,t) ->forall j k,j<13 ->k<4 ->Yuv t base j k=Yuv s base j k.
Proof.
intros C T Apart Loop j k J K;apply(Yaj7 _ _ tmp _ C T);[|exact Loop].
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
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1z Qa2P Qa2Y Qa6 QfR Qa0c.
Import byte alignment.
Import QPe QPf Qbt Qap Qaz QlO QbZ.
Lemma Yaj9 {F} key: @Yb7 F YE(YaVM key) (YE(YaVM key)+YaPo 13).
Proof.
intros s r t k M E Nt W;unfold YaVM in W,E;rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
cbn[extra.OPT_MMAP eval]in E,W;destruct(FLOOKUP(locals s)key)as[ptr|];[|injection W as<-;change(4<=4+YaPo 13);vm_compute;discriminate||reflexivity].
assert(D:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),D in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W;match type of W with context[if(?a&& ?b)%bool then _ else _]=>destruct(a&&b)%bool end;[|injection W as<-;change(4<=4+YaPo 13);vm_compute;discriminate||reflexivity].
destruct(clock s=?0);[injection W as<-;change(4<=4+YaPo 13);vm_compute;discriminate||reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?body,?st)]=>set(entry:=st)in*;destruct(evaluate(body,entry))as[out u]eqn:B;destruct(YaB YE body entry)as[h H];rewrite H in W end.
assert(Ok:out<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
assert(Nn:Ya entry(strlit "n") (n2w 13))by reflexivity.
pose proof(YaPp entry(n2w 13)M Nn out u h B Ok H)as Cost.
destruct out as[res|];[destruct res|];injection W as<-;change(YE(YaVM key)+(h+0)<=YE(YaVM key)+YaPo 13).
all:change(h<=YaPo 13)in Cost;lia.
Qed.
Definition YajA:=panLang.Store YaVV(Var Local(strlit "cf")).
Definition YajB:=match division_iteration with Dec _ _ _ bind=>bind|_=>panLang.Skip end.
Definition YajC:=YE(YaVM(strlit "r0"))+YaPo 13.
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
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B Qft QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qft Qa1z Qh0 Qa2P Qa2Y Qa6 QfR Qa0c.
Import byte alignment.
Import QPe QaN QPf Qa2u Qbf Qap Qaz Qb4 QQ QbQ QlO QqJ QbZ Qa3Y Qtv QpF.
Definition YajD:=option_map(fun mul=>(1+operand_steps YaVT)+(YE YajB+(mul+ (1+(YE YajA+(1+((YE YaVP+44027)+YajC))))))) (YaN YyT(strlit "fq_mul")).
Lemma YajE {F} (s:state 64 F)n price:YajD=Some price ->n<13 ->mapped s ->Ya s(strlit "d1") (n2w n) ->Qb4.Ybr s division_iteration price.
Proof.
unfold YajD;destruct(YaN YyT(strlit "fq_mul"))as[mul|]eqn:Mq;[|discriminate];intros[= <-]Cap M D1.
set(rest:=1+(YE YajA+(1+((YE YaVP+44027)+YajC)))).
refine(YaPe(strlit "top")Yht YaVT YajB s(YE YajB+(mul+rest))_).
intros v V Shape;set(st:=set_var(strlit "top")v s).
refine(YaPY st(strlit "cf")Yht(strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")] (Seq YajA division_tail)mul rest M _).
intros vs p ls sh Args Look entry.
assert(Decl:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",Yht);(strlit "b",Yht)],(Yh guestFn_fq_mul,Yht)))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code st)with(code s)in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
split;[intros r t k;exact(@YY2 F _ _ _ _ _ Decl Mq entry r t k M)|].
intros ret u Run;set(mid:=set_var(strlit "cf")ret(set_locals(locals st)u)).
assert(Mu:mapped mid)by exact(YI _ entry u _ Run M).
apply(Yr7 mid YajA division_tail(YE YajA) (1+((YE YaVP+44027)+YajC))).
- intros r t k;exact(@Yeg F Yta Yvz YajA _ eq_refl mid r t k Mu).
- intros z Store;assert(Mz:mapped z)by exact(YI _ mid z _ Store Mu).
assert(Dz:Ya z(strlit "d1") (n2w n)).
{ unfold Ya;rewrite(proj1(Ybm _ _ _ _ Store));unfold mid,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact D1. }
apply YGr;[exact Mz|exact(YaXD z n Mz Cap Dz)|exact(@Yaj9 F(strlit "r0"))].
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
Import Qa24 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1z Qa2P Qa2Z Qa2Y Qa6 QaO QcG QfR Qa2d Qa0c.
Import byte alignment.
Import QPd.
Import QPe QPf QQ QcG Qa2v QbZ.
Lemma YajF {F} (s:state 64 F)base a b v:a<=b ->Y1j s base a v ->Y1j s base b v.
Proof. intros Le[Z|(d&D&E&NZ&H)];[left;exact Z|right;exists d;split;[lia|auto]]. Qed.
Lemma YajG {F} (s:state 64 F)d n:d<13 ->n<13 ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->eval s YSI=Some(ValWord(if n<=?d then n2w 1 else n2w 0)).
Proof.
intros D Nn L R;cbn[YSI eval];rewrite L,R;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 d);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N d) (Z.of_N n)),(N.leb_spec n d);lia||reflexivity.
Qed.
Lemma YajH {F} (s:state 64 F)n:n<13 ->Ya s(strlit "d0") (n2w 0-n2w 1)%w ->Ya s(strlit "d1") (n2w n) ->eval s YSI=Some(ValWord(n2w 0)).
Proof.
intros Nn L R;cbn[YSI eval];rewrite L,R;cbn[word_cmp ValWord];rewrite word_lt_Zs.
change(Zs(n2w 0-n2w 1:word 64)%w)with(-1)%Z;unfold Zs;rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(-1) (Z.of_N n));[reflexivity|lia].
Qed.
Theorem YajI {F} (s t:state 64 F)dst src qb n lead inverse value:n<13 ->lead<Yh0 ->YaUF lead inverse ->YBw dst src ->YBw qb dst ->YBw qb src ->YaX6 s dst src qb n lead inverse ->FLOOKUP(locals s)(strlit "d0")=Some value ->Y1j s dst 13 value ->evaluate(While YSI division_iteration,s)=(None,t) ->YaX6 t dst src qb n lead inverse/\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ Y1j t dst n v.
Proof.
intros Cap Lb Inv Apart Qd Qs;remember(clock s)as fuel eqn:Fuel;revert s value Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as(M&D&S&Q&D1&LX&Lead&Rd&Rs&Ac).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct Cert as[(-> &Zero)|(d&Db& -> &NZ&High)].
- rewrite(YajH s n Cap D0 D1)in E;change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead(conj Rd(conj Rs Ac)))))))))|eexists;split;[exact D0|left;auto]].
- rewrite(YajG s d n Db Cap D0 D1)in E;destruct(N.leb_spec n d)as[Active|Exit].
2:{ change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead(conj Rd(conj Rs Ac)))))))))|exists(ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(YiD division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction||discriminate E. }
destruct(YaVa(dec_clock s)u dst src qb d n lead inverse(proj1 M)D S Q D0 D1 LX Inv(conj Active Db)Lead Lb Rd Rs Apart Qd Qs Ac High Run)as(v&V&Next&Du&Su&Lu).
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u v eq_refl);[|exact V|apply(YajF u dst d 13 v);[lia|exact Next]|exact E].
split;[exact(YI _ _ _ _ Run M)|].
repeat match goal with|- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybf key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybf(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|split;[exact Du|split;[exact Su|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_);unfold YzN;rewrite Dom;exact Ac.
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
Import QT QN QU QaB QO9 QvT QPn QPf.
Open Scope N_scope.
Import QaO QPf QaZ Qa3W.
Local Opaque evaluate Yi.
Import Qa3X Qrl Qbb Qa2d Qaa.
Import lemmas.
Import extra.
Import QaA.
Definition YajJ:=panLang.Call(Some(None,None))(strlit "memcpy") [Var Local(strlit "tmp");Var Local(strlit "s0");Const(n2w 416)]:prog 64.
Definition YajK:=Seq YajJ(Dec(strlit "j")One(Const(n2w 0)) (Seq(While Yaj4 update_body)Yais)).
Fixpoint after_division(p:prog 64):option(prog 64):=match p with|Seq(While(Cmp _(Var Local k) (Var Local l))_)q=>if bool_decide(k=strlit "d0") &&bool_decide(l=strlit "d1")then Some q else after_division q|Seq a b=>match after_division a with Some q=>Some q|None=>after_division b end|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>after_division q|_=>None end.
Definition YMe(a b:word 64):=w2n a+416<=w2n b \/w2n b+416<=w2n a.
Lemma YajL {F} (s t:state 64 F)tmp base:code s=Yi ->Ya s(strlit "tmp")tmp ->w2n tmp+416<dimword 64 ->w2n base+416<dimword 64 ->YMe tmp base ->evaluate(YajJ,s)=(None,t) ->forall j k,j<13 ->k<4 ->Yuv t base j k=Yuv s base j k.
Proof.
intros C T Room Broom Sep E j k J K;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args.
destruct(FLOOKUP(locals s)(strlit "s0"))as[src|];[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite C,D in Look. destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YX7 st mid tmp 416 ret eq_refl eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Body)as Copy end.
apply Copy;rewrite Yo by lia;unfold YMe in Sep;lia.
Qed.
Definition YajM {F} (s t:state 64 F)base:=forall j k,j<13 ->k<4 ->Yuv t base j k=Yuv s base j k.
Lemma YajN {F} (s t:state 64 F)base:YajM s t base ->Yaiv t base=Yaiv s base.
Proof.
intro Cells;unfold Yaiv.
assert(E:forall n,(n<=13)%nat ->highest_slot t base n=highest_slot s base n).
{ induction n;intro B;[reflexivity|];cbn[highest_slot].
assert(L:N.of_nat n<13)by lia.
destruct(decide(Y1s t base(N.of_nat n)))as[T|T],(decide(Y1s s base(N.of_nat n)))as[S|S];try reflexivity;try solve[apply IHn;lia].
- exfalso;apply S;intros k K;rewrite<-(Cells _ _ L K);exact(T k K).
- exfalso;apply T;intros k K;rewrite(Cells _ _ L K);exact(S k K). }
rewrite E by lia;reflexivity.
Qed.
Theorem YajO {F} (s t:state 64 F)a b x y tmp:code s=Yi ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->w2n tmp+416<dimword 64 ->evaluate(YajK,s)=(None,t) ->Ya t(strlit "r0")b/\Ya t(strlit "r1")a/\Ya t(strlit "s0")y/\ Ya t(strlit "s1")tmp/\Ya t(strlit "tmp")x/\ (forall base,w2n base+416<dimword 64 ->YMe tmp base ->YajM s t base).
Proof.
intros C A B X Y Tmp Room E;destruct(Ya2 _ _ _ _ E)as(v&Copy&Decl).
destruct(YdW _ _ _ _ _ _ Decl)as(j&z& [= <-] &Tail& ->).
set(st:=set_var(strlit "j") (ValWord(n2w 0))v)in*.
destruct(Ya2 _ _ _ _ Tail)as(u&Loop&Swap).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact C).
assert(Loc:forall k,framed k(While Yaj4 update_body)=true ->k<>strlit "j" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Fr Diff;rewrite(Ybf _ _ Fr _ _ _ Loop Logic.I);unfold st;cbn[locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Same|_];[congruence|];exact(Ybf k YajJ eq_refl _ _ _ Copy Logic.I). }
assert(U:Ya u(strlit "r0")a/\Ya u(strlit "r1")b/\Ya u(strlit "s0")x/\Ya u(strlit "s1")y/\Ya u(strlit "tmp")tmp).
{ unfold Ya;repeat split;rewrite Loc by(reflexivity||discriminate);assumption. }
destruct U as(Au&Bu&Xu&Yu&Tu);destruct(Yaiu _ _ _ _ _ _ _ Au Bu Xu Yu Tu Swap)as(A' &B' &X' &Y' &T' &Mem).
repeat split;try solve[eapply Ycy;[discriminate|assumption]].
intros base R Sep i k I K;change(Yuv z base i k=Yuv s base i k).
unfold Yuv at 1;rewrite Mem;fold(Yuv u base i k).
assert(Tst:Ya st(strlit "tmp")tmp).
{ unfold Ya,st;cbn[locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybf(strlit "tmp")YajJ eq_refl _ _ _ Copy Logic.I);exact Tmp. }
assert(D:YBw tmp base)by(apply YaUa;unfold YMe in*;lia).
rewrite(Yaj8 st u tmp base Cv Tst D Loop i k I K).
exact(YajL s v tmp base C Tmp Room R Sep Copy i k I K).
Qed.
Import Qa2i.
Definition YL6:=Seq(While YSI division_iteration)YajK.
Lemma YajP {F} (s t:state 64 F)base:YajM s t base ->YTq s base ->YTq t base.
Proof.
intros Same Valid i I;destruct(Valid i I)as(x&Slot&Bound);exists x;split;[|exact Bound].
exact(YaUb s t base i x(fun k K=>Same i k I K)Slot).
Qed.
End Qa3b.
Module Qa3c.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3b Qa2v QPe Qa2u QbQ QfO.
Open Scope N_scope.
Abbreviation rotate_quote:= (YmB(YaN YyT)2 YajK).
Lemma YajQ {F} (s:state 64 F)base v:FLOOKUP(locals s)(strlit "d0")=Some v ->Y1j s base 13 v ->exists fuel,YaX7 s base fuel.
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
Import QT QPf.
Open Scope N_scope.
Import Ast.
Import QmF QJ Qa3b Qa2u QbQ.
Definition YFn:=match first_while(Yh guestFn_fq12_inv)with Some(While _ b)=>b|_=>Skip end.
Definition YajR(p:prog 64):option N:=match p with|Seq(While(Cmp _(Var Local a)(Var Local b))_)_=>if bool_decide(a=strlit "d0") &&bool_decide(b=strlit "d1")then Some 46612724385215 else None|_=>None end.
Abbreviation euclid_pass_quote:= (region_quote YajR(fun _ _=>None) (YaN YyT)YFn).
Definition pass_cost:=12250165209153784684497018476009841210141.
Lemma YajS {F} (valid:prog 64->state 64 F->Prop)p:context_checks valid(fun _=>true)(fun _ _=>None)p.
Proof.
revert p;fix rec 1;intro p;destruct p;cbn[context_checks];split;try reflexivity;try exact Logic.I;try apply rec;try solve[split;apply rec|intros;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];cbn;try apply rec;exact Logic.I.
Qed.
Local Opaque region_quote YaN YyT YFn YL6.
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
Import QN Qap Qe7 QaR.
Open Scope N_scope.
Import mlstring.
  Definition YajT(p:prog 64) :=match p with Call _ f[] |DecCall _ _ f[]_=>Some f|_=>None end.
Definition YajU f:N:=match FLOOKUP Yi f with|Some(_, (p,_)) =>match YajT p with None=>1|Some _=>0 end|None=>0 end.
Definition YajV(p:prog 64) :=match YajT p with None=>2|Some f=>YajU f end.
Fixpoint paired_body(p:prog 64) :bool:=match p with|Tick=>false|Seq a b|If _ a b=>paired_body a&&paired_body b|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>paired_body b|_=>true end.
Local Opaque Yi.
Local Opaque YajU YajV YE evaluate.
  Section Simulation.
Context {F:Type}.
End Simulation.
Definition clock_quote fine:= (3*fine)/4.
End Qa3e.
Module QAX.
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
Import QN Qap Qe7 QaR Qaz.
Open Scope N_scope.
Fixpoint segment_base(p:prog 64):N:=YE p+match p with|Seq x y=>segment_base x+segment_base y|If _ x y=>N.max(segment_base x)(segment_base y) |Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>segment_base q|_=>0 end.
Fixpoint loop_maximum(p:prog 64):N:=match p with|Seq x y|If _ x y=>N.max(loop_maximum x)(loop_maximum y) |Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>loop_maximum q|While _ q=>N.max(YE p+segment_base q) (loop_maximum q) |_=>0 end.
Local Abbreviation rate:=13580.
Fixpoint segments_ok(p:prog 64):bool:=match p with|Seq x y|If _ x y=>segments_ok x&&segments_ok y|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>segments_ok q|While _ q=>(YE p+segment_base q<=?rate)&&segments_ok q|_=>true end.
Definition function_ok(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(_,(_, (p,_))):=fn in segments_ok p&& (segment_base p<=?rate).
Example guest_segments_checked:List.forallb function_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YajW fs f args p sh:List.forallb function_ok fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(args,(p,sh)) ->segments_ok p=true/\ segment_base p<=rate.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:A;[|discriminate].
intros[= ->];apply ALOOKUP_In in A;apply List.in_rev in A;rewrite List.forallb_forall in H.
specialize(H _ A);apply Bool.andb_true_iff in H as[Ok B];split;[exact Ok|apply N.leb_le,B].
Qed.
Lemma YajX f args p sh:FLOOKUP Yi f=Some(args,(p,sh)) ->segments_ok p=true/\ segment_base p<=rate.
Proof. exact(YajW(functions guestAst)f args p sh guest_segments_checked). Qed.
Local Opaque Yi guestAst.
Lemma YajY {F} (s:state 64 F)f(vs:list(panSem.v 64))p ls rt:code s=Yi ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->segments_ok p=true/\ segment_base p<=rate.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP Yi f)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- _<-].
exact(YajX f args q sh L).
Qed.
Local Opaque evaluate Yi YE.
Section Work.
Context {F:Type}.
Definition YajZ(f:@subrun F)p:=forall(st:state 64 F)k,segments_ok p=true ->code st=Yi ->f p st=Some k ->k+rate*clock(snd(evaluate(p,st)))<=segment_base p+rate*clock st.
Lemma Yaja lower:(forall p,YajZ lower p)->forall p,YajZ(work_layer YE lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try solve[cbn[work_layer]in W;injection W as<-;lazymatch goal with|-context[evaluate(?q,?state0)]=>destruct(evaluate(q,state0))as[outcome_ final_]eqn:E;pose proof(evaluate_clock _ _ _ _ E)end;cbn[segment_base snd];lia].
all:lazymatch type of W with work_layer _ _ ?q _=_=>assert(Own:YE q<=segment_base q)by(cbn[segment_base];lia)end.
all:pose proof V as Whole;cbn[segments_ok]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:try match type of V1 with(_<=?_)=true=>apply N.leb_le in V1 end.
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(try injection W as<-;cbn[snd];cbn[segment_base];lia).
destruct(work_layer YE lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cbn[snd clock set_locals]in*;cbn[segment_base];lia.
- destruct(work_layer YE lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cbn[segment_base];lia.
+destruct(work_layer YE lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cbn[segment_base];lia.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cbn[snd];cbn[segment_base];lia).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer YE lower q t)eqn:A; [|discriminate W];match goal with IH:YajZ _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cbn[segment_base];lia.
- unfold Yan in W. destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cbn[snd];cbn[segment_base];lia).
destruct(negb(bool_decide _)); [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia|apply N.eqb_neq in Z].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer YE lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C. change(n+rate*clock t<=segment_base p+rate*(clock st-1))in C.
destruct r as[[]|];cbn[Ykp]in W;try solve[injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as Tail;cbn[segment_base]in Tail;injection W as<-;cbn[segment_base];lia.
- unfold YgT in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia|apply N.eqb_neq in Z].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(YajY _ _ _ _ _ _ M L)as[valid credit].
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. change(n+rate*clock t<=segment_base body+rate*(clock st-1))in C.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V;try solve[injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia].
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cbn[snd clock set_kvar set_var set_global upd_locals set_locals set_globals empty_locals];cbn[segment_base];lia].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cbn[clock set_var upd_locals set_locals]in D;cbn[segment_base];lia.
- unfold YgT in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cbn[snd];cbn[segment_base];lia].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia|apply N.eqb_neq in Z].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(YajY _ _ _ _ _ _ M L)as[valid credit].
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. change(n+rate*clock t<=segment_base body+rate*(clock st-1))in C.
destruct r as[[]|];cbn beta iota in W;try solve[injection W as<-;cbn[snd clock empty_locals set_locals];cbn[segment_base];lia].
destruct(andb _ _); [|injection W as<-;cbn[snd];cbn[segment_base];lia].
match type of W with context[lower ?q ?u] =>destruct(lower q u)as[more|]eqn:B; [|discriminate W];pose proof(low q u _ V(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cbn[snd clock set_var upd_locals set_locals]in*;cbn[segment_base];lia.
Qed.
Theorem Yajb p(s:state 64 F)k:segments_ok p=true ->code s=Yi ->source_work YE p s=Some k ->k+rate*clock(snd(evaluate(p,s)))<=segment_base p+rate*clock s.
Proof.
assert(H:forall d p,YajZ(Ybr YE d)p).
{ induction d;apply Yaja;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Work.
End QAX.
Module Qdd.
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
Import QT Qap QN Qbt QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QAX QeI Qmg QA5.
Import list.
Definition Yne p ticks:=segment_base p+13580*ticks.
Lemma Yajc {F} p n:segments_ok p=true ->@YtV F p n ->@Yb7 F YE p(Yne p n).
Proof.
intros Checked Budget s r t k M E Nt W;pose proof(Yajb p s k Checked(proj1 M)W)as Bound;rewrite E in Bound;cbn[snd]in Bound;specialize(Budget s r t M E Nt);unfold Yne;lia.
Qed.
Lemma Yajd {F} f args p ret ticks:FLOOKUP Yi f=Some(args,(p,ret)) ->ALL_DISTINCT(List.map fst args)=true -> @Y6V F f ticks ->@Yb7 F YE p(Yne p ticks).
Proof.
intros Decl Distinct Paid;set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi f vs=Some(p,(FEMPTY|++ZIP(List.map fst args,vs),ret))).
{ unfold lookup_code;rewrite Decl,Distinct;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YaKC);rewrite B end;reflexivity. }
apply Yajc;[exact(proj1(YajX f args p ret Decl))|exact(Paid vs _ _ _ L)].
Qed.
Definition Yaje:=Yne(Yh guestFn_htr_new_payload_request)Ya4P.
Lemma Yajf {F}:@Yb7 F YE(Yh guestFn_htr_new_payload_request)Yaje.
Proof.
eapply(Yajd(strlit "htr_new_payload_request") [(strlit "si",One);(strlit "out",One)]_ One);[vm_compute;reflexivity|reflexivity|].
intros vs p ls sh L;apply Ya4R;exact(@Ya4Q F _ _ _ _ L).
Qed.
End Qdd.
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
Import QT Qbf QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QJ.
Definition Yajg(f:mlstring) (price:N) (g:mlstring):=if bool_decide(g=f)then Some price else None.
Definition Yajh child price decl:=normal_quote_using(fun _ _=>None) (Yajg(strlit child)price) (Yh decl).
Lemma Yaji {F} root(s:state 64 F)child child_decl args shape price decl n:FLOOKUP Yi(strlit child)=Some(args,(Yh child_decl,shape)) ->YbY root s(Yh child_decl)price ->Yajh child price decl=Some n ->YbY root s(Yh decl)n.
Proof.
intros D Pay Q;apply(YVZ root s(fun _ _=>None) (Yajg(strlit child)price));[| |exact Q].
- intros f ps p ret k Fn P;unfold Yajg in P;destruct(bool_decide _)eqn:B;[|discriminate P].
apply bool_decide_spec in B;subst f;rewrite D in Fn;injection Fn as _<- _;injection P as<-;exact Pay.
- clear Q D Pay;generalize(Yh decl);fix IH 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply IH|apply IH|intros;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply IH.
Qed.
Theorem Yajj {F} root(s:state 64 F)n:YbY root s(Yh guestFn_run_attempt)n ->YbY root s(Yh guestFn_verify_stateless_new_payload) (n+119).
Proof.
intro Base.
Local Ltac next_wrapper child body caller:=lazymatch goal with Pay:YbY ?root ?s(Yh body) ?cost|- _=>let D:=fresh "Decl" in let Q:=fresh "Quote" in let Next:=fresh "Paid" in assert(D:FLOOKUP Yi(strlit child)=Some([(strlit "si",One)],(Yh body,One)))by(vm_compute;reflexivity);first[assert(Q:Yajh child cost caller=Some(cost+15))by(change(Some(2+(1+((2+(cost+8))+2)))=Some(cost+15));f_equal;lia) |assert(Q:Yajh child cost caller=Some(cost+14))by(change(Some(2+(2+(1+((2+(cost+5))+2))))=Some(cost+14));f_equal;lia)];pose proof(Yaji root s child body _ _ cost caller _ D Pay Q)as Next;clear D Q end.
next_wrapper "run_attempt" guestFn_run_attempt guestFn_attempt_l1.
next_wrapper "attempt_l1" guestFn_attempt_l1 guestFn_attempt_l2.
next_wrapper "attempt_l2" guestFn_attempt_l2 guestFn_attempt_l3.
next_wrapper "attempt_l3" guestFn_attempt_l3 guestFn_attempt_l4.
next_wrapper "attempt_l4" guestFn_attempt_l4 guestFn_attempt_l5.
next_wrapper "attempt_l5" guestFn_attempt_l5 guestFn_attempt_l6.
next_wrapper "attempt_l6" guestFn_attempt_l6 guestFn_attempt_l7.
next_wrapper "attempt_l7" guestFn_attempt_l7 guestFn_verify_stateless_new_payload.
match goal with Paid:YbY _ _(Yh guestFn_verify_stateless_new_payload) ?cost|- _=>replace(n+119)with cost by lia;exact Paid end.
Qed.
End Qa3f.
Module QuU.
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
Import QaY QT Qbf QpF Qap QQ QN QbQ Qls Qke QvU QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QBq QAC Qk3 QJ QmF Qd9 Qa3d.
Lemma reached_prefix_sound {F} root(start:state 64 F)fuel prices:@Yds F prices ->forall p tail a b,fine_prefix fuel prices p=(Some a,tail) ->YbY root start tail b ->YbY root start p(a+b).
Proof.
intro Env;induction fuel as[|d IH];intros p tail a b Q Right.
- injection Q as<- <-;exact Right.
- destruct p;try(injection Q as<- <-;exact Right).
cbn[fine_prefix]in Q;destruct(fine_prefix d prices p2)as[[n|]q]eqn:T;destruct(Ydp prices p1)as[v|]eqn:V;try discriminate Q;injection Q as<- <-.
change(YbY root start(Seq p1 p2) (1+(v+n)+b)).
replace(1+(v+n)+b)with(1+(v+(n+b)))by lia;intros s r t k Reach M;apply Yr7.
+intros o u h;exact(Yeg _ Env _ _ V s o u h M).
+intros mid E o u h;exact(IH _ _ _ _ T Right mid o u h(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ E)) (YI _ _ _ _ E M)).
Qed.
Lemma Yajk {F} root(s:state 64 F)p t:reached root s p t ->sh_memaddrs t=sh_memaddrs s.
Proof.
intros R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_);exact Sh end.
Qed.
Definition main_marks(p:prog 64):option N:=match p with|panLang.Call(Some(_,Some _))_ _=>Some caught_decode_price|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "memzero")then YaXI p else None|DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result")then Some Yaij else None|_=>None end.
Definition main_clear_price:=YE Ya1m+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks Ya1n= [(Ya1m,main_clear_price);(Yga,caught_decode_price);(Ya1d,Yaij)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=if bool_decide(f=strlit "htr_new_payload_request")then Some hash else if bool_decide(f=strlit "verify_stateless_new_payload")then Some verify else YaN Yaim f.
Definition main_tail_quote hash verify:=region_quote main_marks(fun _ _=>None) (main_callees hash verify)Ya1n.
Definition main_tail_fixed:=14554481074157155015782.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change(Some(2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+Yaij))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change caught_decode_price with 14554481074157155013896;change Yaij with 1317.
unfold main_tail_fixed;lia.
Qed.
Definition Yajl h v:=Yaiq+(main_tail_fixed+h+v).
Local Opaque YaN Yaim main_marks caught_decode_price Yaiq mapped_host_price.
Theorem Yajm {F} root(start:state 64 F)hash verify:sh_memaddrs start=sharedDomain ->YbY root start(Yh guestFn_htr_new_payload_request)hash ->YbY root start(Yh guestFn_verify_stateless_new_payload)verify ->YbY root start(Yh guestFn_main) (Yajl hash verify).
Proof.
intros Shared Hash Verify;unfold Yajl;apply(reached_prefix_sound root start 14 _ Yain _ _ _ _ checked_startup_prefix).
apply(Y2t main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Ydy;exact(Yain _ _ _ _ _ D Q).
- apply YRW;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Ydy;intros s r t k M;exact(YaXG s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yajk _ _ _ _ Reach)Shared)r t k).
+apply Ydy,Yaik.
- apply YajS.
- exact(main_tail_affine hash verify).
Qed.
End QuU.
