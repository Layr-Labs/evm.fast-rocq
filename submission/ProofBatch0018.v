From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0001 ProofBatch0002 ProofBatch0017 ProofBatch0013 ProofBatch0012 ProofBatch0003 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module QvD.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY.
Definition YanF:=List.map strlit["lst_new";"htab_new";"bal_init";"state_fresh_tx";"track_ancestor_access";"add_to_bloom";"logs_bloom";"validate_block_access_list_gas_limit";"max"].
Definition YanG:=fold_left Yul YanF YamN.
Definition outside_price f:=match YaW YanG f with Some n=>Some n|None=>Yan5 f end.
Import QbW.
Definition YanH:=List.map strlit["process_unchecked_system_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition YanI:=strlit "$transaction_loop".
Definition YanJ:=List.map strlit["process_unchecked_system_transaction";"process_unchecked_system_transaction";"$transaction_loop";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition YanK:=370039900350725829049161433898367866962774903232904086765344000339461.
Definition YanL f:=if existsb(fun k=>bool_decide(f=k))YanH then Some(0,[f])else option_map Y2r(outside_price f).
Definition YanM(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))YanH then Some(cost f)else outside_price f.
Definition YanN cost:=normal_quote_using(fun _ _=>Some(cost YanI)) (YanM cost)YiU.
Definition YanO cost:=open_value cost(YanK,YanJ).
Lemma YanP:symbolic_loop_quote(fun _ _=>Some(0,[YanI]))YanL YiU=Some(YanK,YanJ).
Proof. vm_compute;reflexivity. Qed.
Lemma named_quote cost f:YT8 cost(Some(0,[f])) (Some(cost f)).
Proof. intros t[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. Qed.
Theorem YanQ cost:YanN cost=Some(YanO cost).
Proof.
refine(Yan0 _ _ _ _ _ _ _ _ _ YanP).
- intros;apply named_quote.
- intro f;unfold YanL,YanM;destruct(existsb _ _);[apply named_quote|apply YamC].
Qed.
Lemma YanR {F}:@Ydt F outside_price.
Proof.
assert(Env:@Ydt F(YaW YanG)).
{ exact(Yahq Yul(fun m=>@Ydt F(YaW m))YanF(fun a b H _=>YJn a b H)YanF YamN(fun b H=>H)YamO). }
intros f args p sh n D;unfold outside_price;destruct(YaW YanG f)eqn:P;[intros[= <-];exact(Env _ _ _ _ _ D P)|exact(YanC _ _ _ _ _ D)].
Qed.
Local Opaque outside_price.
Definition YanS {F} root(start:state 64 F)cost:=forall f args p sh,List.In f YanH ->FLOOKUP Yh f=Some(args,(p,sh)) ->Yb2 root start p(cost f).
Theorem YanT {F} root(start:state 64 F)cost:YanS root start cost ->Yb2 root start Yek(4+cost YanI) ->Yb2 root start YiU(YanO cost).
Proof.
intros Calls Loop;refine(YVu root start(fun _ _=>Some(cost YanI)) (YanM cost)_ YiU _ _(YanQ cost)).
- intros f ps p sh n D;unfold YanM;destruct(existsb(fun k=>bool_decide(f=k))YanH)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply Ye1;exact(YanR _ _ _ _ _ D Q).
- unfold YiU,Yi;cbn[guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply(f_equal(fun o:option N=>match o with Some n=>n|None=>0 end))in H;cbn beta iota in H;subst extra;exact Loop.
Qed.
End QvD.
Module QKE.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qam Qc5 QaN QaY Qhm QU QJ QT Qpb QeY QdU.
Open Scope N_scope.
Definition Y5J:=Yi guestFn_calculate_intrinsic_cost.
Definition YanU:=match declaration_named(strlit "base_regular_gas")Y5J with|Some p=>p|None=>Skip end.
Lemma YanV {F} (s t:state 64 F)ret recipient tokens:Ya s(strlit "recipient_regular_gas")recipient ->Ya s(strlit "total_floor_tokens")tokens ->evaluate(YanU,s)=(Some(panSem.Return ret),t) ->exists regular,ret=panSem.RStruct[regular;ValWord(n2w 0);ValWord(tokens*n2w 16+(n2w 12000+recipient))%w].
Proof.
intros Recipient Tokens Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(base&u&B&Rest&_).
cbn[eval extra.OPT_MMAP]in B;rewrite Recipient in B.
change(Some(ValWord(n2w 12000+(recipient+n2w 0))%w)=Some base)in B.
rewrite(proj1 WORD_ADD_0)in B;injection B as<-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(regular&v&_&Rest' &_).
destruct(returned_decl _ _ _ _ _ _ _ Rest')as(floor&z&Fl&Done&_).
cbn[eval extra.OPT_MMAP locals set_var set_locals]in Fl;rewrite !FLOOKUP_UPDATE in Fl;rewrite Tokens in Fl.
change(Some(ValWord((tokens*n2w 16)+((n2w 12000+recipient)+n2w 0))%w)=Some floor)in Fl.
rewrite(proj1 WORD_ADD_0)in Fl;injection Fl as<-.
apply Yt3 in Done;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Done;rewrite !FLOOKUP_UPDATE in Done.
exists regular;injection Done as<-;reflexivity.
Qed.
 
End QKE.
Module QZA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qam Qa4 Qc5 QaN QJ QU QaY Qgy QT QN QY QcV.
Open Scope N_scope.
Definition YanW off:exp 64:=panLang.Load One(increment(strlit "out") (n2w off)).
Definition YanX:=sub(sub(loc "gas") (YanW 0)) (YanW 56).
Definition YanY:=match declaration_named(strlit "used_before_refund")Yai with|Some(Dec _ _ _ tail)=>tail|_=>Skip end.
Definition YanZ:=Dec(strlit "used_before_refund")One YanX YanY.
Example settlement_path:prefix_target(YaeN "used_before_refund") []Yai=Some YanZ.
Proof. reflexivity. Qed.
Import Q6l Qa3D Qaw.
Lemma Yana {F} (s t:state 64 F)a b p ls sh v:lookup_code Yh(Yad7 false) [ValWord a;b]=Some(p,(ls,sh)) ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->exists w,b=ValWord w.
Proof.
unfold lookup_code;rewrite Yad8.
destruct(_&&_)%bool;[intros[= <- <- <-]E|discriminate].
destruct b as[[w]|xs|name xs];[exists w;reflexivity| |].
all:rewrite evaluate_eqn in E;cbn[Yi guestFn_max body evaluate_body]in E;rewrite fix_clock_evaluate,evaluate_eqn in E;cbn[evaluate_body eval set_locals locals]in E;try rewrite !FLOOKUP_UPDATE in E;discriminate.
Qed.
Lemma Yanb {F} (s t:state 64 F)ret:code s=Yh ->evaluate(YadE charge_tail,s)=(Some(panSem.Return ret),t) ->exists state_gas floor,Ya s(strlit "tx_state_gas_nat")state_gas/\
eval s(RField 2(loc "intrinsic"))=Some(ValWord floor).
Proof.
intros C E.
destruct(Yyx _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Call&_).
unfold YadD in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(sub(loc "used_before_refund") (loc "tx_state_gas_nat")))as[dif|]eqn:D;unfold sub,loc in D;rewrite D in Args;[|discriminate].
destruct(eval s(RField 2(Var Local(strlit "intrinsic"))))as[v|]eqn:Fl in Args;[|discriminate].
injection Args as<-;destruct(Yxh _ _ _ _ D)as(a& ->).
rewrite C in Look;destruct(Yana _ _ _ _ _ _ _ _ Look Call)as(floor& ->).
destruct(Ya8W _ _ _ _ D)as(b&sg&_&Sg&_).
exists sg,floor;auto.
Qed.
 
End QZA.
Module Qzy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QKE Qhm Qam Qc5 QaN Qa4 QJ Qaa QT QN QdU QcV.
Open Scope N_scope.
Definition Yanc:=Yi guestFn_validate_transaction.
Definition validate_tail:=match Yanc with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition return_mark(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Example validated_return:prefix_target return_mark[strlit "ic"]validate_tail=Some(panLang.Return(loc "ic")).
Proof. reflexivity. Qed.
Import QZA Qa3D Q6l QaY Qaw QU Qgy.
Import extra.
Import QY.
End Qzy.
Module QwD.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN.
Definition Yand(update digest cap:N) (other:mlstring->N)f:=if bool_decide(f=YanI)then row_fixed*16667+cap
else if bool_decide(f=strlit "build_mpt_indexed")then Yamx update digest else other f.
End QwD.
Module Qis.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv.
Definition system_helpers:=List.map strlit["htab_new";"state_fresh_tx";"te_new";"msg_new";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"scratch_release";"frame_mem_release"].
Definition system_table:=fold_left Yul system_helpers QNv.access_leaf_table.
Definition Yane:=YaW system_table.
Definition Yanf:=counted_loop_extra Yane 2.
Definition Yang(allowed:list mlstring)f:=if existsb(fun k=>bool_decide(f=k))allowed then Some(0,[f])else option_map Y2r(Yane f).
Definition Yanh(allowed:list mlstring)cost f:=if existsb(fun k=>bool_decide(f=k))allowed then Some(cost f)else Yane f.
Definition request_shape allowed fn:=Yan1 Yanf(Yang allowed) (Yi fn).
Definition Yani:=List.map strlit["process_message_call";"incorporate_tx_into_block"].
Definition check_sites:=[strlit "process_unchecked_system_transaction"].
Definition Yanj:=[strlit "process_checked_system_transaction"].
Definition Yank:=4971464577897956904325267353802505861108327783672033485668820.
Definition Yanl:=4971464577897956904325267353802505861108327783663026656286374.
Definition Yanm:=1242866154889606434550655056883688600822341367964948145268068.
Lemma Yann:request_shape Yani guestFn_process_unchecked_system_transaction=Some(Yank,Yani).
Proof. vm_compute;reflexivity. Qed.
Lemma checked_quote:request_shape check_sites guestFn_process_checked_system_transaction=Some(Yanl,check_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma Yano:request_shape Yanj guestFn_process_general_purpose_requests=Some(Yanm,List.repeat(strlit "process_checked_system_transaction")4).
Proof. vm_compute;reflexivity. Qed.
Lemma Yanp {F}:@Ydt F Yane.
Proof.
exact(Yahq Yul(fun m=>@Ydt F(YaW m))system_helpers(fun a b H _=>YJn a b H)system_helpers QNv.access_leaf_table(fun b H=>H)QNv.Yah4).
Qed.
Lemma Yanq {F} p:@loop_obligations Yanf F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- intros extra Q;unfold Yanf in Q;cbn[counted_loop_extra]in Q.
destruct(normal_quote_using _ Yane p)as[n|]eqn:B;[|discriminate].
exact(YaIZ _ _ _ _ Q(YaIa _ 1 Yanp _ _ B)).
- destruct o as[[dst[[tag[v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque Yane.
Definition Yanr {F} root(start:state 64 F)allowed cost:=forall f args p sh,List.In f allowed ->FLOOKUP Yh f=Some(args,(p,sh)) ->Yb2 root start p(cost f).
Theorem Yans {F} root(start:state 64 F)allowed cost fn profile:Yanr root start allowed cost ->request_shape allowed fn=Some profile ->Yb2 root start(Yi fn) (open_value cost profile).
Proof.
intros Calls Q;refine(YN6 root start Yanf(Yanh allowed cost)_ _ _(Yanq _)_).
- intros f args p sh n D;unfold Yanh;destruct(existsb _ allowed)eqn:E.
+intros[= <-];apply existsb_exists in E as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro V;apply Ye1;exact(Yanp _ _ _ _ _ D V).
- refine(Yan2 _ _ _ _ _ _ _ Q);intro f;unfold Yang,Yanh.
destruct(existsb _ allowed);[|apply YamC].
intros x[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity.
Qed.
Definition Yant message merge:=Yank+message+merge.
Definition Yanu message merge:=Yanl+Yant message merge.
Definition Yanv message merge:=Yanm+4*Yanu message merge.
Ltac Yanw D fn body args result H:=let L:=fresh in assert(L:FLOOKUP Yh(strlit fn)=Some(args,(Yi body,result)))by(vm_compute;reflexivity);rewrite L in D;injection D as _<- _;exact H.
Lemma Yanx {F} root(start:state 64 F)message merge:Yb2 root start(Yi guestFn_process_message_call)message ->Yb2 root start(Yi guestFn_incorporate_tx_into_block)merge ->Yb2 root start(Yi guestFn_process_unchecked_system_transaction) (Yant message merge).
Proof.
intros M B;set(cost:=fun f=>if bool_decide(f=strlit "process_message_call")then message else merge).
assert(Env:Yanr root start Yani cost).
{ intros f ps p sh Mem D;change(strlit "process_message_call"=f \/strlit "incorporate_tx_into_block"=f \/False)in Mem.
destruct Mem as[<-|[<-|[]]].
- change(Yb2 root start p message);Yanw D "process_message_call" guestFn_process_message_call[(strlit "msg",One)]One M.
- change(Yb2 root start p merge);Yanw D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block(@nil(mlstring*shape))One B. }
pose proof(Yans _ _ _ _ _ _ Env Yann)as W.
change(Yb2 root start(Yi guestFn_process_unchecked_system_transaction) (Yank+(message+(merge+0))))in W.
unfold Yant;replace(Yank+message+merge)with(Yank+(message+(merge+0)))by lia;exact W.
Qed.
Lemma Yany {F} root(start:state 64 F)message merge:Yb2 root start(Yi guestFn_process_unchecked_system_transaction) (Yant message merge) ->Yb2 root start(Yi guestFn_process_checked_system_transaction) (Yanu message merge).
Proof.
intro U;set(cost:=fun _:mlstring=>Yant message merge).
assert(Env:Yanr root start check_sites cost).
{ intros f ps p sh[<-|[]]D;Yanw D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)]One U. }
pose proof(Yans _ _ _ _ _ _ Env checked_quote)as W.
change(Yb2 root start(Yi guestFn_process_checked_system_transaction) (Yanl+(Yant message merge+0)))in W.
rewrite N.add_0_r in W;exact W.
Qed.
Theorem Yanz {F} root(start:state 64 F)message merge:Yb2 root start(Yi guestFn_process_message_call)message ->Yb2 root start(Yi guestFn_incorporate_tx_into_block)merge ->Yb2 root start(Yi guestFn_process_general_purpose_requests) (Yanv message merge).
Proof.
intros M B;pose proof(Yany _ _ _ _(Yanx _ _ _ _ M B))as C.
set(cost:=fun _:mlstring=>Yanu message merge).
assert(Env:Yanr root start Yanj cost).
{ intros f ps p sh[<-|[]]D;Yanw D "process_checked_system_transaction" guestFn_process_checked_system_transaction[(strlit "target",One)]One C. }
pose proof(Yans _ _ _ _ _ _ Env Yano)as W.
set(v:=Yanu message merge)in*.
change(Yb2 root start(Yi guestFn_process_general_purpose_requests) (Yanm+(v+(v+(v+(v+0))))))in W.
unfold Yanv;fold v;replace(Yanm+4*v)with(Yanm+(v+(v+(v+(v+0)))))by lia;exact W.
Qed.
End Qis.
Module Qa51.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import Qah QnY Qa2P QGz Qdr Qgd Qa2S.
Definition Yao0 value:N:=if bool_decide(value=YJi)then 0 else 9000.
End Qa51.
Module Qa52.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import Qah QnY Qa2P QGz Qdr Qgd Qa2S Qa0L QbB Qa51.
Lemma Yao1 {F} (s t:state 64 F)rv:evaluate(Yi guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->exists ev before,FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) /\
memory s(ev+n2w 64)%w=panSem.Word before/\ eval s(Ya9(strlit "ev")64)=Some(ValWord before).
Proof.
intro Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(gl&u&Read&_).
change(eval s(Ya9(strlit "ev")64)=Some gl)in Read.
destruct(FLOOKUP(globals s) (strlit "ev"))as[[[ev]|fs|tag fs]|]eqn:E;try solve[unfold Ya9,Yfs in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite E in Read;discriminate Read].
exists ev;destruct(memory s(ev+n2w 64)%w)as[before]eqn:B;exists before;split;[reflexivity|split;[reflexivity|]].
unfold Ya9 in*;cbn[eval]in*;rewrite(YdC s _ ev 64 E)in*;cbn[ValWord]in*.
destruct(is_wf_shape _ _)in*;try discriminate Read;unfold mem_load in*;cbn[mem_load_f]in*.
destruct(classical_dec _)in*;try discriminate Read;rewrite B;reflexivity.
Qed.
Import Qbk Qsk.
End Qa52.
Module Qbp.
Import Base Classical.
Import panLang.
Import panSem.
Import QaN QJ Qat QaE QcS.
Open Scope N_scope.
Fixpoint before_mark(mark:prog 64->bool) (p:prog 64):prog 64:=if mark p then Skip else match p with|Dec k sh e b=>Dec k sh e(before_mark mark b)
|Seq a b=>Seq a(before_mark mark b)
|DecCall k sh f args b=>DecCall k sh f args(before_mark mark b)
|_=>p end.
Lemma before_target mark p:mark p=true ->before_mark mark p=Skip.
Proof. destruct p;intro H;cbn[before_mark];rewrite H;reflexivity. Qed.
Local Opaque evaluate source_work.
 
Theorem Yao2 {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall total suffix,source_work YI p s=Some total ->source_work YI target u=Some suffix ->exists t prefix,evaluate(before_mark mark p,s)=(None,t) /\
source_work YI(before_mark mark p)s=Some prefix/\ total+1=prefix+suffix.
Proof.
intro Path;induction Path as[On|k sh e b s v Off V Sh P IH|a b s mid Off A P IH|k sh f args q s pc ls rt v mid Off Entry Call Sh Rt P IH];intros total suffix W S.
- rewrite(before_target _ _ On);exists u,1;split;[rewrite evaluate_eqn;reflexivity|].
split;[rewrite Ya7;reflexivity|rewrite W in S;injection S as<-;lia].
- cbn[before_mark];rewrite Off.
assert(Test:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact Sh).
destruct(YaL YI b(set_var k v s))as(j&J).
destruct(IH j suffix J S)as(t&h&Run&H&Eq).
rewrite Ya7 in W;cbn[work_layer]in W;rewrite V,Test,<-Ya7 in W.
change(Yji(YI(Dec k sh e b)) (source_work YI b(set_var k v s))=Some total)in W.
rewrite J in W;injection W as<-.
eexists _,(YI(Dec k sh e b)+h);split.
+rewrite evaluate_eqn;cbn[evaluate_body];rewrite V,Test;unfold set_var in Run;rewrite Run;reflexivity.
+split;[rewrite Ya7;cbn[work_layer];rewrite V,Test,<-Ya7;change(Yji(YI(Dec k sh e b)) (source_work YI(before_mark mark b) (set_var k v s))=Some(YI(Dec k sh e b)+h));rewrite H;reflexivity|lia].
- cbn[before_mark];rewrite Off.
destruct(YaL YI a s)as(i&I).
destruct(YaL YI b mid)as(j&J).
destruct(IH j suffix J S)as(t&h&Run&H&Eq).
exists t,(1+(i+h));split.
+rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact Run.
+rewrite Ya7 in W|-*;cbn[work_layer]in W|-*;rewrite A,<-!Ya7,I in W|-*.
rewrite J in W;rewrite H;injection W as<-;change(Some(1+(i+h))=Some(1+(i+h)) /\ 1+(i+j)+1=1+(i+h)+suffix);split;[reflexivity|lia].
- cbn[before_mark];rewrite Off.
destruct Entry as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
assert(Shapes:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
set(entry:=set_locals ls(dec_clock s))in*;set(cont:=set_var k v(set_locals(locals s)mid))in*.
destruct(YaL YI pc entry)as(i&I).
destruct(YaL YI q cont)as(j&J).
destruct(IH j suffix J S)as(t&h&Run&H&Eq).
set(local:=YI(DecCall k sh f args q)).
eexists _,(local+(i+h));split.
+rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Clock,fix_clock_evaluate;fold entry;rewrite Call,Shapes;fold cont;rewrite Run;reflexivity.
+rewrite Ya7 in W|-*;cbn[work_layer]in W|-*;unfold YhX in W|-*;rewrite Args,Look,Clock in W|-*;fold entry in W|-*;rewrite Call,Shapes,I in W|-*;fold cont in W|-*;rewrite J in W;rewrite H;injection W as<-.
change(Some(local+(i+h))=Some(local+(i+h)) /\ local+(i+j)+1=local+(i+h)+suffix);split;[reflexivity|lia].
Qed.
End Qbp.
Module QeD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp QaN Qa4 QJ Qam QZA Qc5 QU QT QN QaY QY Qgy Qxa Qat QaE.
Open Scope N_scope.
Definition transaction_prefix:=before_mark Ym6 Yai.
Example transaction_message_path:prefix_target Ym6[]Yai=Some YcP.
Proof. reflexivity. Qed.
Example message_settlement_site:Yeu=YanZ.
Proof. reflexivity. Qed.
Lemma Yao3 {F} key sh f args q(s t:state 64 F)ret:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate].
rewrite Z in E;discriminate.
Qed.
Lemma YSS {F} key sh f args q root(start s t:state 64 F)out vs body ls rt v z:reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return out),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->reached root start q(set_var key v(set_locals(locals s)z)).
Proof.
intros R E Args Look Call;destruct(Yyx _ _ _ _ _ _ _ _ _ _ R E)as(vs' &b&l&r&val&mid&last&A&L&_&Run&Cont&_).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-.
rewrite Call in Run;injection Run as<- <-;exact Cont.
Qed.
 
End QeD.
Module Qa53.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QGz Qak Qgd Qac Qah QaN QJ Qaa Qa4 QbB Qa52 QY QcV QaY Qa2S.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qdr QeD.
Import asm.
Import QeY QdU Qay.
Definition Yao4 tail:=DecCall(strlit "need")One(strlit "add_sat") [YH8 "access_cost";RField 0(YH8 "x")]
(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YH8 "need"])tail).
Definition Yao5:=If(Cmp Equal(YH8 "warm") (panLang.Const(n2w 0)))
(panLang.Assign Local(strlit "access_cost") (panLang.Const(n2w 3000)))panLang.Skip.
Definition Y2D tail:=Dec(strlit "access_cost")One(panLang.Const(n2w 100)) (Seq Yao5(Yao4 tail)).
Definition Yao6(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "access_cost")|_=>false end.
Definition after_access p:=match find_binding(strlit "need")p with Some(DecCall _ _ _ _(Seq _ tail))=>tail|_=>panLang.Skip end.
Definition Yao7 {F} (p:prog 64) (origin paid next:state 64 F)out before after fee:Prop:=exists(entry last:state 64 F)ev rv,reached p origin(Yi guestFn_charge_gas)entry/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) /\ Yj entry ev 64=panSem.Word before/\
Ya entry(strlit "amount")fee/\ evaluate(Yi guestFn_charge_gas,entry)=(Some(panSem.Return rv),paid) /\
Yj paid ev 64=panSem.Word after/\ w2n after+w2n fee=w2n before/\ 100<=w2n fee/\
Yy next=Yy paid/\ evaluate(after_access p,next)=(Some(panSem.Return out),last).
End Qa53.
Module QNn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QGz Qak QfI Qah Qac QaN Qc5 QcV.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yao8:exp 64:=panLang.RStruct(repeat(Const(n2w 0))4).
Definition Yao9:list(exp 64):=[Yao8;loc "gw";Ya9(strlit "ev")64;Const(n2w 0);Const(n2w 0)].
Definition YaoA:=Call(Some(None,None)) (strlit "charge_gas") [RField 0(loc "mcg")].
Definition YaoB tail:=DecCall(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")Yao9(Seq YaoA tail).
Definition request_site tail:=DecCall(strlit "gw")One(strlit "sat_word") [loc "gasv"] (YaoB tail).
Definition Yty(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "gw")|_=>false end.
Definition YOa(p:prog 64):=match find_binding(strlit "mcg")p with Some(DecCall _ _ _ _(Seq _ tail))=>tail|_=>Skip end.
Definition YaoC f:=let p:=Yi f in prefix_target Yty[]p=Some(request_site(YOa p)).
Example checked_reserve_paths:YaoC guestFn_op_staticcall/\ YaoC guestFn_op_delegatecall.
Proof. split;reflexivity. Qed.
Definition YaoD request left:=FEMPTY|++List.combine(map strlit["value";"gas";"gas_left";"memory_cost";"extra_gas"])
[YJi;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma YaoE request left:lookup_code Yh(strlit "calculate_message_call_gas")
[YJi;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] =Some(Yi guestFn_calculate_message_call_gas,(YaoD request left,Comb[One;One])).
Proof.
unfold lookup_code;assert(D:FLOOKUP Yh(strlit "calculate_message_call_gas")=Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)],
(Yi guestFn_calculate_message_call_gas,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Example reserve_pure:arithmetic_body(arithmetic_function 2) (Yi guestFn_calculate_message_call_gas)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaoF {F} (s t:state 64 F)request left out:code s=Yh ->evaluate(Yi guestFn_calculate_message_call_gas,set_locals(YaoD request left)s)=(Some(panSem.Return out),t) ->exists child,out=panSem.RStruct[ValWord child;ValWord child] /\
w2n child=N.min(w2n request) (w2n left-w2n left/64) /\ Yy t=Yy s.
Proof.
intros C E;set(st:=set_locals(YaoD request left)s)in*.
destruct(YaSf st t left request out C eq_refl eq_refl eq_refl eq_refl E)as(stipend&_&Zero&child& -> &Clamp).
rewrite(Zero eq_refl),(proj1 WORD_ADD_0).
exists child;split;[reflexivity|split;[exact Clamp|]].
exact(YTh _(@Ytn F 2)_ reserve_pure st t _ C E).
Qed.
End QNn.
Module Qa54.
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
Import Ast.
Import QT QU Qak QaG QaL QeY QaY Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YaoG {F} (s t:state 64 F)ev before amount ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->eval s(Ya9(strlit "ev")64)=Some(ValWord before) ->evaluate(Yi guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->exists prior,Yj s ev 184=panSem.Word prior/\ Yj t ev 184=panSem.Word(prior+amount)%w/\ globals t=globals s.
Proof.
intros Ev Amt Gas E;unfold Yi in E;cbn[guestFn_charge_gas body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(gl&u&Loaded&Body& ->).
change(eval s(Ya9(strlit "ev")64)=Some gl)in Loaded;rewrite Gas in Loaded;injection Loaded as<-.
set(entry:=set_var(strlit "gl") (ValWord before)s)in*.
destruct(YMm _ _ _ _ _ _ _ Body)as(_&Stores).
assert(G:Ya entry(strlit "gl")before/\ Ya entry(strlit "amount")amount).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as[Bal Cost].
destruct(YcO _ _ _ _ _ _ Stores)as(x&Debit&Next).
assert(Diff:eval entry(Op Sub[Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(before-amount)%w))by(cbn[eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof(YdC entry _ ev 64 Ev)as Slot.
destruct(YbK _ _ _ _ _ _ Slot Diff Debit)as(_&_&FirstOther).
destruct(Ybl _ _ _ _ Debit)as(Loc&Globals).
destruct(YcO _ _ _ _ _ _ Next)as(y&Charge&Run).
destruct(YtR _ _ _ _ Charge)as(val&Sum).
destruct(YA8 _ _ _ _ Sum)as(left&right&ReadOld&Amount& ->).
assert(EvX:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Globals;exact Ev).
destruct(YbK _ _ _ _ _ _(YdC x _ ev 184 EvX)Sum Charge)as(_&New&_).
assert(ReadAmount:Ya x(strlit "amount")right)by exact Amount.
unfold Ya in ReadAmount;rewrite Loc,Cost in ReadAmount;injection ReadAmount as<-.
pose proof(Yme _ _ _ _(YdC x _ ev 184 EvX)ReadOld)as Old.
pose proof(proj2(Ybl _ _ _ _ Charge))as Gy.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_);[injection Run as<- <-|discriminate Run].
exists left;split;[|split].
- unfold Yj;rewrite<-Old,FirstOther;[reflexivity|].
intro Eq;apply(proj1(Yds ev 184 64 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate.
- exact New.
- change(globals y=globals s);rewrite Gy,Globals;reflexivity.
Qed.
End Qa54.
Module Qa55.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QGz Qak Qgd QfI Qac Qah QaN QJ Qa4 QbB Qa52 Qc5 QaG QY QiO QcV QaY Qa0L Qa2S Qa5 QaL.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa54 Qaw QNn Qdr Qbk Qsk.
Import asm.
Definition YaoH:=panLang.Store(Yfs(strlit "ev")184) (Op Sub[Ya9(strlit "ev")184;RField 1(loc "mcg")]).
Definition YMn p:=match YOa p with Seq _ q=>q|_=>panLang.Skip end.
Lemma YaoI {F} (s:state 64 F)x y v:eval s(Op Sub[x;y])=Some v ->exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ v=ValWord(a-b)%w.
Proof.
cbn[eval OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intros[= <-];exists a,b;auto.
Qed.
End Qa55.
Module Qa56.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa53 QNn Qa55 Qbp QaN Qat QaE QJ QT QN QQ QcB QbM Qqd QP6.
Open Scope N_scope.
Definition YaoJ(p:prog 64):=match p with|Seq(If _(Call _ f _)Skip)_=>bool_decide(f=strlit "warm_address")
|_=>false end.
Definition YaoK f:=before_mark YaoJ(Yi f).
Definition prefix_price f:=YdL(YaW YZB) (YaoK f).
Definition access_cut f:=let p:=Yi f in prefix_target YaoJ[]p=Some(after_access p).
Definition YaoL:=793210000270723822281.
End Qa56.
Module Qa57.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbk Qsk Qgd Qat QaE QcS QU QT QN Qay Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qa56 Qa52 Qa53 Qa55 QaN Qbp QQ.
Definition YaoM:=(YaoL-1+83+4+48+99)/100.
 
End Qa57.
Module QcW.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS.
Import QaJ Qvo QcJ Qac QbJ QbZ Qxp Qa0.
Import FrameIterationWork QfN Qa1.
Import Qba Qde Qa3U.
Definition YbP {F} (s t:state 64 F)k:=exists mid u j,evaluate(YfX,Ya0 s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yl mid=Yl s/\
evaluate(Ybu,mid)=(None,u) /\ source_work YI Ybu mid=Some j/\
Yl t=Yl u/\ (k=12+j \/k=19+j \/k=31+j).
Lemma YaoN {F} (s t:state 64 F):Yl t=Yl s ->YSi s ->YSi t.
Proof.
intros Same Mark;change(YSi(Yl t));rewrite Same;exact Mark.
Qed.
Theorem YaoO {F} (s t:state 64 F)k:YSi s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->exists mid u j,evaluate(YfX,Ya0 s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yl mid=Yl s/\
evaluate(Ybu,mid)=(None,u) /\ source_work YI Ybu mid=Some j/\
Yl t=Yl u/\ k=12+j.
Proof.
intros Stop E W;destruct(YahL _ _ _ _ _ _ _ E W)as(v&u&n& [= <-] &Body&N& -> &K).
destruct(YSx _ _ _ _ _ Body N)as(mid&j&h&Sel&J&Fin&H& ->).
destruct(YahI(Ya0 s)mid j Stop Sel J)as(-> & ->).
exists(set_var(strlit "done")(ValWord(n2w 1))(Ya0 s)),u,h.
split;[exact Sel|];split;[apply YaS|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|change(k=2+(1+9+h))in K;lia]]]]].
Qed.
Theorem YaoP {F} (s t:state 64 F)k:code s=Yh ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->YbP s t k \/exists pc(b:word 8)z j,let at_call:=Ybk(Ya0 s)pc in let entry:=YaZ at_call(w2w b)in
eval s(Ya9(strlit "ev")0)=Some pc/\ eval at_call Yaq=Some(ValWord(w2w b)) /\
source_work YI dispatcher entry=Some j/\
((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yl t=Yl z/\ k=44+j) \/
(exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
YSi t/\ h<=95/\ k=44+j+h)).
Proof.
intros C E W;destruct(YmY _ _ _ C E W)as[Done|(pc&u&b&n&Pc&Byte&Call&N&End& ->)];[left;exact Done|right].
set(at_call:=Ybk(Ya0 s)pc)in*.
destruct(Yha at_call u _ n C Byte Call N)as(z&j&J& [(rv&Run& -> & ->)|(exn&h&Run&Handler&H& ->)]).
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|left;exists rv;split;[exact Run|split;[exact End|lia]]]]].
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|right;exists exn,h;split;[exact Run|]]]].
assert(Cz:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
split;[apply(YaoN u t End);exact(YahH caught u Cz Handler)|].
split;[exact(QCW.YQT YI 3 _ _ Y7v caught h Cz H)|lia].
Qed.
End QcW.
Module Qeh.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS.
Import QaJ Qvo QcJ Qac QbJ QbZ Qxp Qa0.
Import FrameIterationWork QfN Qa1.
Import Qba Qde Qa3U QcW.
Inductive frame_event:Type:=
|frame_cleanup(work:N)
|opcode_returned(op:word 8) (dispatch:N)
|opcode_failed(op:word 8) (dispatch handler:N).
Definition YaoQ e:=match e with|frame_cleanup j=>4+j|opcode_returned _ j=>48+j|opcode_failed _ j h=>48+j+h end.
Fixpoint events_work es:=match es with[]=>0|e::tl=>YaoQ e+events_work tl end.
Definition YrZ {F} (s t:state 64 F)e:Prop:=match e with|frame_cleanup j=>YbP s t j|opcode_returned b j=>exists pc z rv,let at_call:=Ybk(Ya0 s)pc in
let entry:=YaZ at_call(w2w b)in eval s(Ya9(strlit "ev")0)=Some pc/\
eval at_call Yaq=Some(ValWord(w2w b)) /\ source_work YI dispatcher entry=Some j/\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yl t=Yl z|opcode_failed b j h=>exists pc z exn,let at_call:=Ybk(Ya0 s)pc in
let entry:=YaZ at_call(w2w b)in eval s(Ya9(strlit "ev")0)=Some pc/\
eval at_call Yaq=Some(ValWord(w2w b)) /\ source_work YI dispatcher entry=Some j/\
evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ YSi t/\ h<=95
end.
Inductive frame_events {F}:state 64 F->state 64 F->list frame_event->Prop:=
|events_end s:eval s Yap=Some(ValWord(n2w 0)) ->frame_events s s[]
|events_next s u t e es:Yam Yap s=true ->YrZ(dec_clock s)u e ->evaluate(YU,dec_clock s)=(None,u) ->
(exists j,source_work YI YU(dec_clock s)=Some j/\ 4+j=YaoQ e) ->frame_events u t es ->frame_events s t(e::es).
Lemma YaoR {F} (s t:state 64 F)k:code s=Yh ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->exists e,YrZ s t e/\ 4+k=YaoQ e/\ (YSi s ->exists j,e=frame_cleanup j).
Proof.
intros C E W;destruct(classical_dec(YSi s))as[Stop|Live].
- destruct(YaoO _ _ _ Stop E W)as(mid&u&j&Select&D&Same&End&J&Final&K).
exists(frame_cleanup k);split;[exists mid,u,j;repeat split;try assumption;auto|split;[reflexivity|eauto]].
- destruct(YaoP _ _ _ C E W)as[Cleanup|(pc&b&z&j&Pc&Byte&J& [(rv&Run&Final& ->)|(exn&h&Run&Stop&H& ->)])].
+exists(frame_cleanup k);split;[exact Cleanup|split;[reflexivity|eauto]].
+exists(opcode_returned b j);split;[exists pc,z,rv;auto|split;[cbn[YaoQ];lia|contradiction]].
+exists(opcode_failed b j h);split;[exists pc,z,exn;auto 8|split;[cbn[YaoQ];lia|contradiction]].
Qed.
End Qeh.
Module Qa58.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qa55 Qeh FrameIterationWork QbZ QaJ QcW Qba QQ Qat QaE QT Qak Qbk Qsk QU Qac Qbp QaN.
Open Scope N_scope.
Definition YaoS(b:word 8):=(w2n b=?244) || (w2n b=?250).
Definition YaoT e:=match e with opcode_returned b _=>YaoS b|_=>false end.
 
Inductive access_row {F} (s t:state 64 F) :frame_event ->N ->N ->N ->Prop:=
|other_access_row e:YaoT e=false ->YrZ s t e ->access_row s t e 0 0(YaoQ e)
|paid_access_row b j pc z rv f paid next inner before after fee prefix remainder(suffix:state 64 F) :YaoS b=true ->let at_call:=Ybk(Ya0 s)pc in let entry:=YaZ at_call(w2w b)in
eval s(Ya9(strlit "ev")0)=Some pc ->eval at_call Yaq=Some(ValWord(w2w b)) ->evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) ->Yl t=Yl z ->source_work YI dispatcher entry=Some j ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->Yao7(Yi f) (set_locals FEMPTY(dec_clock entry))paid next inner before after fee ->caller_path YaoJ(after_access(Yi f))suffix(Yi f) (set_locals FEMPTY(dec_clock entry)) ->source_work YI(after_access(Yi f))suffix=Some remainder ->48+j=prefix+remainder ->prefix<=YaoM*w2n fee ->access_row s t(opcode_returned b j) (w2n fee)prefix remainder.
Inductive access_trace {F}:state 64 F ->state 64 F ->list frame_event ->list N ->list N ->list N ->Prop:=
|access_end s:access_trace s s[] [] [] []
|access_next s u t e es fee prefix rest fees prefixes rests:access_row(dec_clock s)u e fee prefix rest ->evaluate(YU,dec_clock s)=(None,u) ->access_trace u t es fees prefixes rests ->access_trace s t(e::es) (fee::fees) (prefix::prefixes) (rest::rests).
End Qa58.
Module QqV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import QaN QJ Qhm Qak QY QaG QjU QaL Qa5 QeY QT QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition YaoU(p:prog 64):=match p with Seq(If _ _ _)_=>true|_=>false end.
Definition YaoV:=List.map strlit["gas";"reservoir"].
Definition YaoW:=match prefix_target YaoU YaoV(Yi guestFn_generic_call)with|Some p=>p|None=>panLang.Skip end.
Definition YuF off key:=panLang.Store(Yfs(strlit "ev")off)
(Op Add[Ya9(strlit "ev")off;Var Local(strlit key)]).
Definition YxK:=match YaoW with Seq(If g(Seq _(Seq _ tail))panLang.Skip)q=>(g,tail,q)
|_=>(panLang.Const(n2w 0),panLang.Skip,panLang.Skip)end.
Definition YaoX tail:=Seq(YuF 64 "gas") (Seq(YuF 72 "reservoir")tail).
Definition YaoY(e:exp 64):=match e with panLang.Const w=>bool_decide(w=n2w 1)|_=>false end.
Lemma YaoZ {F} (s t:state 64 F)v:evaluate(snd YxK,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 1).
Proof.
apply(YMo YaoY(fun v=>v=ValWord(n2w 1))).
- intros e T st x E;destruct e;try discriminate T;apply bool_decide_spec in T;subst;injection E;auto.
- reflexivity.
Qed.
Lemma Yaoa {F} (s t:state 64 F)off key:evaluate(YuF off key,s)=(None,t) ->exists ev a b,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Ya s(strlit key)b/\
Yj s ev off=panSem.Word a/\ Yj t ev off=panSem.Word(a+b)%w/\
(forall x,x<>(ev+n2w off)%w ->memory t x=memory s x).
Proof.
intro E;destruct(YtR _ _ _ _ E)as(v&V).
destruct(YA8 _ _ _ _ V)as(a&b&A&B& ->).
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]|fs|tag fs]|]eqn:P;try solve[unfold Ya9,Yfs in A;cbn[eval extra.OPT_MMAP]in A;rewrite P in A;discriminate].
exists ev,a,b;split;[reflexivity|split;[exact B|]].
pose proof(YdC s _ ev off P)as Addr.
split;[exact(Yme _ _ _ _ Addr A)|exact(proj2(YbK _ _ _ _ _ _ Addr V E))].
Qed.
 
End QqV.
Module Qyj.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqV Qbp QaN Qat QaE QcS QT QJ QQ QcB QbM Qqd QP6.
Open Scope N_scope.
Definition YP7:=YaoX(snd(fst YxK)).
Import Qa4 Qbf.
Local Opaque YI evaluate source_work Yi.
End Qyj.
Module Qk7.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6.
Open Scope N_scope.
Definition Yhd(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_call")|_=>false end.
Definition YdM p:=before_mark Yhd p.
Definition YkC p:=match prefix_target Yhd[]p with Some(DecCall _ _ _ args q)=>(args,q)|_=>([],Skip)end.
Import extra.
Import finite_map.
Import QJ Qa4 Qbf.
Definition Y4u p:=let '(args,q):=YkC p in DecCall(strlit "started")One(strlit "generic_call")args q.
Definition Yaob:=9942929155795913808849599892253760723394554302685421378526551.
Local Opaque evaluate source_work.
End Qk7.
Module QDf.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6.
Open Scope N_scope.
Import finite_map.
Import QN Qk7 QJ Qa4 Qbf.
Local Opaque evaluate source_work Yh Yi.
Lemma Yaoc(vs:list(panSem.v 64))b ls rt:lookup_code Yh(strlit "generic_call")vs=Some(b,(ls,rt)) ->b=Yi guestFn_generic_call.
Proof.
unfold lookup_code.
assert(D:exists ps,FLOOKUP Yh(strlit "generic_call")=Some(ps,(Yi guestFn_generic_call,One))).
{ eexists;vm_compute;reflexivity. }
destruct D as(ps&D);rewrite D;destruct(_&&_)%bool;[congruence|discriminate].
Qed.
Definition Yaod:=Yaob+51.
End QDf.
Module MessageFields.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Definition local_arg name:exp 64:=Var Local(strlit name).
Definition parent_load off:exp 64:=panLang.Load One(QU.increment(strlit "pm") (n2w off)).
Definition Yaoe:list(N*exp 64):=[(0,parent_load 0);(8,parent_load 8);(16,local_arg "caller");(24,local_arg "target");(32,local_arg "current_target")].
Definition Yaof:list(N*exp 64):=[(88,local_arg "data");(96,local_arg "data_n");(104,local_arg "code_address");(112,local_arg "code");(120,local_arg "code_n")].
Fixpoint write_fields(fields:list(N*exp 64)) (tail:prog 64):=match fields with[]=>tail|(k,e)::rest=>Seq(Store(message_slot k)e) (write_fields rest tail)end.
Definition scalar_args:=List.map strlit["caller";"target";"current_target";"data";"data_n";"code_address";"code";"code_n"].
Definition scalar_inputs {F} (s:state 64 F):=forall key,List.In key scalar_args ->exists w,Ya s key w.
Definition Yaog(e:exp 64):Prop:=match e with|panLang.Load One _=>True|Var Local key=>List.In key scalar_args|_=>False end.
Lemma Yaoh {F} (s t:state 64 F)m off rhs:Ya s(strlit "m")m ->scalar_inputs s ->Yaog rhs ->evaluate(Store(message_slot off)rhs,s)=(None,t) ->forall a,a<>(m+n2w off)%w ->memory t a=memory s a.
Proof.
intros M Scalar Narrow E;destruct rhs;cbn[Yaog]in Narrow;try contradiction.
- destruct v;try contradiction;destruct(Scalar _ Narrow)as(val&V);exact(proj2(proj2(local_store_frame s t m _ val off M V E))).
- destruct s0;try contradiction;exact(YaXL _ _ _ _ _(Ybe s _ _ _ M)E).
Qed.
Lemma Yaoi {F} fields tail(s t:state 64 F)m ret:Ya s(strlit "m")m ->scalar_inputs s ->List.Forall(fun f=>Yaog(snd f))fields ->evaluate(write_fields fields tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\
(forall a,Yadm m a(List.map fst fields) ->memory u a=memory s a) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as[|[off rhs]rest IH];intros s M Scalar Types Run.
- exists s;auto.
- inversion Types as[|? ? Head Tail];subst.
destruct(YcO _ _ _ _ _ _ Run)as(v&Step&Next).
destruct(Ybl _ _ _ _ Step)as(Loc&_).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Loc;exact M).
assert(Sv:scalar_inputs v)by(intros key K;destruct(Scalar key K)as(w&Val);exists w;unfold Ya;rewrite Loc;exact Val).
destruct(IH v Mv Sv Tail Next)as(u&Lu&Frame&End).
exists u;split;[congruence|split;[|exact End]];intros a Out;rewrite Frame.
+exact(Yaoh _ _ _ _ _ M Scalar Head Step a(Out off(or_introl eq_refl))).
+intros k In;apply Out;right;exact In.
Qed.
Definition Yaoj tail:prog 64:=Seq(Store(message_slot 40) (local_arg "gas")) (Seq(Store(message_slot 48) (local_arg "reservoir"))
(Seq(Store(message_slot 56) (local_arg "value")) (write_fields Yaof tail))).
Example checked_message_program:Yadj=write_fields Yaoe(Yaoj Yadk).
Proof. reflexivity. Qed.
Lemma Yaok:List.Forall(fun f=>Yaog(snd f))Yaof.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma Yaol:List.Forall(fun f=>Yaog(snd f))Yaoe.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma Yaom {F} (s t:state 64 F)m a b c d:Ya s(strlit "m")m ->FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->evaluate(Store(message_slot 56) (local_arg "value"),s)=(None,t) ->forall x,Yadm m x[56;64;72;80] ->memory t x=memory s x.
Proof.
intros M V E x Out;rewrite(YaSt s t(message_slot 56) (local_arg "value")m 56 a b c d(Ybe s _ _ _ M)V E x).
assert(D0:=Out 56 ltac:(cbn;auto));assert(D1:=Out 64 ltac:(cbn;auto));assert(D2:=Out 72 ltac:(cbn;auto));assert(D3:=Out 80 ltac:(cbn;auto)).
cbn[limb_writes written_value];repeat match goal with|- context[if decide ?P then _ else _]=>destruct(decide P) ;[contradiction|]end;reflexivity.
Qed.
Definition Yaon {F} (s:state 64 F)gas bank:=scalar_inputs s/\ Ya s(strlit "gas")gas/\ Ya s(strlit "reservoir")bank/\
(exists a b c d,FLOOKUP(locals s) (strlit "value")=Some(quad a b c d)) /\
exists transfer static disable,Ya s(strlit "transfer")transfer/\
Ya s(strlit "is_static")static/\ Ya s(strlit "disable_pre")disable.
End MessageFields.
Module QNs.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Lemma Yaoo {F} (s t:state 64 F)fp sp ret:code s=Yh ->FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->evaluate(Yi guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\ w2n fp<=w2n m/\ w2n m+176<=w2n sp/\
forall a,Yxi m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&pc&ls&sh&value&u&v&A&L&Alloc&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyZ(n2w 176)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S&F0&Above&Room& -> &Mem&_).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in S;rewrite Sp in S;injection S as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(m:=Yqi(n2w 176)sp)in*;specialize(Room Ordered);change(w2n m+176<=w2n sp)in Room.
assert(Al:aligned 3 m=true)by(unfold m,Yqi;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Body)as(vs&p&lc&rt&rv&z&Args&Look&Clear&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite M in Args;injection Args as<-.
destruct(YaGm entry z m _ _ _ _(eq_trans Cu C)Look Al ltac:(pose proof(w2n_lt sp);lia)Clear)as(_&Clean).
pose proof(Yt3 _ _ _ _ End)as V;change(FLOOKUP(locals entry) (strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YLk in End;subst v;exists m;repeat split;try assumption;try reflexivity.
intros a Out;change(memory z a=memory s a);rewrite Clean by exact Out;change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma Yaop {F} (s z:state 64 F)parent m gas bank:Yaon s gas bank ->let next:=set_var(strlit "m") (ValWord m) (set_locals(locals(set_var(strlit "pm") (ValWord parent)s))z)in
Yaon next gas bank.
Proof.
intros(Sc&G&B&Q&tr&static&dis&T&S&D)next.
split.
- intros key In;destruct(Sc key In)as(w&Val);exists w.
unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
cbn[scalar_args List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;exact Val.
- destruct Q as(a&b&c&d&V);split;[|split;[|split;[exists a,b,c,d|exists tr,static,dis;repeat split]]];unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End QNs.
Module Qa59.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs QiO.
Lemma Yaoq {F} n p(s t:state 64 F)v:evaluate(p,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s/\
evaluate(after_stores n p,u)=(Some(panSem.Return v),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|exact Run]).
destruct p1;try(exists s;split;[reflexivity|exact Run]).
destruct(YcO _ _ _ _ _ _ Run)as(u&Store&More).
destruct(IH _ _ More)as(z&Loc&Tail).
exists z;split;[rewrite Loc;exact(proj1(Ybl _ _ _ _ Store))|exact Tail].
Qed.
Definition Yaor:=List.skipn 2 Yaof.
Example length_store_suffix:after_stores 9 Yadj=Seq(Store(message_slot 96)(local_arg "data_n")) (write_fields Yaor Yadk).
Proof. reflexivity. Qed.
Theorem Yaos {F} (s t:state 64 F)m parent gas bank n transfer ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Yaon s gas bank ->Ya s(strlit "data_n")n ->Ya s(strlit "transfer")transfer ->evaluate(Yadj,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\Yj t m 96=panSem.Word n/\Yj t m 136=panSem.Word transfer.
Proof.
intros M P(Sc&G&B&V&tr&stat&dis&Tr&St&Dis)N Tr' E;unfold Ya in Tr';rewrite Tr in Tr';injection Tr' as<-.
destruct(Yaoq 9 _ _ _ _ E)as(u&Loc&Run).
rewrite length_store_suffix in Run;destruct(YcO _ _ _ _ _ _ Run)as(v&Store&More).
destruct(local_store_frame u v m(strlit "data_n")n 96 ltac:(unfold Ya;rewrite Loc;exact M)ltac:(unfold Ya;rewrite Loc;exact N)Store)as(Lv&Cell&Other).
assert(Sv:scalar_inputs v)by(unfold scalar_inputs,Ya;rewrite Lv,Loc;exact Sc).
destruct(Yaoi Yaor _ _ _ m ret ltac:(unfold Ya;rewrite Lv,Loc;exact M)Sv ltac:(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12)More)as(z&Lz&Keep&End).
assert(L:locals z=locals s)by congruence.
destruct(Yado z t m parent tr stat dis ret)as(d&Old&Result&Depth&Flag&Last);try solve[unfold Ya;rewrite L;assumption];try exact End.
split;[exact Result|split;[|exact Flag]];unfold Yj;rewrite Last,Keep;[exact Cell| |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.
Theorem Yaot {F} (s t:state 64 F)fp sp gas bank n transfer ret:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Yaon s gas bank ->Ya s(strlit "data_n")n ->Ya s(strlit "transfer")transfer ->evaluate(Yi guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\Yj t m 96=panSem.Word n/\Yj t m 136=panSem.Word transfer.
Proof.
intros C Sp Fp Order Args N T E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(YRn _ _ _ Read)as([parent] & ->).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&V&Look&New&Fields& ->).
injection V as<-.
assert(Fn:FLOOKUP Yh(strlit "msg_new_scratch")=Some([],(Yi guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[code set_var set_locals]in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?st)=_=>destruct(Yaoo st u fp sp val C Sp Fp Order New)as(m& -> &_)end.
lazymatch type of Fields with evaluate(_,?st)=_=>exists m;exact(Yaos st z m parent gas bank n transfer ret eq_refl eq_refl(Yaop s u parent m gas bank Args)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T)Fields)end.
Qed.
End Qa59.
Module Qrl.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk.
Fixpoint Yaou(p:prog 64):prog 64:=match p with|Seq(Call _ f _)q=>if bool_decide(f=strlit "start_child")then p else Yaou q|Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>Yaou q|_=>Skip end.
Definition launch_tail:prog 64:=Seq(Call(Some(None,None)) (strlit "start_child")
[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)])
(panLang.Return(panLang.Const(n2w 1))).
Fixpoint Yn9(p:prog 64):prog 64:=match p with|DecCall _ _ f _ q=>if bool_decide(f=strlit "child_message")then p else Yn9 q|Seq _ q|Dec _ _ _ q=>Yn9 q|_=>Skip end.
Definition Yaov:=List.map local_arg["caller";"to";"to";"gas";"reservoir";"value";"call_data";"in_size";"code_address";"code";"code_n";"transfer";"is_static";"disable_pre"].
Lemma Yaow:Yn9(Yi guestFn_generic_call)=DecCall(strlit "cm")One(strlit "child_message")Yaov launch_tail.
Proof. reflexivity. Qed.
Import Qa59.
End Qrl.
Module Ql8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qa55 Qeh FrameIterationWork QbZ QaJ QcW Qba QQ Qat QaE QT Qak Qbk Qsk QU Qac Qbp QaN.
Open Scope N_scope.
Import Qa58 QDf Qgd QN QJ Qhm Qyj Qk7 QqV Qrl Qbp QbM QP6 Qqd QcB QcS.
Definition YU5:=panLang.If(fst(fst YxK))YP7 panLang.Skip.
Import panLang.
Import panProps.
Import extra.
Import Qdr Qay Qap Qa4 Qbf.
Definition launch_args:=match launch_tail with Seq(Call _ _ args)_=>args|_=>[]end.
Local Opaque evaluate source_work Yh.
 
Fixpoint ends_in_return(p:prog 64):bool:=match p with|Seq _ q=>ends_in_return q|panLang.Return _=>true|_=>false end.
Lemma Yaox {F} p:ends_in_return p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate.
- intros Q s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]mid];[discriminate|exact(IHp2 Q mid t E)].
- intros _ s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(_<=?_)|];discriminate.
Qed.
Lemma Yaoy {F} (s u:state 64 F) :evaluate(YU5,s)=(None,u) ->u=s/\ source_work YI YU5 s=Some 10.
Proof.
unfold YU5;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(fst(fst YxK)))as[[[w]| | ]|]eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0)))eqn:Taken.
- exfalso;exact(Yaox YP7 eq_refl _ _ E).
- rewrite evaluate_eqn in E;injection E as<-;split;[reflexivity|].
rewrite Ya7;cbn[work_layer];rewrite G,Taken;reflexivity.
Qed.
Lemma Yaoz {F} (s t:state 64 F)rv:evaluate(YU5,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
apply(YMo(fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun rv=>rv=ValWord(n2w 0))).
- intros e Test st v E;destruct e;try discriminate Test;apply bool_decide_spec in Test;subst;injection E;auto.
- reflexivity.
Qed.
Import Qaa.
End Ql8.
Module QFu.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qa55 Qeh FrameIterationWork QbZ QaJ QcW Qba QQ Qat QaE QT Qak Qbk Qsk QU Qac Qbp QaN.
Open Scope N_scope.
Import Qa58 QDf Qgd QN QJ Qhm Qyj Qk7 QqV Qrl Qbp QbM QP6 Qqd QcB QcS.
Definition Y1r(p:panLang.prog 64):=match p with panLang.Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_start")|_=>false end.
Import Q67.
Import QaY QkY Qa4 Qbf Qgd.
Import panLang.
Import panProps.
Import extra.
Definition Yap0:=Ykj(strlit "frame_start").
Definition YjB {F} (s:state 64 F):=set_var(strlit "csnap")(ValWord(n2w 0))s.
Local Opaque evaluate source_work Yh Yi.
Lemma Yap1 {F} (s:state 64 F):Ya s(strlit "kind") (n2w 1) ->evaluate(Ygi,YjB s)=(None,YjB s) /\
source_work YI Ygi(YjB s)=Some 5.
Proof.
intro K;assert(V:eval(YjB s)(Var Local(strlit "kind"))=Some(ValWord(n2w 1)))by(change(FLOOKUP((locals s) |+ (strlit "csnap",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 1)));rewrite FLOOKUP_UPDATE;exact K).
set(g:=match Ygi with If g _ _=>g|_=>Const(n2w 0)end).
assert(G:eval(YjB s)g=Some(ValWord(n2w 0))).
{ change(eval(YjB s)(Cmp asm.Equal(Var Local(strlit "kind"))(Const(n2w 2)))=Some(ValWord(n2w 0))).
cbn[eval];change(FLOOKUP(locals(YjB s))(strlit "kind")=Some(ValWord(n2w 1)))in V;rewrite V;reflexivity. }
set(b:=match Ygi with If _ b _=>b|_=>Skip end).
change(evaluate(If g b Skip,YjB s)=(None,YjB s) /\ source_work YI(If g b Skip)(YjB s)=Some 5).
split;[rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;rewrite evaluate_eqn;reflexivity|rewrite Ya7;cbn[work_layer];rewrite G;reflexivity].
Qed.
Import Qdr Ql8 Qaa.
Lemma Yap2:lookup_code Yh(strlit "frame_start") (@nil(panSem.v 64))=Some(Yi guestFn_frame_start,(FEMPTY,One)).
Proof. unfold lookup_code;assert(D:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
rewrite D;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End QFu.
Module Qa5A.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qa55 Qeh FrameIterationWork QbZ QaJ QcW Qba QQ Qat QaE QT Qak Qbk Qsk QU Qac Qbp QaN.
Open Scope N_scope.
Import Qa58 QDf Qgd QN QJ Qhm Qyj Qk7.
Definition Yap3:=Yaod+7651819651708+135.
Definition remaining_launch(flag:panSem.v 64)j:=if bool_decide(flag=ValWord(n2w 1))then j else 0.
Definition Yap4 {F} (s:state 64 F)op j residual:=exists f(entry mid:state 64 F)flag work,
(op=244/\ f=guestFn_op_delegatecall \/op=250/\ f=guestFn_op_staticcall) /\
reached(Yi f) (set_locals FEMPTY(dec_clock s)) (Yi guestFn_generic_call)entry/\
evaluate(Yi guestFn_generic_call,entry)=(Some(panSem.Return flag),mid) /\
source_work YI(Yi guestFn_generic_call)entry=Some work/\
residual=remaining_launch flag work/\ 48+j<=Yap3+residual.
Definition Yap5 {F} (s t:state 64 F)e residual:=match e with opcode_returned b j=>if YaoS b then
exists pc z rv,let at_call:=Ybk(Ya0 s)pc in let entry:=YaZ at_call(w2w b)in
eval s(Ya9(strlit "ev")0)=Some pc/\ eval at_call Yaq=Some(ValWord(w2w b)) /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yl t=Yl z/\
Yap4 entry(w2n b)j residual else residual=YaoQ e|_=>residual=YaoQ e end.
Inductive launch_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
|launch_end s:launch_trace s s[] []
|launch_next s u t e es r rs:Yap5(dec_clock s)u e r ->evaluate(YU,dec_clock s)=(None,u) ->launch_trace u t es rs ->launch_trace s t(e::es) (r::rs).
End Qa5A.
Module Qa5B.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qa55 Qeh FrameIterationWork QbZ QaJ QcW Qba QQ Qat QaE QT Qak Qbk Qsk QU Qac Qbp QaN.
Open Scope N_scope.
Import Qa58 QDf Qgd QN QJ Qhm Qyj Qk7 QqV Qrl Qbp QbM QP6 Qqd QcB QcS QFu Ql8 Qa5A Qaa Qa4 Qbf.
Definition Yap6:=6416369603881+5856480364930.
Definition Yap7 {F} f(s:state 64 F)k:=exists entry mid out,reached(Yi f)s(Yi guestFn_frame_start)entry/\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),mid) /\
source_work YI(Yi guestFn_frame_start)entry=Some k.
Definition Yap8 {F} (s:state 64 F)e r:=match e with opcode_returned b _=>if YaoS b then
r=0 \/exists pc f,eval s(Ya9(strlit "ev")0)=Some pc/\
(w2n b=244/\ f=guestFn_op_delegatecall \/w2n b=250/\ f=guestFn_op_staticcall) /\
let at_call:=Ybk(Ya0 s)pc in
eval at_call Yaq=Some(ValWord(w2w b)) /\
Yap7 f(set_locals FEMPTY(dec_clock(YaZ at_call(w2w b))))r
else r=YaoQ e|_=>r=YaoQ e end.
Inductive start_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
|start_end s:start_trace s s[] []
|start_next s u t e es r rs:Yap8(dec_clock s)e r ->evaluate(YU,dec_clock s)=(None,u) ->start_trace u t es rs ->start_trace s t(e::es) (r::rs).
End Qa5B.
Module ProtectedGlobal.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU Qiy.
Open Scope N_scope.
Import Qah QcD QT.
Import Ast.
Import Qac.
Section ProtectedGlobal.
Variable key:mlstring.
Definition global_call {F} f:=forall(vs:list(panSem.v 64))pc ls sh,lookup_code Yh f vs=Some(pc,(ls,sh)) ->forall(s t:state 64 F)r,code s=Yh ->evaluate(pc,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Definition global_env {F} allow:=forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame(p:prog 64) :=match p with|Assign Global dst _=>bool_decide(dst<>key)
|panLang.Break|panLang.Continue|ShMemStore _ _ _|ExtCall _ _ _ _ _|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _=>true|_=>false end.
Fixpoint globals_check(allow:mlstring->bool) (p:prog 64) :=match p with|Seq a b|If _ a b=>globals_check allow a&&globals_check allow b|While _ b|Dec _ _ _ b=>globals_check allow b|DecCall _ _ f _ b=>allow f&&globals_check allow b|panLang.Call(Some(None,None))f _=>allow f|_=>elementary_global_frame p end.
Definition global_frame {F} p:=forall(s t:state 64 F)r,code s=Yh ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Local Opaque Yh evaluate.
Lemma elementary_globals {F} p:elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn[elementary_global_frame]in Check;try discriminate Check;try match type of Check with(match ?k with Local=>_|Global=>_ end)=_=>destruct k end;intros st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold sh_mem_store in E;repeat first[solve[injection E as<- <-;reflexivity]|solve[injection E as<- <-;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;apply bool_decide_spec in Check;destruct(decide _);congruence]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma Yap9 {F} g b:@global_frame F b -> @global_frame F(While g b).
Proof. exact(@Ya8g F _(fun s=>FLOOKUP(globals s)key)g b). Qed.
Lemma globals_check_sound {F} allow: @global_env F allow ->forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn[globals_check];try apply elementary_globals;try(intro Q;apply Yap9,IHp,Q).
all:intros Check st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;reflexivity];destruct(bool_decide _);[|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?x)=_=>exact(IHp Check x _ _ C B)end.
- apply Bool.andb_true_iff in Check as[L R];destruct(evaluate(p1,st))as[[res|]u]eqn:B;
[injection E as<- <-;exact(IHp1 L _ _ _ C B)|].
rewrite(IHp2 R _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact(IHp1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as[L R];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[exact(IHp1 L _ _ _ C E)|exact(IHp2 R _ _ _ C E)].
- destruct o as[[[dst|][handler|]]|];try(cbn[elementary_global_frame]in Check;discriminate Check).
destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;reflexivity];rewrite C in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];pose proof(Env _ Check _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as G;try destruct(negb _);injection E as<- <-;exact G.
- apply Bool.andb_true_iff in Check as[Cf Cp];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;reflexivity];rewrite C in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];pose proof(Env _ Cf _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as G;try solve[injection E as<- <-;exact G].
destruct(_&&_)%bool;[|injection E as<- <-;exact G];destruct(evaluate(p,_))as[o z]eqn:T;injection E as<- <-.
match type of T with evaluate(_,?x)=_=>exact(eq_trans(IHp Cp x _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)T)G)end.
Qed.
End ProtectedGlobal.
Fixpoint routine_keeps_global key(depth:nat) (f:mlstring):bool:=match depth with O=>false|S d=>match FLOOKUP Yh f with|Some(_,(p,_))=>globals_check key(routine_keeps_global key d)p|None=>false end end.
Local Opaque Yh evaluate.
Lemma Yv5 {F} key depth:@global_env key F(routine_keeps_global key depth).
Proof.
induction depth;intros f H;[discriminate H|].
cbn[routine_keeps_global]in H;destruct(FLOOKUP Yh f)as[[args[b sh]]|]eqn:Fn;[|discriminate H].
intros vs pc ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(globals_check_sound key _ IHdepth b H).
Qed.
End ProtectedGlobal.
