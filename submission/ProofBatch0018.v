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
Module Qr8.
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
Import QT Qbf QN QbQ QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QAH Qmf.
Import list.
Import QJ Qmj QuK Qqo QjH QA7 QtV Qi2.
Definition Yanp:=List.map strlit["lst_new";"htab_new";"bal_init";"state_fresh_tx";"track_ancestor_access";"add_to_bloom";"logs_bloom";"validate_block_access_list_gas_limit";"max"].
Definition Yanq:=fold_left Yu5 Yanp Yamx.
Definition outside_price f:=match YaN Yanq f with Some n=>Some n|None=>Yanf f end.
Import QbY.
Definition Yanr:=List.map strlit["process_unchecked_system_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition Yans:=strlit "$transaction_loop".
Definition Yant:=List.map strlit["process_unchecked_system_transaction";"process_unchecked_system_transaction";"$transaction_loop";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition Yanu:=370039900350725829049161433898367866962774903232904086765344000339461.
Definition Yanv f:=if existsb(fun k=>bool_decide(f=k))Yanr then Some(0,[f])else option_map Y2S(outside_price f).
Definition Yanw(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Yanr then Some(cost f)else outside_price f.
Definition Yanx cost:=normal_quote_using(fun _ _=>Some(cost Yans)) (Yanw cost)Yi8.
Definition Yany cost:=open_value cost(Yanu,Yant).
Lemma Yanz:symbolic_loop_quote(fun _ _=>Some(0,[Yans]))Yanv Yi8=Some(Yanu,Yant).
Proof. vm_compute;reflexivity. Qed.
Lemma named_quote cost f:YUz cost(Some(0,[f])) (Some(cost f)).
Proof. intros t[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. Qed.
Theorem Yao0 cost:Yanx cost=Some(Yany cost).
Proof.
refine(Yana _ _ _ _ _ _ _ _ _ Yanz).
- intros;apply named_quote.
- intro f;unfold Yanv,Yanw;destruct(existsb _ _);[apply named_quote|apply Yamm].
Qed.
Lemma Yao1 {F}:@Yds F outside_price.
Proof.
assert(Env:@Yds F(YaN Yanq)).
{ exact(YaiR Yu5(fun m=>@Yds F(YaN m))Yanp(fun a b H _=>YKD a b H)Yanp Yamx(fun b H=>H)Yamy). }
intros f args p sh n D;unfold outside_price;destruct(YaN Yanq f)eqn:P;[intros[= <-];exact(Env _ _ _ _ _ D P)|exact(Yanm _ _ _ _ _ D)].
Qed.
Local Opaque outside_price.
Definition Yao2 {F} root(start:state 64 F)cost:=forall f args p sh,List.In f Yanr ->FLOOKUP Yi f=Some(args,(p,sh)) ->YbY root start p(cost f).
Theorem Yao3 {F} root(start:state 64 F)cost:Yao2 root start cost ->YbY root start Yet(4+cost Yans) ->YbY root start Yi8(Yany cost).
Proof.
intros Calls Loop;refine(YVZ root start(fun _ _=>Some(cost Yans)) (Yanw cost)_ Yi8 _ _(Yao0 cost)).
- intros f ps p sh n D;unfold Yanw;destruct(existsb(fun k=>bool_decide(f=k))Yanr)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply Ydz;exact(Yao1 _ _ _ _ _ D Q).
- unfold Yi8,Yh;cbn[guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply(f_equal(fun o:option N=>match o with Some n=>n|None=>0 end))in H;cbn beta iota in H;subst extra;exact Loop.
Qed.
End Qr8.
Module QHx.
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
Import Qdc QaM Qa1 QU QJ QT QsC Qet.
Open Scope N_scope.
Definition Y75:=Yh guestFn_calculate_intrinsic_cost.
Definition Yao4:=match declaration_named(strlit "base_regular_gas")Y75 with|Some p=>p|None=>Skip end.
Lemma Yao5 {F} (s t:state 64 F)ret recipient tokens:Ya s(strlit "recipient_regular_gas")recipient ->Ya s(strlit "total_floor_tokens")tokens ->evaluate(Yao4,s)=(Some(panSem.Return ret),t) ->exists regular,ret=panSem.RStruct[regular;ValWord(n2w 0);ValWord(tokens*n2w 16+(n2w 12000+recipient))%w].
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
apply YuE in Done;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Done;rewrite !FLOOKUP_UPDATE in Done.
exists regular;injection Done as<-;reflexivity.
Qed.
  End QHx.
Module QWs.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qak Qdc QaM QJ QU Qa1 Qgn QT QN Qde.
Open Scope N_scope.
Definition Yao6 off:exp 64:=panLang.Load One(increment(strlit "out") (n2w off)).
Definition Yao7:=sub(sub(loc "gas") (Yao6 0)) (Yao6 56).
Definition Yao8:=match declaration_named(strlit "used_before_refund")Yaf with|Some(Dec _ _ _ tail)=>tail|_=>Skip end.
Definition Yao9:=Dec(strlit "used_before_refund")One Yao7 Yao8.
Example settlement_path:prefix_target(Yaez "used_before_refund") []Yaf=Some Yao9.
Proof. reflexivity. Qed.
Import Qa3D Qa3E.
Lemma YaoA {F} (s t:state 64 F)a b p ls sh v:lookup_code Yi(Yadi false) [ValWord a;b]=Some(p,(ls,sh)) ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->exists w,b=ValWord w.
Proof.
unfold lookup_code;rewrite Yadj.
destruct(_&&_)%bool;[intros[= <- <- <-]E|discriminate].
destruct b as[[w]|xs|name xs];[exists w;reflexivity| |].
all:rewrite evaluate_eqn in E;cbn[Yh guestFn_max body evaluate_body]in E;rewrite fix_clock_evaluate,evaluate_eqn in E;cbn[evaluate_body eval set_locals locals]in E;try rewrite !FLOOKUP_UPDATE in E;discriminate.
Qed.
Lemma YaoB {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yadp charge_tail,s)=(Some(panSem.Return ret),t) ->exists state_gas floor,Ya s(strlit "tx_state_gas_nat")state_gas/\ eval s(RField 2(loc "intrinsic"))=Some(ValWord floor).
Proof.
intros C E.
destruct(Yzh _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(vs&pc&ls&rt&val&z&last&Args&Look&_&Call&_).
unfold Yado in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(sub(loc "used_before_refund") (loc "tx_state_gas_nat")))as[dif|]eqn:D;unfold sub,loc in D;rewrite D in Args;[|discriminate].
destruct(eval s(RField 2(Var Local(strlit "intrinsic"))))as[v|]eqn:Fl in Args;[|discriminate].
injection Args as<-;destruct(Yxx _ _ _ _ D)as(a& ->).
rewrite C in Look;destruct(YaoA _ _ _ _ _ _ _ _ Look Call)as(floor& ->).
destruct(Ya8Y _ _ _ _ D)as(b&sg&_&Sg&_).
exists sg,floor;auto.
Qed.
  End QWs.
Module QAK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdc QaM QJ QT.
Open Scope N_scope.
Definition YaoC:=Yh guestFn_validate_transaction.
Definition validate_tail:=match YaoC with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition return_mark(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Example validated_return:prefix_target return_mark[strlit "ic"]validate_tail=Some(panLang.Return(loc "ic")).
Proof. reflexivity. Qed.
Import Qa3E Qa3D Qgn.
Import extra.
End QAK.
Module QsS.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qr8 Qi2 QbY.
Definition YaoD(update digest cap:N) (other:mlstring->N)f:=if bool_decide(f=Yans)then row_fixed*16667+cap else if bool_decide(f=strlit "build_mpt_indexed")then YanX update digest else other f.
End QsS.
Module Qe4.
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
Import QT Qbf QN QbQ QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QAH Qmf.
Import list.
Import QJ QfP QuK Qqo QA7 QtV Qi2 QBZ.
Definition system_helpers:=List.map strlit["htab_new";"state_fresh_tx";"te_new";"msg_new";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"scratch_release";"frame_mem_release"].
Definition system_table:=fold_left Yu5 system_helpers QBZ.access_leaf_table.
Definition YaoE:=YaN system_table.
Definition YaoF:=counted_loop_extra YaoE 2.
Definition YaoG(allowed:list mlstring)f:=if existsb(fun k=>bool_decide(f=k))allowed then Some(0,[f])else option_map Y2S(YaoE f).
Definition YaoH(allowed:list mlstring)cost f:=if existsb(fun k=>bool_decide(f=k))allowed then Some(cost f)else YaoE f.
Definition request_shape allowed fn:=Yanb YaoF(YaoG allowed) (Yh fn).
Definition YaoI:=List.map strlit["process_message_call";"incorporate_tx_into_block"].
Definition check_sites:=[strlit "process_unchecked_system_transaction"].
Definition YaoJ:=[strlit "process_checked_system_transaction"].
Definition YaoK:=4971464577897956904325267353802505861108327783672033485668820.
Definition YaoL:=4971464577897956904325267353802505861108327783663026656286374.
Definition YaoM:=1242866154889606434550655056883688600822341367964948145268068.
Lemma YaoN:request_shape YaoI guestFn_process_unchecked_system_transaction=Some(YaoK,YaoI).
Proof. vm_compute;reflexivity. Qed.
Lemma checked_quote:request_shape check_sites guestFn_process_checked_system_transaction=Some(YaoL,check_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma YaoO:request_shape YaoJ guestFn_process_general_purpose_requests=Some(YaoM,List.repeat(strlit "process_checked_system_transaction")4).
Proof. vm_compute;reflexivity. Qed.
Lemma YaoP {F}:@Yds F YaoE.
Proof.
exact(YaiR Yu5(fun m=>@Yds F(YaN m))system_helpers(fun a b H _=>YKD a b H)system_helpers QBZ.access_leaf_table(fun b H=>H)QBZ.Yahf).
Qed.
Lemma YaoQ {F} p:@loop_obligations YaoF F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- intros extra Q;unfold YaoF in Q;cbn[counted_loop_extra]in Q.
destruct(normal_quote_using _ YaoE p)as[n|]eqn:B;[|discriminate].
exact(YaIZ _ _ _ _ Q(Y9J _ 1 YaoP _ _ B)).
- destruct o as[[dst[[tag[v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque YaoE.
Definition YaoR {F} root(start:state 64 F)allowed cost:=forall f args p sh,List.In f allowed ->FLOOKUP Yi f=Some(args,(p,sh)) ->YbY root start p(cost f).
Theorem YaoS {F} root(start:state 64 F)allowed cost fn profile:YaoR root start allowed cost ->request_shape allowed fn=Some profile ->YbY root start(Yh fn) (open_value cost profile).
Proof.
intros Calls Q;refine(YMW root start YaoF(YaoH allowed cost)_ _ _(YaoQ _)_).
- intros f args p sh n D;unfold YaoH;destruct(existsb _ allowed)eqn:E.
+intros[= <-];apply existsb_exists in E as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro V;apply Ydz;exact(YaoP _ _ _ _ _ D V).
- refine(Yanc _ _ _ _ _ _ _ Q);intro f;unfold YaoG,YaoH.
destruct(existsb _ allowed);[|apply Yamm].
intros x[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity.
Qed.
Definition YaoT message merge:=YaoK+message+merge.
Definition YaoU message merge:=YaoL+YaoT message merge.
Definition YaoV message merge:=YaoM+4*YaoU message merge.
Ltac YaoW D fn body args result H:=let L:=fresh in assert(L:FLOOKUP Yi(strlit fn)=Some(args,(Yh body,result)))by(vm_compute;reflexivity);rewrite L in D;injection D as _<- _;exact H.
Lemma YaoX {F} root(start:state 64 F)message merge:YbY root start(Yh guestFn_process_message_call)message ->YbY root start(Yh guestFn_incorporate_tx_into_block)merge ->YbY root start(Yh guestFn_process_unchecked_system_transaction) (YaoT message merge).
Proof.
intros M B;set(cost:=fun f=>if bool_decide(f=strlit "process_message_call")then message else merge).
assert(Env:YaoR root start YaoI cost).
{ intros f ps p sh Mem D;change(strlit "process_message_call"=f \/strlit "incorporate_tx_into_block"=f \/False)in Mem.
destruct Mem as[<-|[<-|[]]].
- change(YbY root start p message);YaoW D "process_message_call" guestFn_process_message_call[(strlit "msg",One)]One M.
- change(YbY root start p merge);YaoW D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block(@nil(mlstring*shape))One B. }
pose proof(YaoS _ _ _ _ _ _ Env YaoN)as W.
change(YbY root start(Yh guestFn_process_unchecked_system_transaction) (YaoK+(message+(merge+0))))in W.
unfold YaoT;replace(YaoK+message+merge)with(YaoK+(message+(merge+0)))by lia;exact W.
Qed.
Lemma YaoY {F} root(start:state 64 F)message merge:YbY root start(Yh guestFn_process_unchecked_system_transaction) (YaoT message merge) ->YbY root start(Yh guestFn_process_checked_system_transaction) (YaoU message merge).
Proof.
intro U;set(cost:=fun _:mlstring=>YaoT message merge).
assert(Env:YaoR root start check_sites cost).
{ intros f ps p sh[<-|[]]D;YaoW D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)]One U. }
pose proof(YaoS _ _ _ _ _ _ Env checked_quote)as W.
change(YbY root start(Yh guestFn_process_checked_system_transaction) (YaoL+(YaoT message merge+0)))in W.
rewrite N.add_0_r in W;exact W.
Qed.
Theorem YaoZ {F} root(start:state 64 F)message merge:YbY root start(Yh guestFn_process_message_call)message ->YbY root start(Yh guestFn_incorporate_tx_into_block)merge ->YbY root start(Yh guestFn_process_general_purpose_requests) (YaoV message merge).
Proof.
intros M B;pose proof(YaoY _ _ _ _(YaoX _ _ _ _ M B))as C.
set(cost:=fun _:mlstring=>YaoU message merge).
assert(Env:YaoR root start YaoJ cost).
{ intros f ps p sh[<-|[]]D;YaoW D "process_checked_system_transaction" guestFn_process_checked_system_transaction[(strlit "target",One)]One C. }
pose proof(YaoS _ _ _ _ _ _ Env YaoO)as W.
set(v:=YaoU message merge)in*.
change(YbY root start(Yh guestFn_process_general_purpose_requests) (YaoM+(v+(v+(v+(v+0))))))in W.
unfold YaoV;fold v;replace(YaoM+4*v)with(YaoM+(v+(v+(v+(v+0)))))by lia;exact W.
Qed.
End Qe4.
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
Import QT QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa6.
Local Opaque evaluate.
Import Qa2P QEe.
Definition Yaoa value:N:=if bool_decide(value=YKy)then 0 else 9000.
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
Import QT QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa1 Qam Qa6.
Local Opaque evaluate.
Import Qa2P QbL.
Lemma Yaob {F} (s t:state 64 F)rv:evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->exists ev before,FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) /\ memory s(ev+n2w 64)%w=panSem.Word before/\ eval s(Ybb(strlit "ev")64)=Some(ValWord before).
Proof.
intro Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(gl&u&Read&_).
change(eval s(Ybb(strlit "ev")64)=Some gl)in Read.
destruct(FLOOKUP(globals s) (strlit "ev"))as[[[ev]|fs|tag fs]|]eqn:E;try solve[unfold Ybb,YfH in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite E in Read;discriminate Read].
exists ev;destruct(memory s(ev+n2w 64)%w)as[before]eqn:B;exists before;split;[reflexivity|split;[reflexivity|]].
unfold Ybb in*;cbn[eval]in*;rewrite(YdJ s _ ev 64 E)in*;cbn[ValWord]in*.
destruct(is_wf_shape _ _)in*;try discriminate Read;unfold mem_load in*;cbn[mem_load_f]in*.
destruct(classical_dec _)in*;try discriminate Read;rewrite B;reflexivity.
Qed.
End Qa52.
Module Qbo.
Import Base Classical.
Import panLang.
Import panSem.
Import QaM QJ Qap Qaz QbZ.
Open Scope N_scope.
Fixpoint before_mark(mark:prog 64->bool) (p:prog 64):prog 64:=if mark p then Skip else match p with|Dec k sh e b=>Dec k sh e(before_mark mark b) |Seq a b=>Seq a(before_mark mark b) |DecCall k sh f args b=>DecCall k sh f args(before_mark mark b) |_=>p end.
Lemma before_target mark p:mark p=true ->before_mark mark p=Skip.
Proof. destruct p;intro H;cbn[before_mark];rewrite H;reflexivity. Qed.
Local Opaque evaluate source_work.
  Theorem Yaoc {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall total suffix,source_work YE p s=Some total ->source_work YE target u=Some suffix ->exists t prefix,evaluate(before_mark mark p,s)=(None,t) /\ source_work YE(before_mark mark p)s=Some prefix/\ total+1=prefix+suffix.
Proof.
intro Path;induction Path as[On|k sh e b s v Off V Sh P IH|a b s mid Off A P IH|k sh f args q s pc ls rt v mid Off Entry Call Sh Rt P IH];intros total suffix W S.
- rewrite(before_target _ _ On);exists u,1;split;[rewrite evaluate_eqn;reflexivity|].
split;[rewrite YaS;reflexivity|rewrite W in S;injection S as<-;lia].
- cbn[before_mark];rewrite Off.
assert(Test:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact Sh).
destruct(YaC YE b(set_var k v s))as(j&J).
destruct(IH j suffix J S)as(t&h&Run&H&Eq).
rewrite YaS in W;cbn[work_layer]in W;rewrite V,Test,<-YaS in W.
change(YiK(YE(Dec k sh e b)) (source_work YE b(set_var k v s))=Some total)in W.
rewrite J in W;injection W as<-.
eexists _,(YE(Dec k sh e b)+h);split.
+rewrite evaluate_eqn;cbn[evaluate_body];rewrite V,Test;unfold set_var in Run;rewrite Run;reflexivity.
+split;[rewrite YaS;cbn[work_layer];rewrite V,Test,<-YaS;change(YiK(YE(Dec k sh e b)) (source_work YE(before_mark mark b) (set_var k v s))=Some(YE(Dec k sh e b)+h));rewrite H;reflexivity|lia].
- cbn[before_mark];rewrite Off.
destruct(YaC YE a s)as(i&I).
destruct(YaC YE b mid)as(j&J).
destruct(IH j suffix J S)as(t&h&Run&H&Eq).
exists t,(1+(i+h));split.
+rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact Run.
+rewrite YaS in W|-*;cbn[work_layer]in W|-*;rewrite A,<-!YaS,I in W|-*.
rewrite J in W;rewrite H;injection W as<-;change(Some(1+(i+h))=Some(1+(i+h)) /\ 1+(i+j)+1=1+(i+h)+suffix);split;[reflexivity|lia].
- cbn[before_mark];rewrite Off.
destruct Entry as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
assert(Shapes:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
set(entry:=set_locals ls(dec_clock s))in*;set(cont:=set_var k v(set_locals(locals s)mid))in*.
destruct(YaC YE pc entry)as(i&I).
destruct(YaC YE q cont)as(j&J).
destruct(IH j suffix J S)as(t&h&Run&H&Eq).
set(local:=YE(DecCall k sh f args q)).
eexists _,(local+(i+h));split.
+rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Clock,fix_clock_evaluate;fold entry;rewrite Call,Shapes;fold cont;rewrite Run;reflexivity.
+rewrite YaS in W|-*;cbn[work_layer]in W|-*;unfold YgT in W|-*;rewrite Args,Look,Clock in W|-*;fold entry in W|-*;rewrite Call,Shapes,I in W|-*;fold cont in W|-*;rewrite J in W;rewrite H;injection W as<-.
change(Some(local+(i+h))=Some(local+(i+h)) /\ local+(i+j)+1=local+(i+h)+suffix);split;[reflexivity|lia].
Qed.
End Qbo.
Module QeA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo QaM Qa5 QJ Qak QWs QT Qgn.
Open Scope N_scope.
Definition transaction_prefix:=before_mark YnP Yaf.
Example transaction_message_path:prefix_target YnP[]Yaf=Some YcQ.
Proof. reflexivity. Qed.
Example message_settlement_site:Yd4=Yao9.
Proof. reflexivity. Qed.
Lemma Yaod {F} key sh f args q(s t:state 64 F)ret:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate].
rewrite Z in E;discriminate.
Qed.
Lemma YUI {F} key sh f args q root(start s t:state 64 F)out vs body ls rt v z:reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return out),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->reached root start q(set_var key v(set_locals(locals s)z)).
Proof.
intros R E Args Look Call;destruct(Yzh _ _ _ _ _ _ _ _ _ _ R E)as(vs' &b&l&r&val&mid&last&A&L&_&Run&Cont&_).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-.
rewrite Call in Run;injection Run as<- <-;exact Cont.
Qed.
  End QeA.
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
Import QT QN QU Qab Qaj QaM QJ QbL QZ Qde Qa2S.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Definition Yaoe tail:=DecCall(strlit "need")One(strlit "add_sat") [YJc "access_cost";RField 0(YJc "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YJc "need"])tail).
Definition Yaof:=If(Cmp Equal(YJc "warm") (panLang.Const(n2w 0))) (panLang.Assign Local(strlit "access_cost") (panLang.Const(n2w 3000)))panLang.Skip.
Definition Y40 tail:=Dec(strlit "access_cost")One(panLang.Const(n2w 100)) (Seq Yaof(Yaoe tail)).
Definition Yaog(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "access_cost")|_=>false end.
Definition after_access p:=match find_binding(strlit "need")p with Some(DecCall _ _ _ _(Seq _ tail))=>tail|_=>panLang.Skip end.
Definition Yaoh {F} (p:prog 64) (origin paid next:state 64 F)out before after fee:Prop:=exists(entry last:state 64 F)ev rv,reached p origin(Yh guestFn_charge_gas)entry/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) /\ Yl entry ev 64=panSem.Word before/\ Ya entry(strlit "amount")fee/\ evaluate(Yh guestFn_charge_gas,entry)=(Some(panSem.Return rv),paid) /\ Yl paid ev 64=panSem.Word after/\ w2n after+w2n fee=w2n before/\ 100<=w2n fee/\ Yx next=Yx paid/\ evaluate(after_access p,next)=(Some(panSem.Return out),last).
End Qa53.
Module QHV.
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
Import QT QN QEe Qam QfI Qaj Qab QaM Qdc Qde.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yaoi:exp 64:=panLang.RStruct(repeat(Const(n2w 0))4).
Definition Yaoj:list(exp 64):=[Yaoi;loc "gw";Ybb(strlit "ev")64;Const(n2w 0);Const(n2w 0)].
Definition Yaok:=Call(Some(None,None)) (strlit "charge_gas") [RField 0(loc "mcg")].
Definition Yaol tail:=DecCall(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")Yaoj(Seq Yaok tail).
Definition request_site tail:=DecCall(strlit "gw")One(strlit "sat_word") [loc "gasv"] (Yaol tail).
Definition Yun(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "gw")|_=>false end.
Definition YPY(p:prog 64):=match find_binding(strlit "mcg")p with Some(DecCall _ _ _ _(Seq _ tail))=>tail|_=>Skip end.
Definition Yaom f:=let p:=Yh f in prefix_target Yun[]p=Some(request_site(YPY p)).
Example checked_reserve_paths:Yaom guestFn_op_staticcall/\ Yaom guestFn_op_delegatecall.
Proof. split;reflexivity. Qed.
Definition Yaon request left:=FEMPTY|++List.combine(map strlit["value";"gas";"gas_left";"memory_cost";"extra_gas"]) [YKy;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma Yaoo request left:lookup_code Yi(strlit "calculate_message_call_gas") [YKy;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] =Some(Yh guestFn_calculate_message_call_gas,(Yaon request left,Comb[One;One])).
Proof.
unfold lookup_code;assert(D:FLOOKUP Yi(strlit "calculate_message_call_gas")=Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)], (Yh guestFn_calculate_message_call_gas,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Example reserve_pure:arithmetic_body(arithmetic_function 2) (Yh guestFn_calculate_message_call_gas)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yaop {F} (s t:state 64 F)request left out:code s=Yi ->evaluate(Yh guestFn_calculate_message_call_gas,set_locals(Yaon request left)s)=(Some(panSem.Return out),t) ->exists child,out=panSem.RStruct[ValWord child;ValWord child] /\ w2n child=N.min(w2n request) (w2n left-w2n left/64) /\ Yx t=Yx s.
Proof.
intros C E;set(st:=set_locals(Yaon request left)s)in*.
destruct(YaSf st t left request out C eq_refl eq_refl eq_refl eq_refl E)as(stipend&_&Zero&child& -> &Clamp).
rewrite(Zero eq_refl),(proj1 WORD_ADD_0).
exists child;split;[reflexivity|split;[exact Clamp|]].
exact(YTH _(@YtZ F 2)_ reserve_pure st t _ C E).
Qed.
End QHV.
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
Import QT QU Qam QaI QaN QeR Qa1 Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yaoq {F} (s t:state 64 F)ev before amount ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->eval s(Ybb(strlit "ev")64)=Some(ValWord before) ->evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->exists prior,Yl s ev 184=panSem.Word prior/\ Yl t ev 184=panSem.Word(prior+amount)%w/\ globals t=globals s.
Proof.
intros Ev Amt Gas E;unfold Yh in E;cbn[guestFn_charge_gas body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(gl&u&Loaded&Body& ->).
change(eval s(Ybb(strlit "ev")64)=Some gl)in Loaded;rewrite Gas in Loaded;injection Loaded as<-.
set(entry:=set_var(strlit "gl") (ValWord before)s)in*.
destruct(YOa _ _ _ _ _ _ _ Body)as(_&Stores).
assert(G:Ya entry(strlit "gl")before/\ Ya entry(strlit "amount")amount).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as[Bal Cost].
destruct(YcV _ _ _ _ _ _ Stores)as(x&Debit&Next).
assert(Diff:eval entry(Op Sub[Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(before-amount)%w))by(cbn[eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof(YdJ entry _ ev 64 Ev)as Slot.
destruct(YbQ _ _ _ _ _ _ Slot Diff Debit)as(_&_&FirstOther).
destruct(Ybm _ _ _ _ Debit)as(Loc&Globals).
destruct(YcV _ _ _ _ _ _ Next)as(y&Charge&Run).
destruct(Yuq _ _ _ _ Charge)as(val&Sum).
destruct(YBt _ _ _ _ Sum)as(left&right&ReadOld&Amount& ->).
assert(EvX:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Globals;exact Ev).
destruct(YbQ _ _ _ _ _ _(YdJ x _ ev 184 EvX)Sum Charge)as(_&New&_).
assert(ReadAmount:Ya x(strlit "amount")right)by exact Amount.
unfold Ya in ReadAmount;rewrite Loc,Cost in ReadAmount;injection ReadAmount as<-.
pose proof(YmE _ _ _ _(YdJ x _ ev 184 EvX)ReadOld)as Old.
pose proof(proj2(Ybm _ _ _ _ Charge))as Gy.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_);[injection Run as<- <-|discriminate Run].
exists left;split;[|split].
- unfold Yl;rewrite<-Old,FirstOther;[reflexivity|].
intro Eq;apply(proj1(YdC ev 184 64 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate.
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
Import QT QN Qam Qab QaM QJ QbL Qdc Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QHV.
Import asm.
Definition Yaor:=panLang.Store(YfH(strlit "ev")184) (Op Sub[Ybb(strlit "ev")184;RField 1(loc "mcg")]).
Definition YOb p:=match YPY p with Seq _ q=>q|_=>panLang.Skip end.
Lemma Yaos {F} (s:state 64 F)x y v:eval s(Op Sub[x;y])=Some v ->exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ v=ValWord(a-b)%w.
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
Import Qa53 Qbo QaM QJ QT QbQ Qbf QSV.
Open Scope N_scope.
Definition Yaot(p:prog 64):=match p with|Seq(If _(Call _ f _)Skip)_=>bool_decide(f=strlit "warm_address") |_=>false end.
Definition Yaou f:=before_mark Yaot(Yh f).
Definition prefix_price f:=Ydp(YaN Y1G) (Yaou f).
Definition access_cut f:=let p:=Yh f in prefix_target Yaot[]p=Some(after_access p).
Definition Yaov:=793210000270723822281.
End Qa56.
Module Qa57.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbZ QT Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qa56 QaM.
Definition Yaow:=(Yaov-1+83+4+48+99)/100.
  End Qa57.
Module Qcp.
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
Import Qbb QT QU Qao QN Qam Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa6 QuX Qbd QbZ.
Import QaF Qab QbT Qsb.
Import FrameIterationWork QfR QaR.
Import Qa4 QcR.
Definition YbH {F} (s t:state 64 F)k:=exists mid u j,evaluate(YeC,YaX s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yj mid=Yj s/\ evaluate(Ybo,mid)=(None,u) /\ source_work YE Ybo mid=Some j/\ Yj t=Yj u/\ (k=12+j \/k=19+j \/k=31+j).
Lemma Yaox {F} (s t:state 64 F):Yj t=Yj s ->YUa s ->YUa t.
Proof.
intros Same Mark;change(YUa(Yj t));rewrite Same;exact Mark.
Qed.
Theorem Yaoy {F} (s t:state 64 F)k:YUa s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->exists mid u j,evaluate(YeC,YaX s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yj mid=Yj s/\ evaluate(Ybo,mid)=(None,u) /\ source_work YE Ybo mid=Some j/\ Yj t=Yj u/\ k=12+j.
Proof.
intros Stop E W;destruct(Yahw _ _ _ _ _ _ _ E W)as(v&u&n& [= <-] &Body&N& -> &K).
destruct(YQN _ _ _ _ _ Body N)as(mid&j&h&Sel&J&Fin&H& ->).
destruct(Yaht(YaX s)mid j Stop Sel J)as(-> & ->).
exists(set_var(strlit "done")(ValWord(n2w 1))(YaX s)),u,h.
split;[exact Sel|];split;[apply YaT|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|change(k=2+(1+9+h))in K;lia]]]]].
Qed.
Theorem Yaoz {F} (s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->YbH s t k \/exists pc(b:word 8)z j,let at_call:=Ybj(YaX s)pc in let entry:=YaY at_call(w2w b)in eval s(Ybb(strlit "ev")0)=Some pc/\ eval at_call Yaq=Some(ValWord(w2w b)) /\ source_work YE dispatcher entry=Some j/\ ((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yj t=Yj z/\ k=44+j) \/ (exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ YUa t/\ h<=95/\ k=44+j+h)).
Proof.
intros C E W;destruct(YlZ _ _ _ C E W)as[Done|(pc&u&b&n&Pc&Byte&Call&N&End& ->)];[left;exact Done|right].
set(at_call:=Ybj(YaX s)pc)in*.
destruct(Yg2 at_call u _ n C Byte Call N)as(z&j&J& [(rv&Run& -> & ->)|(exn&h&Run&Handler&H& ->)]).
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|left;exists rv;split;[exact Run|split;[exact End|lia]]]]].
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|right;exists exn,h;split;[exact Run|]]]].
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
split;[apply(Yaox u t End);exact(Yahs caught u Cz Handler)|].
split;[exact(QA6.YEv YE 3 _ _ YKS caught h Cz H)|lia].
Qed.
End Qcp.
Module Qex.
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
Import QaF Qab QbT.
Import FrameIterationWork QfR QaR.
Import Qa4 QcR Qcp.
Inductive frame_event:Type:= |frame_cleanup(work:N) |opcode_returned(op:word 8) (dispatch:N) |opcode_failed(op:word 8) (dispatch handler:N).
Definition Yap0 e:=match e with|frame_cleanup j=>4+j|opcode_returned _ j=>48+j|opcode_failed _ j h=>48+j+h end.
Fixpoint events_work es:=match es with[]=>0|e::tl=>Yap0 e+events_work tl end.
Definition Ys0 {F} (s t:state 64 F)e:Prop:=match e with|frame_cleanup j=>YbH s t j|opcode_returned b j=>exists pc z rv,let at_call:=Ybj(YaX s)pc in let entry:=YaY at_call(w2w b)in eval s(Ybb(strlit "ev")0)=Some pc/\ eval at_call Yaq=Some(ValWord(w2w b)) /\ source_work YE dispatcher entry=Some j/\ evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yj t=Yj z|opcode_failed b j h=>exists pc z exn,let at_call:=Ybj(YaX s)pc in let entry:=YaY at_call(w2w b)in eval s(Ybb(strlit "ev")0)=Some pc/\ eval at_call Yaq=Some(ValWord(w2w b)) /\ source_work YE dispatcher entry=Some j/\ evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ YUa t/\ h<=95 end.
Inductive frame_events {F}:state 64 F->state 64 F->list frame_event->Prop:= |events_end s:eval s Yar=Some(ValWord(n2w 0)) ->frame_events s s[] |events_next s u t e es:Yan Yar s=true ->Ys0(dec_clock s)u e ->evaluate(YR,dec_clock s)=(None,u) -> (exists j,source_work YE YR(dec_clock s)=Some j/\ 4+j=Yap0 e) ->frame_events u t es ->frame_events s t(e::es).
Lemma Yap1 {F} (s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->exists e,Ys0 s t e/\ 4+k=Yap0 e/\ (YUa s ->exists j,e=frame_cleanup j).
Proof.
intros C E W;destruct(classical_dec(YUa s))as[Stop|Live].
- destruct(Yaoy _ _ _ Stop E W)as(mid&u&j&Select&D&Same&End&J&Final&K).
exists(frame_cleanup k);split;[exists mid,u,j;repeat split;try assumption;auto|split;[reflexivity|eauto]].
- destruct(Yaoz _ _ _ C E W)as[Cleanup|(pc&b&z&j&Pc&Byte&J& [(rv&Run&Final& ->)|(exn&h&Run&Stop&H& ->)])].
+exists(frame_cleanup k);split;[exact Cleanup|split;[reflexivity|eauto]].
+exists(opcode_returned b j);split;[exists pc,z,rv;auto|split;[cbn[Yap0];lia|contradiction]].
+exists(opcode_failed b j h);split;[exists pc,z,exn;auto 8|split;[cbn[Yap0];lia|contradiction]].
Qed.
End Qex.
Module Qa58.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qex FrameIterationWork QbT QaF Qa4 Qap Qaz QT Qam Qbd Qab QaM.
Open Scope N_scope.
Definition Yap2(b:word 8):=(w2n b=?244) || (w2n b=?250).
Definition Yap3 e:=match e with opcode_returned b _=>Yap2 b|_=>false end.
  Inductive access_row {F} (s t:state 64 F) :frame_event ->N ->N ->N ->Prop:= |other_access_row e:Yap3 e=false ->Ys0 s t e ->access_row s t e 0 0(Yap0 e) |paid_access_row b j pc z rv f paid next inner before after fee prefix remainder(suffix:state 64 F) :Yap2 b=true ->let at_call:=Ybj(YaX s)pc in let entry:=YaY at_call(w2w b)in eval s(Ybb(strlit "ev")0)=Some pc ->eval at_call Yaq=Some(ValWord(w2w b)) ->evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) ->Yj t=Yj z ->source_work YE dispatcher entry=Some j -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->Yaoh(Yh f) (set_locals FEMPTY(dec_clock entry))paid next inner before after fee ->caller_path Yaot(after_access(Yh f))suffix(Yh f) (set_locals FEMPTY(dec_clock entry)) ->source_work YE(after_access(Yh f))suffix=Some remainder ->48+j=prefix+remainder ->prefix<=Yaow*w2n fee ->access_row s t(opcode_returned b j) (w2n fee)prefix remainder.
Inductive access_trace {F}:state 64 F ->state 64 F ->list frame_event ->list N ->list N ->list N ->Prop:= |access_end s:access_trace s s[] [] [] [] |access_next s u t e es fee prefix rest fees prefixes rests:access_row(dec_clock s)u e fee prefix rest ->evaluate(YR,dec_clock s)=(None,u) ->access_trace u t es fees prefixes rests ->access_trace s t(e::es) (fee::fees) (prefix::prefixes) (rest::rests).
End Qa58.
Module Qsu.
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
Import QaM QJ QhS Qam QZ QaI Qmk Qa6 QeR QT QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yap4(p:prog 64):=match p with Seq(If _ _ _)_=>true|_=>false end.
Definition Yap5:=List.map strlit["gas";"reservoir"].
Definition Yap6:=match prefix_target Yap4 Yap5(Yh guestFn_generic_call)with|Some p=>p|None=>panLang.Skip end.
Definition Yvo off key:=panLang.Store(YfH(strlit "ev")off) (Op Add[Ybb(strlit "ev")off;Var Local(strlit key)]).
Definition YyG:=match Yap6 with Seq(If g(Seq _(Seq _ tail))panLang.Skip)q=>(g,tail,q) |_=>(panLang.Const(n2w 0),panLang.Skip,panLang.Skip)end.
Definition Yap7 tail:=Seq(Yvo 64 "gas") (Seq(Yvo 72 "reservoir")tail).
Definition Yap8(e:exp 64):=match e with panLang.Const w=>bool_decide(w=n2w 1)|_=>false end.
Lemma Yap9 {F} (s t:state 64 F)v:evaluate(snd YyG,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 1).
Proof.
apply(YOc Yap8(fun v=>v=ValWord(n2w 1))).
- intros e T st x E;destruct e;try discriminate T;apply bool_decide_spec in T;subst;injection E;auto.
- reflexivity.
Qed.
Lemma YapA {F} (s t:state 64 F)off key:evaluate(Yvo off key,s)=(None,t) ->exists ev a b,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Ya s(strlit key)b/\ Yl s ev off=panSem.Word a/\ Yl t ev off=panSem.Word(a+b)%w/\ (forall x,x<>(ev+n2w off)%w ->memory t x=memory s x).
Proof.
intro E;destruct(Yuq _ _ _ _ E)as(v&V).
destruct(YBt _ _ _ _ V)as(a&b&A&B& ->).
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]|fs|tag fs]|]eqn:P;try solve[unfold Ybb,YfH in A;cbn[eval extra.OPT_MMAP]in A;rewrite P in A;discriminate].
exists ev,a,b;split;[reflexivity|split;[exact B|]].
pose proof(YdJ s _ ev off P)as Addr.
split;[exact(YmE _ _ _ _ Addr A)|exact(proj2(YbQ _ _ _ _ _ _ Addr V E))].
Qed.
  End Qsu.
Module QCe.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qsu QaM Qap Qaz QbZ QT QJ QSV.
Open Scope N_scope.
Definition YR3:=Yap7(snd(fst YyG)).
Local Opaque YE evaluate source_work Yh.
End QCe.
Module Qly.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo QT QaM Qaz QbZ QSV.
Open Scope N_scope.
Definition YgC(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_call")|_=>false end.
Definition Ydw p:=before_mark YgC p.
Definition Ylp p:=match prefix_target YgC[]p with Some(DecCall _ _ _ args q)=>(args,q)|_=>([],Skip)end.
Import extra.
Import finite_map.
Import QJ.
Definition Y6N p:=let '(args,q):=Ylp p in DecCall(strlit "started")One(strlit "generic_call")args q.
Definition YapB:=9942929155795913808849599892253760723394554302685421378526551.
Local Opaque evaluate source_work.
End Qly.
Module QAD.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qaz QbZ QSV.
Open Scope N_scope.
Import finite_map.
Import QN Qly QJ.
Local Opaque evaluate source_work Yi Yh.
Lemma YapC(vs:list(panSem.v 64))b ls rt:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)) ->b=Yh guestFn_generic_call.
Proof.
unfold lookup_code.
assert(D:exists ps,FLOOKUP Yi(strlit "generic_call")=Some(ps,(Yh guestFn_generic_call,One))).
{ eexists;vm_compute;reflexivity. }
destruct D as(ps&D);rewrite D;destruct(_&&_)%bool;[congruence|discriminate].
Qed.
Definition YapD:=YapB+51.
End QAD.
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
Import QT QN QU Qa1 Qam Qax Qj4 QaA QbL Qet QdF QfD QcG QZ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qwv QsC QaO Qc5 QlV QaN QaI Qmk QxU QeR QkB Qao Qa6 QB5 Qft QvT.
Definition local_arg name:exp 64:=Var Local(strlit name).
Definition parent_load off:exp 64:=panLang.Load One(QU.increment(strlit "pm") (n2w off)).
Definition YapE:list(N*exp 64):=[(0,parent_load 0);(8,parent_load 8);(16,local_arg "caller");(24,local_arg "target");(32,local_arg "current_target")].
Definition YapF:list(N*exp 64):=[(88,local_arg "data");(96,local_arg "data_n");(104,local_arg "code_address");(112,local_arg "code");(120,local_arg "code_n")].
Fixpoint write_fields(fields:list(N*exp 64)) (tail:prog 64):=match fields with[]=>tail|(k,e)::rest=>Seq(Store(message_slot k)e) (write_fields rest tail)end.
Definition scalar_args:=List.map strlit["caller";"target";"current_target";"data";"data_n";"code_address";"code";"code_n"].
Definition scalar_inputs {F} (s:state 64 F):=forall key,List.In key scalar_args ->exists w,Ya s key w.
Definition YapG(e:exp 64):Prop:=match e with|panLang.Load One _=>True|Var Local key=>List.In key scalar_args|_=>False end.
Lemma YapH {F} (s t:state 64 F)m off rhs:Ya s(strlit "m")m ->scalar_inputs s ->YapG rhs ->evaluate(Store(message_slot off)rhs,s)=(None,t) ->forall a,a<>(m+n2w off)%w ->memory t a=memory s a.
Proof.
intros M Scalar Narrow E;destruct rhs;cbn[YapG]in Narrow;try contradiction.
- destruct v;try contradiction;destruct(Scalar _ Narrow)as(val&V);exact(proj2(proj2(local_store_frame s t m _ val off M V E))).
- destruct s0;try contradiction;exact(YaXL _ _ _ _ _(Ybg s _ _ _ M)E).
Qed.
Lemma YapI {F} fields tail(s t:state 64 F)m ret:Ya s(strlit "m")m ->scalar_inputs s ->List.Forall(fun f=>YapG(snd f))fields ->evaluate(write_fields fields tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\ (forall a,YaeN m a(List.map fst fields) ->memory u a=memory s a) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as[|[off rhs]rest IH];intros s M Scalar Types Run.
- exists s;auto.
- inversion Types as[|? ? Head Tail];subst.
destruct(YcV _ _ _ _ _ _ Run)as(v&Step&Next).
destruct(Ybm _ _ _ _ Step)as(Loc&_).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Loc;exact M).
assert(Sv:scalar_inputs v)by(intros key K;destruct(Scalar key K)as(w&Val);exists w;unfold Ya;rewrite Loc;exact Val).
destruct(IH v Mv Sv Tail Next)as(u&Lu&Frame&End).
exists u;split;[congruence|split;[|exact End]];intros a Out;rewrite Frame.
+exact(YapH _ _ _ _ _ M Scalar Head Step a(Out off(or_introl eq_refl))).
+intros k In;apply Out;right;exact In.
Qed.
Definition YapJ tail:prog 64:=Seq(Store(message_slot 40) (local_arg "gas")) (Seq(Store(message_slot 48) (local_arg "reservoir")) (Seq(Store(message_slot 56) (local_arg "value")) (write_fields YapF tail))).
Example checked_message_program:YaeK=write_fields YapE(YapJ YaeL).
Proof. reflexivity. Qed.
Lemma YapK:List.Forall(fun f=>YapG(snd f))YapF.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma YapL:List.Forall(fun f=>YapG(snd f))YapE.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma YapM {F} (s t:state 64 F)m a b c d:Ya s(strlit "m")m ->FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->evaluate(Store(message_slot 56) (local_arg "value"),s)=(None,t) ->forall x,YaeN m x[56;64;72;80] ->memory t x=memory s x.
Proof.
intros M V E x Out;rewrite(YaSt s t(message_slot 56) (local_arg "value")m 56 a b c d(Ybg s _ _ _ M)V E x).
assert(D0:=Out 56 ltac:(cbn;auto));assert(D1:=Out 64 ltac:(cbn;auto));assert(D2:=Out 72 ltac:(cbn;auto));assert(D3:=Out 80 ltac:(cbn;auto)).
cbn[limb_writes written_value];repeat match goal with|- context[if decide ?P then _ else _]=>destruct(decide P) ;[contradiction|]end;reflexivity.
Qed.
Definition YapN {F} (s:state 64 F)gas bank:=scalar_inputs s/\ Ya s(strlit "gas")gas/\ Ya s(strlit "reservoir")bank/\ (exists a b c d,FLOOKUP(locals s) (strlit "value")=Some(quad a b c d)) /\ exists transfer static disable,Ya s(strlit "transfer")transfer/\ Ya s(strlit "is_static")static/\ Ya s(strlit "disable_pre")disable.
End MessageFields.
Module QRi.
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
Import QT QN QU Qax Qj4 QbL Qet QdF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk QkB Qao Qa6.
Import MessageFields Qkb.
Import alignment.
Lemma YapO {F} (s t:state 64 F)fp sp ret:code s=Yi ->FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->evaluate(Yh guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\ w2n fp<=w2n m/\ w2n m+176<=w2n sp/\ forall a,Yye m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&sh&value&u&v&A&L&Alloc&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yz4 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yzk(n2w 176)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S&F0&Above&Room& -> &Mem&_).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in S;rewrite Sp in S;injection S as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(m:=YqL(n2w 176)sp)in*;specialize(Room Ordered);change(w2n m+176<=w2n sp)in Room.
assert(Al:aligned 3 m=true)by(unfold m,YqL;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Body)as(vs&p&lc&rt&rv&z&Args&Look&Clear&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite M in Args;injection Args as<-.
destruct(YaGm entry z m _ _ _ _(eq_trans Cu C)Look Al ltac:(pose proof(w2n_lt sp);lia)Clear)as(_&Clean).
pose proof(YuE _ _ _ _ End)as V;change(FLOOKUP(locals entry) (strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YM1 in End;subst v;exists m;repeat split;try assumption;try reflexivity.
intros a Out;change(memory z a=memory s a);rewrite Clean by exact Out;change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma YapP {F} (s z:state 64 F)parent m gas bank:YapN s gas bank ->let next:=set_var(strlit "m") (ValWord m) (set_locals(locals(set_var(strlit "pm") (ValWord parent)s))z)in YapN next gas bank.
Proof.
intros(Sc&G&B&Q&tr&static&dis&T&S&D)next.
split.
- intros key In;destruct(Sc key In)as(w&Val);exists w.
unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
cbn[scalar_args List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;exact Val.
- destruct Q as(a&b&c&d&V);split;[|split;[|split;[exists a,b,c,d|exists tr,static,dis;repeat split]]];unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End QRi.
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
Import QT QN QU Qa1 Qam Qax Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QaN Qmk Qao Qa6 QB5.
Import MessageFields.
Import alignment.
Import QRi QkN.
Lemma YapQ {F} n p(s t:state 64 F)v:evaluate(p,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s/\ evaluate(after_stores n p,u)=(Some(panSem.Return v),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|exact Run]).
destruct p1;try(exists s;split;[reflexivity|exact Run]).
destruct(YcV _ _ _ _ _ _ Run)as(u&Store&More).
destruct(IH _ _ More)as(z&Loc&Tail).
exists z;split;[rewrite Loc;exact(proj1(Ybm _ _ _ _ Store))|exact Tail].
Qed.
Definition YapR:=List.skipn 2 YapF.
Example length_store_suffix:after_stores 9 YaeK=Seq(Store(message_slot 96)(local_arg "data_n")) (write_fields YapR YaeL).
Proof. reflexivity. Qed.
Theorem YapS {F} (s t:state 64 F)m parent gas bank n transfer ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->YapN s gas bank ->Ya s(strlit "data_n")n ->Ya s(strlit "transfer")transfer ->evaluate(YaeK,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\Yl t m 96=panSem.Word n/\Yl t m 136=panSem.Word transfer.
Proof.
intros M P(Sc&G&B&V&tr&stat&dis&Tr&St&Dis)N Tr' E;unfold Ya in Tr';rewrite Tr in Tr';injection Tr' as<-.
destruct(YapQ 9 _ _ _ _ E)as(u&Loc&Run).
rewrite length_store_suffix in Run;destruct(YcV _ _ _ _ _ _ Run)as(v&Store&More).
destruct(local_store_frame u v m(strlit "data_n")n 96 ltac:(unfold Ya;rewrite Loc;exact M)ltac:(unfold Ya;rewrite Loc;exact N)Store)as(Lv&Cell&Other).
assert(Sv:scalar_inputs v)by(unfold scalar_inputs,Ya;rewrite Lv,Loc;exact Sc).
destruct(YapI YapR _ _ _ m ret ltac:(unfold Ya;rewrite Lv,Loc;exact M)Sv ltac:(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12)More)as(z&Lz&Keep&End).
assert(L:locals z=locals s)by congruence.
destruct(YaeP z t m parent tr stat dis ret)as(d&Old&Result&Depth&Flag&Last);try solve[unfold Ya;rewrite L;assumption];try exact End.
split;[exact Result|split;[|exact Flag]];unfold Yl;rewrite Last,Keep;[exact Cell| |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.
Theorem YapT {F} (s t:state 64 F)fp sp gas bank n transfer ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapN s gas bank ->Ya s(strlit "data_n")n ->Ya s(strlit "transfer")transfer ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\Yl t m 96=panSem.Word n/\Yl t m 136=panSem.Word transfer.
Proof.
intros C Sp Fp Order Args N T E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(YTj _ _ _ Read)as([parent] & ->).
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&V&Look&New&Fields& ->).
injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[code set_var set_locals]in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?st)=_=>destruct(YapO st u fp sp val C Sp Fp Order New)as(m& -> &_)end.
lazymatch type of Fields with evaluate(_,?st)=_=>exists m;exact(YapS st z m parent gas bank n transfer ret eq_refl eq_refl(YapP s u parent m gas bank Args)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T)Fields)end.
Qed.
End Qa59.
Module QsO.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Fixpoint YapU(p:prog 64):prog 64:=match p with|Seq(Call _ f _)q=>if bool_decide(f=strlit "start_child")then p else YapU q|Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>YapU q|_=>Skip end.
Definition launch_tail:prog 64:=Seq(Call(Some(None,None)) (strlit "start_child") [local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)]) (panLang.Return(panLang.Const(n2w 1))).
Fixpoint YoX(p:prog 64):prog 64:=match p with|DecCall _ _ f _ q=>if bool_decide(f=strlit "child_message")then p else YoX q|Seq _ q|Dec _ _ _ q=>YoX q|_=>Skip end.
Definition YapV:=List.map local_arg["caller";"to";"to";"gas";"reservoir";"value";"call_data";"in_size";"code_address";"code";"code_n";"transfer";"is_static";"disable_pre"].
Lemma YapW:YoX(Yh guestFn_generic_call)=DecCall(strlit "cm")One(strlit "child_message")YapV launch_tail.
Proof. reflexivity. Qed.
End QsO.
Module QmO.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qex FrameIterationWork Qa4 Qap Qaz QT Qab QaM.
Open Scope N_scope.
Import Qa58 QN QJ QhS QCe Qsu QsO QSV QbZ.
Definition YWZ:=panLang.If(fst(fst YyG))YR3 panLang.Skip.
Import panLang.
Import panProps.
Import extra.
Import Qao.
Definition launch_args:=match launch_tail with Seq(Call _ _ args)_=>args|_=>[]end.
Local Opaque evaluate source_work Yi.
  Fixpoint ends_in_return(p:prog 64):bool:=match p with|Seq _ q=>ends_in_return q|panLang.Return _=>true|_=>false end.
Lemma YapX {F} p:ends_in_return p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate.
- intros Q s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]mid];[discriminate|exact(IHp2 Q mid t E)].
- intros _ s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(_<=?_)|];discriminate.
Qed.
Lemma YapY {F} (s u:state 64 F) :evaluate(YWZ,s)=(None,u) ->u=s/\ source_work YE YWZ s=Some 10.
Proof.
unfold YWZ;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(fst(fst YyG)))as[[[w]| | ]|]eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0)))eqn:Taken.
- exfalso;exact(YapX YR3 eq_refl _ _ E).
- rewrite evaluate_eqn in E;injection E as<-;split;[reflexivity|].
rewrite YaS;cbn[work_layer];rewrite G,Taken;reflexivity.
Qed.
Lemma YapZ {F} (s t:state 64 F)rv:evaluate(YWZ,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
apply(YOc(fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun rv=>rv=ValWord(n2w 0))).
- intros e Test st v E;destruct e;try discriminate Test;apply bool_decide_spec in Test;subst;injection E;auto.
- reflexivity.
Qed.
End QmO.
Module QCA.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qex FrameIterationWork Qa4 Qap Qaz QT QU Qab QaM.
Open Scope N_scope.
Import Qa58 QfD QN QJ QSV QbZ.
Definition Y3C(p:panLang.prog 64):=match p with panLang.Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_start")|_=>false end.
Import QlV QfD.
Import panLang.
Import panProps.
Import extra.
Definition Yapa:=Ykk(strlit "frame_start").
Definition YiP {F} (s:state 64 F):=set_var(strlit "csnap")(ValWord(n2w 0))s.
Local Opaque evaluate source_work Yi Yh.
Lemma Yapb {F} (s:state 64 F):Ya s(strlit "kind") (n2w 1) ->evaluate(YgM,YiP s)=(None,YiP s) /\ source_work YE YgM(YiP s)=Some 5.
Proof.
intro K;assert(V:eval(YiP s)(Var Local(strlit "kind"))=Some(ValWord(n2w 1)))by(change(FLOOKUP((locals s) |+ (strlit "csnap",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 1)));rewrite FLOOKUP_UPDATE;exact K).
set(g:=match YgM with If g _ _=>g|_=>Const(n2w 0)end).
assert(G:eval(YiP s)g=Some(ValWord(n2w 0))).
{ change(eval(YiP s)(Cmp asm.Equal(Var Local(strlit "kind"))(Const(n2w 2)))=Some(ValWord(n2w 0))).
cbn[eval];change(FLOOKUP(locals(YiP s))(strlit "kind")=Some(ValWord(n2w 1)))in V;rewrite V;reflexivity. }
set(b:=match YgM with If _ b _=>b|_=>Skip end).
change(evaluate(If g b Skip,YiP s)=(None,YiP s) /\ source_work YE(If g b Skip)(YiP s)=Some 5).
split;[rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;rewrite evaluate_eqn;reflexivity|rewrite YaS;cbn[work_layer];rewrite G;reflexivity].
Qed.
Lemma Yapc:lookup_code Yi(strlit "frame_start") (@nil(panSem.v 64))=Some(Yh guestFn_frame_start,(FEMPTY,One)).
Proof. unfold lookup_code;assert(D:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
rewrite D;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End QCA.
Module Qa5A.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qex FrameIterationWork QbT QaF Qa4 Qap Qaz QT Qam Qbd Qab QaM.
Open Scope N_scope.
Import Qa58 QAD QJ.
Definition Yapd:=YapD+7651819651708+135.
Definition remaining_launch(flag:panSem.v 64)j:=if bool_decide(flag=ValWord(n2w 1))then j else 0.
Definition Yape {F} (s:state 64 F)op j residual:=exists f(entry mid:state 64 F)flag work, (op=244/\ f=guestFn_op_delegatecall \/op=250/\ f=guestFn_op_staticcall) /\ reached(Yh f) (set_locals FEMPTY(dec_clock s)) (Yh guestFn_generic_call)entry/\ evaluate(Yh guestFn_generic_call,entry)=(Some(panSem.Return flag),mid) /\ source_work YE(Yh guestFn_generic_call)entry=Some work/\ residual=remaining_launch flag work/\ 48+j<=Yapd+residual.
Definition Yapf {F} (s t:state 64 F)e residual:=match e with opcode_returned b j=>if Yap2 b then exists pc z rv,let at_call:=Ybj(YaX s)pc in let entry:=YaY at_call(w2w b)in eval s(Ybb(strlit "ev")0)=Some pc/\ eval at_call Yaq=Some(ValWord(w2w b)) /\ evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yj t=Yj z/\ Yape entry(w2n b)j residual else residual=Yap0 e|_=>residual=Yap0 e end.
Inductive launch_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:= |launch_end s:launch_trace s s[] [] |launch_next s u t e es r rs:Yapf(dec_clock s)u e r ->evaluate(YR,dec_clock s)=(None,u) ->launch_trace u t es rs ->launch_trace s t(e::es) (r::rs).
End Qa5A.
Module Qa5B.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qex FrameIterationWork QbT QaF Qa4 Qap Qaz QT Qam Qab QaM.
Open Scope N_scope.
Import Qa58 QJ QSV QbZ Qa5A.
Definition Yapg:=6416369603881+5856480364930.
Definition Yaph {F} f(s:state 64 F)k:=exists entry mid out,reached(Yh f)s(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),mid) /\ source_work YE(Yh guestFn_frame_start)entry=Some k.
Definition Yapi {F} (s:state 64 F)e r:=match e with opcode_returned b _=>if Yap2 b then r=0 \/exists pc f,eval s(Ybb(strlit "ev")0)=Some pc/\ (w2n b=244/\ f=guestFn_op_delegatecall \/w2n b=250/\ f=guestFn_op_staticcall) /\ let at_call:=Ybj(YaX s)pc in eval at_call Yaq=Some(ValWord(w2w b)) /\ Yaph f(set_locals FEMPTY(dec_clock(YaY at_call(w2w b))))r else r=Yap0 e|_=>r=Yap0 e end.
Inductive start_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:= |start_end s:start_trace s s[] [] |start_next s u t e es r rs:Yapi(dec_clock s)e r ->evaluate(YR,dec_clock s)=(None,u) ->start_trace u t es rs ->start_trace s t(e::es) (r::rs).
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
Import QN QU Qkb.
Open Scope N_scope.
Import Qaj QcZ QT.
Import Ast.
Import Qab.
Section ProtectedGlobal.
Variable key:mlstring.
Definition global_call {F} f:=forall(vs:list(panSem.v 64))pc ls sh,lookup_code Yi f vs=Some(pc,(ls,sh)) ->forall(s t:state 64 F)r,code s=Yi ->evaluate(pc,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Definition global_env {F} allow:=forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame(p:prog 64) :=match p with|Assign Global dst _=>bool_decide(dst<>key) |panLang.Break|panLang.Continue|ShMemStore _ _ _|ExtCall _ _ _ _ _|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _=>true|_=>false end.
Fixpoint globals_check(allow:mlstring->bool) (p:prog 64) :=match p with|Seq a b|If _ a b=>globals_check allow a&&globals_check allow b|While _ b|Dec _ _ _ b=>globals_check allow b|DecCall _ _ f _ b=>allow f&&globals_check allow b|panLang.Call(Some(None,None))f _=>allow f|_=>elementary_global_frame p end.
Definition global_frame {F} p:=forall(s t:state 64 F)r,code s=Yi ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Local Opaque Yi evaluate.
Lemma elementary_globals {F} p:elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn[elementary_global_frame]in Check;try discriminate Check;try match type of Check with(match ?k with Local=>_|Global=>_ end)=_=>destruct k end;intros st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold sh_mem_store in E;repeat first[solve[injection E as<- <-;reflexivity]|solve[injection E as<- <-;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;apply bool_decide_spec in Check;destruct(decide _);congruence]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma Yapj {F} g b:@global_frame F b -> @global_frame F(While g b).
Proof. exact(@Ya8h F _(fun s=>FLOOKUP(globals s)key)g b). Qed.
Lemma globals_check_sound {F} allow: @global_env F allow ->forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn[globals_check];try apply elementary_globals;try(intro Q;apply Yapj,IHp,Q).
all:intros Check st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;reflexivity];destruct(bool_decide _);[|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?x)=_=>exact(IHp Check x _ _ C B)end.
- apply Bool.andb_true_iff in Check as[L R];destruct(evaluate(p1,st))as[[res|]u]eqn:B; [injection E as<- <-;exact(IHp1 L _ _ _ C B)|].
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
Fixpoint routine_keeps_global key(depth:nat) (f:mlstring):bool:=match depth with O=>false|S d=>match FLOOKUP Yi f with|Some(_,(p,_))=>globals_check key(routine_keeps_global key d)p|None=>false end end.
Local Opaque Yi evaluate.
Lemma YuO {F} key depth:@global_env key F(routine_keeps_global key depth).
Proof.
induction depth;intros f H;[discriminate H|].
cbn[routine_keeps_global]in H;destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:Fn;[|discriminate H].
intros vs pc ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(globals_check_sound key _ IHdepth b H).
Qed.
End ProtectedGlobal.
