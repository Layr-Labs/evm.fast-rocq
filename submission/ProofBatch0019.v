From Candidate Require Import ProofBatch0005 ProofBatch0000 ProofBatch0003 ProofBatch0002 ProofBatch0007 ProofBatch0001 ProofBatch0010 ProofBatch0004 ProofBatch0013 ProofBatch0012 ProofBatch0006 ProofBatch0014 ProofBatch0011 ProofBatch0009 ProofBatch0018 ProofBatch0008 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module QmY.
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
Import QcW QbM QCW.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Lemma YapA {F} (s t:state 64 F)rv j:eval s(Ya9(strlit "ev")160)=Some(ValWord(n2w 0)) ->evaluate(Yi guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->source_work YI(Yi guestFn_frame_epilogue)s=Some j ->Yl t=Yl s/\ j=11.
Proof.
intros Err E W.
cbv[Yi guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YaaS p _ _ _ _ _(fun a b v H=>Yiq p eq_refl a b _ H)E W)as(mid&g&h&Choose&G&End&H& ->)end.
lazymatch type of Choose with evaluate(If ?test _ _,_)=_=>assert(Off:eval s test=Some(ValWord(n2w 0)))by(change(eval s(Cmp NotEqual(Ya9(strlit "ev")160) (Const(n2w 0)))=Some(ValWord(n2w 0)));cbn[eval]in*;rewrite Err;reflexivity)end.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite Off in Choose.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Choose.
rewrite evaluate_eqn in Choose;injection Choose as<-.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _<-.
rewrite Ya7 in G,H;cbn[work_layer]in G;rewrite Off in G;injection G as<-;injection H as<-;split;reflexivity.
Qed.
Definition Yo9:prog 64:=match Ybu with If _(Seq _(Seq _(If _ p _)))_=>p|_=>panLang.Skip end.
Example root_finish_quote:YaEE YI 0 Yo9=Some 14.
Proof. vm_compute;reflexivity. Qed.
Lemma YapB {F} g a b(s t:state 64 F)k:eval s g=Some(ValWord(n2w 1)) ->evaluate(If g a b,s)=(None,t) ->source_work YI(If g a b)s=Some k ->exists j,evaluate(a,s)=(None,t) /\ source_work YI a s=Some j/\ k=1+operand_steps g+j.
Proof.
intros G E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
rewrite Ya7 in W;cbn[work_layer]in W;rewrite G in W.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E,W;rewrite<-Ya7 in W.
destruct(YaL YI a s)as(j&J);rewrite J in W;injection W as<-;exists j;auto.
Qed.
Lemma YapC {F} (s t:state 64 F)k:code s=Yh ->Ya s(strlit "done")(n2w 1) ->eval s(Ya9(strlit "ev")160)=Some(ValWord(n2w 0)) ->eval s(Ya9(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->evaluate(Ybu,s)=(None,t) ->source_work YI Ybu s=Some k ->k<=40/\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Err Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(YapB _ _ _ _ _ _ On E W)as(j&Selected&J&K).
destruct(YSx _ _ _ _ _ Selected J)as(u&a&b&Skip&A&Remaining&B& ->).
rewrite evaluate_eqn in Skip;injection Skip as<-;rewrite Ya7 in A;injection A as<-.
destruct(YSx _ _ _ _ _ Remaining B)as(z&c&d&Epi&Cost&Branch&U& ->).
destruct(YCf _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&fin&g&Args&L&Run&G& -> & ->).
assert(Fn:FLOOKUP Yh(strlit "frame_epilogue")=Some([],(Yi guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YapA(set_locals ls(dec_clock s))fin rv g Err Run G)as(Data& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(R:eval start(Ya9(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yl fin) (Ya9(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Ya9(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in*;rewrite R;reflexivity).
destruct(YapB _ _ _ _ _ _ Ctl Branch U)as(h&Finish&H& ->).
assert(Cz:code start=Yh)by(change(code fin=Yh);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YQT YI 0 Yo9 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+11)+(7+h))))in K;lia.
- destruct(Ya3 _ _ _ _ Finish)as(x&_&More);destruct(Ya3 _ _ _ _ More)as(y&_&Put).
destruct(YcY _ _ _ _ Put)as(v& [= <-] & ->);apply YaS.
Qed.
Lemma YapD {F} (s t:state 64 F)k:code s=Yh ->eval s(Ya9(strlit "ev")160)=Some(ValWord(n2w 0)) ->eval s(Ya9(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->YbP s t k ->4+k<=75.
Proof.
intros C Err Root(mid&u&j&_&D&Same&Run&J&End&Which).
assert(Cm:code mid=Yh)by(change(code(Yl mid)=Yh);rewrite Same;exact C).
assert(Em:eval mid(Ya9(strlit "ev")160)=Some(ValWord(n2w 0)))by(change(eval(Yl mid) (Ya9(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Same;exact Err).
assert(Rm:eval mid(Ya9(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by(change(eval(Yl mid) (Ya9(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(YapC mid u j Cm D Em Rm Run J);lia.
Qed.
End QmY.
Module QkZ.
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
Import QcW QbM QCW.
Import ProtectedGlobal QNv QIp QcB QbR QQ.
Definition journal_key:=strlit "journal_n".
Definition journal_guard:=Cmp Lower(Var Local(strlit "snap")) (Var Global journal_key):exp 64.
Definition journal_body:=match Yi guestFn_state_restore with Seq(While _ p)_=>p|_=>panLang.Skip end.
Definition journal_tail:=match journal_body with Seq _ p=>p|_=>panLang.Skip end.
Definition YapE f:=if bool_decide(f=strlit "htab_del")then YaYM else YaW access_leaf_table f.
Import QaO.
Definition YapF:=695403911365791095273.
Lemma YapG:
(globals_check journal_key(routine_keeps_global journal_key 16)journal_tail,YdL YapE journal_body)
=(true,Some YapF).
Proof. vm_compute;reflexivity. Qed.
Lemma YapH {F}:@Ydt F YapE.
Proof.
intros f args p sh n Fn Q;unfold YapE in Q;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;apply(YaYO _ _ _ _ _ Fn);exact Q.
- exact(Yah4 _ _ _ _ _ Fn Q).
Qed.
Definition YD3 {F} (s:state 64 F):=match FLOOKUP(locals s)(strlit "snap"),FLOOKUP(globals s)journal_key with|Some(Val(panSem.Word snap)),Some(Val(panSem.Word n))=>w2n n-w2n snap|_,_=>0 end.
Lemma YapI {F} (s:state 64 F)v:eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->exists snap n,Ya s(strlit "snap")snap/\ FLOOKUP(globals s)journal_key=Some(ValWord n) /\ w2n snap<w2n n.
Proof.
cbn[journal_guard eval];destruct(FLOOKUP(locals s)_)as[[[snap]| | ]|]eqn:S,(FLOOKUP(globals s)_)as[[[n]| | ]|]eqn:N;try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(N.ltb_spec(w2n snap) (w2n n));intros[= <-]NZ;[|contradiction].
exists snap,n;split;[exact S|auto].
Qed.
Lemma YapJ {F} (s u:state 64 F)v:mapped s ->eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->evaluate(journal_body,s)=(None,u) ->YD3 u<YD3 s.
Proof.
intros M Guard Nz Run;destruct(YapI _ _ Guard Nz)as(snap&n&S&N&Less).
destruct(Ya3 _ _ _ _ Run)as(mid&Dec&Restore).
assert(Post:FLOOKUP(globals mid)journal_key=Some(ValWord(n-n2w 1)%w)).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;try discriminate Dec;injection Dec as<-.
unfold journal_key;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(globals_check_sound journal_key _(@Yv5 F journal_key 16)journal_tail(f_equal fst YapG)mid u _(eq_trans(evaluate_code_invariant _ _ _ _ Dec)(proj1 M))Restore)as Keep.
pose proof(Ybi(strlit "snap")journal_body eq_refl s u None Run I)as L.
unfold YD3;unfold Ya in S;rewrite Keep,L,S,Post,N.
change(w2n(n-n2w 1)%w-w2n snap<w2n n-w2n snap).
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia).
change(w2n n-1-w2n snap<w2n n-w2n snap);lia.
Qed.
Definition YFP:prog 64:=While journal_guard journal_body.
Definition YapK n:=7+(4+YapF)*n.
Local Opaque access_leaf_table YaW YapE YapF YdL.
End QkZ.
Module Qa5C.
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
Import QcW QbM QCW.
Import ProtectedGlobal QNv QIp QcB QbR QQ.
Import QkZ Qh0 QaO.
Import SourceSemantics Parameters.
Definition YapL:=strlit "journal".
Definition YapM(base n:word 64):word 64:=(base+(n-n2w 1)*n2w 32)%w.
Lemma YapN {F} (s t:state 64 F)n:mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(journal_body,s)=(None,t) ->exists base,FLOOKUP(globals s)YapL=Some(ValWord base) /\
FLOOKUP(globals t)YapL=Some(ValWord base) /\
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w) /\ ordinaryDomain(YapM base n).
Proof.
intros M N Run;destruct(Ya3 _ _ _ _ Run)as(mid&Dec&Tail).
assert(Mid:mid=set_global journal_key(ValWord(n-n2w 1)%w)s).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-;reflexivity|discriminate Dec]. }
subst mid;set(st:=set_global journal_key(ValWord(n-n2w 1)%w)s)in*.
assert(Cn:FLOOKUP(globals st)journal_key=Some(ValWord(n-n2w 1)%w))by(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:FLOOKUP(globals st)YapL=FLOOKUP(globals s)YapL)by(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdV _ _ _ _ _ _ Tail)as(v&u&Read&Body&Last).
assert(Addr:exists base,FLOOKUP(globals s)YapL=Some(ValWord base) /\ v=ValWord(YapM base n)).
{ cbn[eval extra.OPT_MMAP]in Read;unfold YapL in Cb;unfold journal_key in Cn;rewrite Cb,Cn in Read.
destruct(FLOOKUP(globals s)(strlit "journal"))as[[[base]| | ]|]eqn:R;try discriminate Read.
change(Some(ValWord(base+((n-n2w 1)*n2w 32+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
exists base;split;[exact R|reflexivity]. }
destruct Addr as(base&Base& ->).
destruct(YdV _ _ _ _ _ _ Body)as(cell&z&V&_).
assert(D:memaddrs st(YapM base n)).
{ cbn[eval]in V;rewrite(YaS st(strlit "r") (YapM base n))in V.
cbn[ValWord mem_load mem_load_f]in V;destruct(classical_dec _)as[Ok|Bad];try discriminate V;exact Ok. }
assert(Check:globals_check YapL(routine_keeps_global YapL 16)journal_tail=true)by(vm_compute;reflexivity).
pose proof(globals_check_sound YapL _(@Yv5 F YapL 16)_ Check st t _(proj1 M)Tail)as B.
pose proof(globals_check_sound journal_key _(@Yv5 F journal_key 16)_(f_equal fst YapG)st t _(proj1 M)Tail)as K.
exists base;split;[exact Base|split;[rewrite B,Cb;exact Base|split;[rewrite K;exact Cn|]]].
change(memaddrs s(YapM base n))in D;rewrite(proj2 M)in D;exact D.
Qed.
Definition YapO(p:word 64):=let x:=w2n p in
if(sourceBase<=?x) && (x+8<=?heapEnd)then 2+(x-sourceBase)/32 else 1.
Definition YapP {F} (s:state 64 F):=match FLOOKUP(globals s)YapL,FLOOKUP(globals s)journal_key with|Some(Val(panSem.Word base)),Some(Val(panSem.Word n))=>YapO(YapM base n)
|_,_=>1 end.
Lemma YapQ base n:ordinaryDomain(YapM base n) ->YapO(YapM base(n-n2w 1)%w)<YapO(YapM base n).
Proof.
intro D;pose proof(YCp _ D)as(Lo&Hi).
assert(Next:YapM base(n-n2w 1)%w=(YapM base n-n2w 32)%w)by(unfold YapM;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
assert(Above:32<=w2n(YapM base n))by(change(2701131776<=w2n(YapM base n))in Lo;lia).
unfold YapO;rewrite Next,word_sub_w2n by(apply WORD_LS;exact Above).
change(w2n(n2w 32:word 64))with 32.
rewrite(proj2(N.leb_le _ _)Lo),(proj2(N.leb_le _ _)Hi).
destruct(N.leb_spec sourceBase(w2n(YapM base n)-32)),(N.leb_spec(w2n(YapM base n)-32+8)heapEnd);cbn[andb];try lia.
Qed.
Lemma YapR {F} (s:state 64 F):YapP s<=972029937.
Proof.
unfold YapP;destruct(FLOOKUP(globals s)YapL)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold YapO;destruct(N.leb_spec sourceBase(w2n(YapM base n))),(N.leb_spec(w2n(YapM base n)+8)heapEnd);cbn[andb];try lia.
change(2701131776<=w2n(YapM base n))in H;change(w2n(YapM base n)+8<=33806089704)in H0;unfold sourceBase;lia.
Qed.
Lemma YapS {F} (s t:state 64 F)v:mapped s ->eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->evaluate(journal_body,s)=(None,t) ->YapP t<YapP s.
Proof.
intros M Guard Nz Run;destruct(YapI _ _ Guard Nz)as(_&n&_&N&_).
destruct(YapN s t n M N Run)as(base&B&B' &N' &Cell).
unfold YapP;rewrite B,B',N,N';apply YapQ,Cell.
Qed.
Lemma YapT {F} (s:state 64 F):0<YapP s.
Proof.
unfold YapP;destruct(FLOOKUP(globals s)YapL)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold YapO;destruct(_&&_)%bool;lia.
Qed.
Local Opaque YapF YapE YdL.
Lemma YapU {F} (s t:state 64 F)r k:mapped s ->evaluate(YFP,s)=(r,t) ->r<>Some TimeOut ->source_work YI YFP s=Some k ->k<=4+(4+YapF)*YapP s.
Proof.
intros M E Good W;refine(Ynt YI journal_guard journal_body(fun st n=>mapped st/\ n=YapP st)YapF _(YapP s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros j J;exact(Ye8 _ YapH _ _(f_equal snd YapG) (dec_clock st)res u j Map Run Nt J).
- destruct res as[res|];[destruct res|];try exact(YapT st).
+exfalso;exact(Yiq journal_body eq_refl(dec_clock st)u _ Run).
+exists(YapP u);split;[exact(YapS(dec_clock st)u v Map Guard Nz Run)|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
Qed.
Definition YapV:=YapK 972029937.
Lemma YapW {F}:@Yci F YI(Yi guestFn_state_restore)YapV.
Proof.
intros s r t k M E Good W;change(evaluate(Seq YFP(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YFP(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W;destruct(evaluate(YFP,s))as[[res|]u]eqn:Loop in E,W.
all:pose proof(N.mul_le_mono_l _ _(4+YapF) (YapR s))as Cap.
- injection E as<- <-;rewrite<-Ya7 in W;destruct(YaL YI YFP s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YapU _ _ _ _ M Loop Good J);change(1+j<=7+(4+YapF)*972029937);lia.
- rewrite<-Ya7 in W;destruct(YaL YI YFP s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YapU _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+YapF)*972029937);lia.
Qed.
End Qa5C.
Module Qa5D.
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
Import QcW QbM QCW.
Import ProtectedGlobal QNv QIp QcB QbR QQ.
Import QmY Qa5C QkZ Qoe QbH.
Definition YapX:=List.map strlit[
"refill_frame_state_gas";"frame_halt";"charge_state_gas";"jset";"acct_copy";
"set_account";"htab_item";"htab_del";"jdel";"destroy_storage";
"destroy_account";"modify_state_commit";"set_code";"create_finish";"incorporate_child_on_error";
"min";"credit_state_gas_refund";"set_retdata";"lst_push";"log_append";
"htab_union_into";"incorporate_child_on_success";"address_to_u256";"frame_mem_release";"frame_exception";
"frame_epilogue"].
Definition YapY:=access_leaf_table|+ (strlit "state_restore",YapV).
Definition YapZ:=List.fold_left Yul YapX YapY.
Definition Yapa repair:=YapZ|+ (strlit "rollback_child_access",repair).
Definition Yapb repair:=YdL(YaW(Yapa repair)) (Yi guestFn_finish_child).
Import Qqd QQ6 Qeh.
Local Opaque access_leaf_table YaW YapV Yul YdL.
Local Opaque YapZ.
End Qa5D.
Module Qx8.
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
Import QcW QbM QCW.
Import ProtectedGlobal QNv QIp QcB QbR QQ.
Import QmY QkZ Qoe QbH Qa5D QJ Qqd QQ6 Qeh QcL.
Local Opaque YapZ YdL Yh Yi.
Lemma Y8p {F} root(start:state 64 F)m f ps p sh n:YiD root start(YaW m) ->FLOOKUP Yh f=Some(ps,(p,sh)) ->Yb2 root start p n ->YiD root start(YaW(m|+ (f,n))).
Proof.
intros Env Fn Budget name args body ret price D Q;unfold YaW in Q;rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[->|Dif];[rewrite Fn in D;injection D as _<- _;injection Q as<-;exact Budget|exact(Env _ _ _ _ _ D Q)].
Qed.
Local Opaque YaW.
End Qx8.
Module QUR.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QT QN Qat QcB QbM Qqd Qa5B QJ Qx8 Q67 QQ Qa4 Qbf.
Open Scope N_scope.
Import panLang.
Definition Yapc base first p second q n:=let m:=base|+ (first,n)in
match YdL(YaW m)p with|Some j=>YdL(YaW(m|+ (second,j)))q|None=>None end.
Lemma Yapd {F} root(s:state 64 F)base pre_name params body ret name ps p rt q n cap:YiD root s(YaW base) ->FLOOKUP Yh pre_name=Some(params,(body,ret)) ->Yb2 root s body n ->FLOOKUP Yh name=Some(ps,(p,rt)) ->Yapc base pre_name p name q n=Some cap ->Yb2 root s q cap.
Proof.
intros Base D Paid L;unfold Yapc;set(m:=base|+ (pre_name,n)).
assert(M:YiD root s(YaW m))by exact(Y8p root s base pre_name params body ret n Base D Paid).
destruct(YdL(YaW m)p)as[j|]eqn:P;[|discriminate].
intro Q;pose proof(YN6 root s _ _ M p j(YTu p)P)as Pj.
pose proof(Y8p root s m name ps p rt j M L Pj)as Env.
exact(YN6 root s _ _ Env q cap(YTu q)Q).
Qed.
Abbreviation entry_quote:= (Yapc Yagx(strlit "run_precompile")
(Yi guestFn_frame_prologue) (strlit "frame_prologue") (Yi guestFn_frame_start)).
Example startup_lookups:FLOOKUP Yh(strlit "run_precompile")=Some([(strlit "idx",One)],(Yi guestFn_run_precompile,One)) /\
FLOOKUP Yh(strlit "frame_prologue")=Some([],(Yi guestFn_frame_prologue,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma Yape {F} root(s:state 64 F):YiD root s(YaW Yagx).
Proof. intros f ps p sh price Fn Price;apply Ye1;exact(@Yagy F _ _ _ _ _ Fn Price). Qed.
Definition Yapf {F} root(s:state 64 F)pre cap(paid:Yb2 root s(Yi guestFn_run_precompile)pre):entry_quote pre=Some cap ->Yb2 root s(Yi guestFn_frame_start)cap:=Yapd root s Yagx(strlit "run_precompile") [(strlit "idx",One)]
(Yi guestFn_run_precompile)One(strlit "frame_prologue") [] (Yi guestFn_frame_prologue)One(Yi guestFn_frame_start)pre cap(Yape root s) (proj1 startup_lookups)paid(proj2 startup_lookups).
Local Opaque Yapc Yh Yagx Yi.
End QUR.
Module QCt.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QcL QU Qdf QdP Qsw Qa0I Qa0t QbR QQ QbM QaE Qat QmB.
Open Scope N_scope.
Import QJ QjZ.
Lemma Yapg {F} (valid:prog 64 ->state 64 F ->Prop)project key guard body limit price(step:forall s q u,mapped s ->valid(While guard body)s ->child_run(While guard body)s q u ->valid q u)
(next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,mapped s ->valid(While guard body)s ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:YBK valid body price) :let p:=While guard body in YBK valid p(YI p+(YI p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-YuD project st key).
eapply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(Ynt YI guard body(fun st j=>valid p st/\ mapped st/\ j=rank st)price);
[|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w&word&lt).
pose proof(YhO _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(Ywj _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YQ _ _ _ _ run Map)|rewrite(Ywj _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma Yaph {F} (valid:prog 64 ->state 64 F ->Prop)g body b extra(step:forall s q u,mapped s ->valid(While g body)s ->child_run(While g body)s q u ->valid q u) :YaE7 YI g body b=Some extra ->YBK valid body b ->YBK valid(While g body) (YI(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[YaE7]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(Yapg valid w2n);[exact step| | |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1q _ _ _ U);lia].
- eapply(Yapg valid Yfa);[exact step| | |exact S|exact B].
+intros;apply(YRD _ 1(Y6u g2));lia.
+intros;eapply Ya0S;eassumption.
Qed.
Lemma YW4 {F} root(start:state 64 F)callee d:YiD root start callee ->forall p n,YmC callee d p=Some n ->Yb2 root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YN6;[exact env|apply YTu].
- intros p n;apply YVu;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yaph(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QCt.
Module Qa5E.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QnG Qdf QU QN QBV QBw Qa1M QbM QcL QbR Qat QT QQ Qfi QmB QaE.
Open Scope N_scope.
Import asm.
Import Qyo Qa1N Qa1O QaO Qa0I QbJ Qa1P.
Definition Yapi:=normal_quote_using(division_loop_extra 2)YaIr(Yi guestFn_bn_divmnu).
Lemma Yapj {F}:@loop_obligations(division_loop_extra 2)F(Yi guestFn_bn_divmnu).
Proof. cbv[Yi guestFn_bn_divmnu body];division_obligations. Qed.
Theorem Yapk {F} n:Yapi=Some n -> @Yci F YI(Yi guestFn_bn_divmnu)n.
Proof. apply YBq;[apply YaIs|apply Yapj]. Qed.
Definition Yapl:=43556142965880123370332700395151978135777.
Example checked_bn_division:Yapi=Some Yapl.
Proof. vm_compute;reflexivity. Qed.
Import Qqd QcB.
Definition Yapm(m:Yos):=m|+ (strlit "bn_divmnu",Yapl).
Lemma Yapn {F} m:@Ydt F(YaW m) -> @Ydt F(YaW(Yapm m)).
Proof.
intro Env;assert(D:FLOOKUP Yh(strlit "bn_divmnu")=Some(List.map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n";"un";"vn"],(Yi guestFn_bn_divmnu,One)))by(vm_compute;reflexivity).
exact(@Ymx F m _ _ _ _ _ Env D(@Yapk F _ checked_bn_division)).
Qed.
End Qa5E.
Module Qa5F.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import Qe3 QN Qa2o Qa2p.
Local Opaque Yh evaluate.
Import Qa2q Qio Qa2r Qa1y Qa1a Qa1z.
Definition Yapo {F} (s:state 64 F)k n:=exists a b c d e f,Yir s k[a;b;c;d;e;f] /\ limbs_value[a;b;c;d;e;f]=n.
Definition limb_args k j:=[Var Local k;Var Local j]:list(exp 64).
Definition Yapp {F} fn(pred:N->N->v 64->Prop):=forall(s:state 64 F)k j a b args p ls sh ret t,code s=Yh ->Yapo s k a ->Yapo s j b ->extra.OPT_MMAP(eval s)(limb_args k j)=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->pred a b ret.
Lemma Yapq {F} fn p sh(pred:N->N->v 64->Prop):FLOOKUP Yh fn=Some([(strlit "a",YS0);(strlit "b",YS0)],(p,sh)) ->
(forall(entry t:state 64 F)a b c d e f i j k l m n ret,Yir entry(strlit "a") [a;b;c;d;e;f] ->Yir entry(strlit "b") [i;j;k;l;m;n] ->evaluate(p,entry)=(Some(panSem.Return ret),t) ->pred(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;n])ret) -> @Yapp F fn pred.
Proof.
intros D spec s k j x y args q ls shape ret t Code(a&b&c&d&e&f&X& <-) (i&h&z&l&m&n&Y& <-)A L E.
unfold Yir in X,Y;cbn[limb_args extra.OPT_MMAP eval]in A;rewrite X,Y in A;injection A as<-.
change(lookup_code(code s)fn[six a b c d e f;six i h z l m n]=Some(q,(ls,shape)))in L.
rewrite Code,(YaWH _ _ _ a b c d e f i h z l m n D)in L;injection L as<- <- <-.
eapply spec;[| |exact E];unfold Yir,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yapr {F}:@Yapp F(strlit "bls_fp_lt_raw") (fun a b v=>v=ValWord(YQA(a<?b))).
Proof.
eapply Yapq with(p:=Yi guestFn_bls_fp_lt_raw)(sh:=One);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E;rewrite(YaOm _ _ _ _ _ _ _ _ _ _ _ _ _ X Y)in E;now injection E.
Qed.
Lemma Yaps xs ys c rs k:subtraction_chain xs ys c rs k ->List.length rs=List.length xs.
Proof. intro C;induction C;cbn;congruence. Qed.
Lemma Yapt {F}:@Yapp F(strlit "bls_fp_sub_raw") (fun x y v=>y<=x ->exists a b c d e f k,v=packed[a;b;c;d;e;f;k] /\ limbs_value[a;b;c;d;e;f]=x-y).
Proof.
eapply Yapq with(p:=Yi guestFn_bls_fp_sub_raw)(sh:=YaWF);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E Order.
destruct(YaLj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y E)as(rs&carry&chain& ->).
destruct(YaLa _ _ _ _ chain Order)as[V _];pose proof(Yaps _ _ _ _ _ chain)as Len.
do 6(destruct rs as[|? rs];[discriminate Len|]);destruct rs;[|discriminate Len].
do 7 eexists;split;[reflexivity|exact V].
Qed.
End Qa5F.
Module Qa5G.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa26 Qa1f.
Local Opaque evaluate.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN.
Local Opaque Yh.
Definition r_key:=strlit "r".
Definition c_key:=strlit "c".
Definition Yapu:exp 64:=panLang.RStruct(List.map(fun w=>panLang.Const w)YaQF).
Definition Yapv:=[Var Local r_key;Yapu].
Lemma Yapw {F} (s:state 64 F)a b c d fn body shape args p ls sh:code s=Yh ->Yir s r_key[a;b;c;d] ->FLOOKUP Yh fn=Some(YaP3,(body,shape)) ->extra.OPT_MMAP(eval s)Yapv=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->let entry:=set_locals ls(dec_clock s)in p=body/\ Yir entry(strlit "a") [a;b;c;d] /\ Yir entry(strlit "b")YaQF.
Proof.
intros Code R D A L entry;unfold Yir in R;cbn[Yapv extra.OPT_MMAP eval]in A;rewrite R in A;injection A as<-.
rewrite Code in L;change(lookup_code Yh fn[quad a b c d;quad(n2w 18446744073709551615) (n2w 4294967295) (n2w 0) (n2w 18446744069414584321)]=Some(p,(ls,sh)))in L.
rewrite(YaM6 fn(strlit "a") (strlit "b")body shape _ _ _ _ _ _ _ _ ltac:(discriminate)D)in L.
injection L as<- <- <-;split;[reflexivity|];split;unfold entry,Yir,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import asm.
Definition sa:=strlit "sa".
Definition Yapx:prog 64:=Seq(Assign Local r_key(panLang.RStruct[YQF sa 0;YQF sa 1;YQF sa 2;YQF sa 3]))
(Assign Local c_key(Op Add[Var Local c_key;YQF sa 4])).
Definition Yapy:=DecCall sa(Comb[One;One;One;One;One]) (strlit "u256_add_carry")Yapv Yapx.
Lemma Yapz {F} (s t:state 64 F)w a b c d k:Yir s sa[a;b;c;d;k] ->Ya s c_key w ->evaluate(Yapx,s)=(None,t) ->Yir t r_key[a;b;c;d] /\ Ya t c_key(w+k)%w.
Proof.
intros A W E;unfold Yir in A;unfold Yapx in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval extra.OPT_MMAP YQF]in E;rewrite A in E;cbn in E.
destruct(is_valid_value _ _ _ _)eqn:V;[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP YQF set_kvar set_var set_locals locals]in E;rewrite !FLOOKUP_UPDATE in E.
change(FLOOKUP(locals s)c_key=Some(ValWord w))in W.
rewrite W,A in E;cbn in E;match type of E with context[if ?z then _ else _]=>destruct z end;[|discriminate E].
injection E as<-;unfold Yir,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|].
change(Some(ValWord(w+(k+n2w 0))%w)=Some(ValWord(w+k)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition debt(w:word 64):=if w2n w=?0 then 0 else radix-w2n w.
Lemma Yaq0 w k:0<w2n w ->w2n k<=1 ->debt(w+k)%w=debt w-w2n k.
Proof.
intros NZ C;unfold debt,word_add;rewrite w2n_n2w;change(dimword 64)with radix.
pose proof(w2n_lt w)as B;change(w2n w<radix)in B.
assert(L:(w2n w=?0)=false)by(apply N.eqb_neq;lia);rewrite L.
destruct(N.eq_dec(w2n w+w2n k)radix)as[Eq|Ne].
- rewrite Eq,N.Div0.mod_same;change(0=radix-w2n w-w2n k);lia.
- rewrite N.mod_small by lia;assert(P:(w2n w+w2n k=?0)=false)by(apply N.eqb_neq;lia);rewrite P;lia.
Qed.
Lemma Yaq1 {F} (s t:state 64 F)a b c d w:code s=Yh ->Yir s r_key[a;b;c;d] ->Ya s c_key w ->0<w2n w ->evaluate(Yapy,s)=(None,t) ->exists i j k l w',Yir t r_key[i;j;k;l] /\ Ya t c_key w' /\
2*debt w'+YaQB YT7 YaQG(limbs_value[i;j;k;l]) <2*debt w+YaQB YT7 YaQG(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YQb _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
assert(D:FLOOKUP Yh(strlit "u256_add_carry")=Some(YaP3,(Yi guestFn_u256_add_carry,Comb[One;One;One;One;One])))by(vm_compute;reflexivity).
destruct(Yapw _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> &X&Y).
destruct(YaQK _ a b c d _ _ _ _ X Y)as(i&j&k&l&carry&Result&Small&Balance).
rewrite Run in Result;injection Result as ->.
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in*.
assert(V:Yir entry sa[i;j;k;l;carry])by(unfold entry,Yir;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(Yapz entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold Yir;rewrite End,FLOOKUP_pan_res_var_thm;exact R'|].
split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;exact C'|].
rewrite(Yaq0 w carry NZ Small);destruct YaQH as(P&M&Half).
eapply YaQD;try eassumption.
- exact(YaLY[a;b;c;d]).
- exact(YaLY[i;j;k;l]).
- unfold debt;destruct(N.eqb_spec(w2n w)0);[lia|];pose proof(w2n_lt w)as B;change(w2n w<radix)in B;lia.
- rewrite N.mul_comm;exact Balance.
Qed.
End Qa5G.
Module Qa5H.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa26 Qa1f.
Local Opaque evaluate.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN.
Local Opaque Yh.
Import Qa5G.
Import asm.
Definition ltp:=strlit "ltp".
Definition Yaq2:prog 64:=Seq(panLang.Call(Some(Some(Local,r_key),None)) (strlit "u256_sub")Yapv)
(Assign Local c_key(Op Sub[Var Local c_key;Var Local ltp])).
Definition Yaq3:=DecCall ltp One(strlit "u256_lt")Yapv Yaq2.
Lemma Yaq4 {F} (s t:state 64 F)a b c d w:code s=Yh ->Yir s r_key[a;b;c;d] ->Ya s c_key w ->0<w2n w ->evaluate(Yaq3,s)=(None,t) ->exists i j k l w',Yir t r_key[i;j;k;l] /\ Ya t c_key w' /\
2*w2n w'+YaQC YaQG(limbs_value[i;j;k;l]) <2*w2n w+YaQC YaQG(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YQb _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
assert(D:FLOOKUP Yh(strlit "u256_lt")=Some(YaP3,(Yi guestFn_u256_lt,One)))by(vm_compute;reflexivity).
destruct(Yapw _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> &X&Y).
rewrite(YaOl _ _ _ _ _ _ _ _ _ X Y)in Run;injection Run as<- <-.
set(flag:=YQA(limbs_value[a;b;c;d]<?YaQG)).
change(evaluate(Yaq2,set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))) )=(None,v))in Tail.
set(entry:=set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))))in*.
unfold Yaq2 in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
destruct(YaMW _ _ _ _ _ Sub)as(args' &p' &ls' &sh' &res&last&A' &L' &Body&Loc).
assert(R':Yir entry r_key[a;b;c;d])by(unfold entry,Yir;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Ds:FLOOKUP Yh(strlit "u256_sub")=Some(YaP3,(Yi guestFn_u256_sub,Yg7)))by(vm_compute;reflexivity).
destruct(Yapw entry _ _ _ _ _ _ _ _ _ _ _ Code R' Ds A' L')as(-> &X' &Y').
destruct(YaQI _ _ _ _ _ _ _ _ X' Y' Body NZ)as(rs&Out&Lower).
destruct(YaMR _ _ _ Body)as(i&j&k&l& ->).
assert(rs=[i;j;k;l])as ->by(apply YaP5;symmetry;exact Out).
assert(W:Ya mid c_key w)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact C).
assert(B:Ya mid ltp flag)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail;unfold Ya in B,W;rewrite W,B in Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as<-;exists i,j,k,l,(w-flag)%w;split.
- unfold Yir;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Bnd:w2n flag<=w2n w)by(unfold flag,YQA;destruct(_<? _);change(1<=w2n w) ||change(0<=w2n w);lia).
rewrite word_sub_w2n by(apply WORD_LS;exact Bnd).
unfold flag,YQA;destruct(limbs_value[a;b;c;d]<?YaQG)eqn:Test;cbn zeta in Lower;rewrite Test in Lower;exact Lower.
Qed.
End Qa5H.
Module Qa5I.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa26 Qa1f.
Local Opaque evaluate.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN.
Local Opaque Yh.
Import Qa5G.
Import asm.
Import Qa5H.
Lemma Yaq5 {F} (s t:state 64 F)w:evaluate(Yi guestFn_u256_add_carry,s)=(Some(panSem.Return w),t) ->exists a b c d k,w=packed[a;b;c;d;k].
Proof.
intro E;pose proof(YaLb(Yi guestFn_u256_add_carry)eq_refl s t w E)as Q.
cbn[Yi guestFn_u256_add_carry body]in Q;fold YaLc in Q.
do 4(let lo:=fresh "lo" in let hi:=fresh "hi" in apply YaMP in Q;destruct Q as(lo&hi&Q)).
cbn[row_result eval extra.OPT_MMAP YaLd set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;injection Q as<-;do 5 eexists;reflexivity.
Qed.
Definition ready {F} (s:state 64 F):=exists a b c d w,Yir s r_key[a;b;c;d] /\ Ya s c_key w.
Lemma Yaq6 {F} (s t:state 64 F)w:code s=Yh ->Ya s c_key w ->evaluate(Yapy,s)=(None,t) ->ready t.
Proof.
intros Code C E;destruct(YQb _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
unfold lookup_code in L;rewrite Code,YaMB in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
destruct(Yaq5 _ _ _ Run)as(i&j&k&l&carry& ->).
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in*.
assert(V:Yir entry sa[i;j;k;l;carry])by(unfold entry,Yir;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(Yapz entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold Yir|unfold Ya];rewrite End,FLOOKUP_pan_res_var_thm;assumption.
Qed.
Lemma Yaq7 {F} (s t:state 64 F)w:code s=Yh ->Ya s c_key w ->evaluate(Yaq3,s)=(None,t) ->ready t.
Proof.
intros Code C E;destruct(YQb _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
set(entry:=set_var ltp ret(set_locals(locals s)u))in*.
unfold Yaq2 in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
assert(Cm:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code).
destruct(YaMX _ _ _ _ _ YaMV Cm Sub)as(i&j&k&l&R).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail.
destruct(FLOOKUP(locals mid)c_key)as[[[cw]| | ]|];try discriminate Tail;destruct(FLOOKUP(locals mid)ltp)as[[[fw]| | ]|];try discriminate Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as<-;exists i,j,k,l,(cw-fw)%w;split.
- unfold Yir;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R.
- unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa5I.
Module Qa5J.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa26 Qa1f.
Local Opaque evaluate.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN.
Local Opaque Yh.
Import Qa5G.
Import asm.
Import Qa5H Qa5I QbR Qat QaE QQ Qh0 Qjb.
Definition YXG(negative:bool) :exp 64:=let z:=panLang.Const(n2w 0)in let c:=Var Local c_key in if negative then Cmp Less c z else Cmp Less z c.
Lemma Yaq8 {F} neg(s:state 64 F)v:eval s(YXG neg)=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s c_key w/\ 0<w2n w.
Proof.
destruct neg;cbn[YXG eval];destruct(FLOOKUP(locals s)c_key)as[[[w]| | ]|]eqn:W;try discriminate;intros[= <-]NZ;exists w;split;try exact W;destruct(N.eq_dec(w2n w)0)as[Z|];try lia.
all:assert(w=n2w 0)as ->by(apply word_eq_w2n;exact Z);contradiction NZ;reflexivity.
Qed.
Definition YF8(negative:bool):=if negative then Yapy else Yaq3.
Definition Y5d(negative:bool) (w:word 64)r:=if negative then
2*debt w+YaQB YT7 YaQG r else 2*w2n w+YaQC YaQG r.
Definition Yaq9:=2*radix+3.
Lemma YaqA neg w r:1+Y5d neg w r<Yaq9.
Proof.
unfold Yaq9,Y5d,debt,YaQB,YaQC;pose proof(w2n_lt w)as B;change(w2n w<radix)in B;destruct neg,(w2n w=?0),(r<?YT7-YaQG),(r<?YaQG);lia.
Qed.
Definition YaqB {F} neg(s:state 64 F)n:=mapped s/\ (n=Yaq9 \/exists a b c d w,Yir s r_key[a;b;c;d] /\ Ya s c_key w/\ n=1+Y5d neg w(limbs_value[a;b;c;d])).
Theorem YaqC {F} neg price: @Yci F YI(YF8 neg)price ->let loop:=While(YXG neg) (YF8 neg)in
@Yci F YI loop(YI loop+(YI loop+price)*Yaq9).
Proof.
intros Paid loop s r t k Map Run Ok Work.
eapply(Ynt YI _ _(YaqB neg)price);[|exact(conj Map(or_introl eq_refl))|exact Run|exact Ok|exact Work].
intros st n v out u[M I]G NZ Clock E good;split;[intro h;exact(Paid(dec_clock st)out u h M E good)|].
destruct(Yaq8 _ _ _ G NZ)as(w&W&Pos).
assert(Npos:0<n)by(destruct I as[->|(a&b&c&d&cw&R&C& ->)];[unfold Yaq9|];lia).
destruct out as[out|];[destruct out|];try exact Npos.
- exfalso;apply(YEu(YF8 neg)ltac:(destruct neg;reflexivity)_ _ E).
- assert(M':mapped u)by exact(YQ _ _ _ _ E(M:mapped(dec_clock st))).
destruct I as[->|(a&b&c&d&cw&R&C& ->)].
+assert(V:ready u)by(destruct neg;[exact(Yaq6(dec_clock st)u _(proj1 M)W E)|exact(Yaq7(dec_clock st)u _(proj1 M)W E)]).
destruct V as(i&j&k' &l&w' &Rt&Wt).
exists(1+Y5d neg w' (limbs_value[i;j;k';l]));split;[apply YaqA|split;[exact M'|right;do 5 eexists;eauto]].
+assert(cw=w)as ->by(unfold Ya in C,W;rewrite C in W;now injection W).
assert(D:exists i j k' l w',Yir u r_key[i;j;k';l] /\ Ya u c_key w' /\
Y5d neg w' (limbs_value[i;j;k';l])<Y5d neg w(limbs_value[a;b;c;d])).
{ destruct neg;[exact(Yaq1(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)|exact(Yaq4(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)]. }
destruct D as(i&j&k' &l&w' &Rt&Wt&Lt).
exists(1+Y5d neg w' (limbs_value[i;j;k';l]));split;[lia|split;[exact M'|right;do 5 eexists;eauto]].
Qed.
End Qa5J.
Module Qa5K.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbR QcT QPk Qa1c.
Local Opaque evaluate Yh.
Import QhI Qa2j Qoe QbH QGJ Qqd QbM Qa2m Qa2s Qa5J QQ QcB QbR Qat QaE.
Definition YaqD:=Yul YaW8(strlit "p256_fp_reduce").
Definition YaqE c(g:exp 64)b:=option_map(fun cost=>(YI(While g b)+cost)*Yaq9) (YdL c b).
Definition reduction_tail d:=let p:=Yi d in suffix_at(YaWc p)p.
Definition YaqF c d:=let p:=Yi d in YoM(prefix_price c(YaWc p)p)
(normal_quote_using(YaqE c)c(reduction_tail d)).
Lemma YaqG {F} c neg n: @Ydt F c ->YaqE c(YXG neg) (YF8 neg)=Some n ->
@Yci F YI(While(YXG neg) (YF8 neg))
(YI(While(YXG neg) (YF8 neg))+n).
Proof.
intros env;unfold YaqE;destruct(YdL c(YF8 neg))as[price|]eqn:Q;[|discriminate].
intros[= <-];exact(YaqC neg price(@Ye8 F _ env _ _ Q)).
Qed.
Lemma YaqH {F} c d n: @Ydt F c -> (d=guestFn_p256_fp_mul \/d=guestFn_p256_fp_sqr) ->YaqF c d=Some n -> @Yci F YI(Yi d)n.
Proof.
intros env choice;unfold YaqF;destruct(prefix_price c _ _)as[a|]eqn:A,(normal_quote_using _ _ _)as[b|]eqn:B;try discriminate.
intros[= <-];apply(@prefix_price_sound F _ env _ _ _ A b).
refine(@YBq F _ _ env _ _ _ B).
destruct choice as[->| ->].
all:repeat split;first[exact(@YaqG F c true _ env)|exact(@YaqG F c false _ env)|intro q;first[exact(@YaqG F c true q env)|exact(@YaqG F c false q env)]].
Qed.
Definition YaqI:=9112691572412518501134.
Definition YaqJ:=9112691572412518500836.
Example checked_reduction_prices:
(YaqF(YaW YaqD)guestFn_p256_fp_mul,YaqF(YaW YaqD)guestFn_p256_fp_sqr)=
(Some YaqI,Some YaqJ).
Proof. vm_compute;reflexivity. Qed.
Import Qe3 Qa21.
Definition YaqK:=YaqD|+ (strlit "p256_fp_mul",YaqI) |+ (strlit "p256_fp_sqr",YaqJ).
Local Opaque YaW8 YaqF YaW.
Lemma YaqL {F} : @Ydt F(YaW YaqK).
Proof.
assert(env:@Ydt F(YaW YaqD))by(apply YJn,YaW9).
assert(M:FLOOKUP Yh(strlit "p256_fp_mul")=Some(YaP3,(Yi guestFn_p256_fp_mul,Yg7)))by(vm_compute;reflexivity).
assert(S:FLOOKUP Yh(strlit "p256_fp_sqr")=Some([(strlit "a",Yg7)],(Yi guestFn_p256_fp_sqr,Yg7)))by(vm_compute;reflexivity).
pose proof(@Ymx F YaqD _ _ _ _ _ env M(@YaqH F _ _ _ env(or_introl eq_refl) (f_equal fst checked_reduction_prices)))as mid.
exact(@Ymx F _ _ _ _ _ _ mid S(@YaqH F _ _ _ env(or_intror eq_refl) (f_equal snd checked_reduction_prices))).
Qed.
End Qa5K.
Module Qa5L.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbR QcT QPk Qa1c.
Local Opaque evaluate Yh.
Import QhI Qa2j Qoe QcB QbH QGJ Qqd QbM Qa5K.
Definition YaqM:=List.fold_left Yul(List.map strlit["p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_set_infinity";"p256_set_affine";"p256_ec_double";"p256_ec_add_affine"])YaqK.
Definition YaqN:=List.fold_left Yul(List.map strlit["p256_verify";"pre_p256verify"])
(YaKX YaqM(strlit "p256_ec_mul2")).
Lemma YaqO {F} : @Ydt F(YaW YaqN).
Proof.
apply(YoE Yul(fun t=>@Ydt F(YaW t)) (@YJn F)).
apply YaKY,(YoE Yul(fun t=>@Ydt F(YaW t)) (@YJn F)),YaqL.
Qed.
End Qa5L.
Module Qa5M.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import Qe3 QN Qa2o Qa2p.
Local Opaque Yh evaluate.
Import QQ Qa2q QbR QbM QaE Qat QcT Qoe Qa5L Qa1g Qa1y Qa1z.
Definition YaqP key aux:=While(YaLo key) (YaWT key aux).
Definition YaqQ:list(word 64):=[n2w 0;n2w 0;n2w 0;n2w 0;n2w 0;n2w 0].
Lemma YaqR a b c d e f:limbs_value[a;b;c;d;e;f]=0 -> [a;b;c;d;e;f]=YaqQ.
Proof. cbn[limbs_value];intro Z;unfold YaqQ;repeat f_equal;apply word_eq_w2n;match goal with|- w2n ?w=_=>change(w2n w=0);lia end. Qed.
Lemma YaqS {F} key aux(s:state 64 F) :key<>aux ->code s=Yh ->Yir s key YaqQ ->Y94 s aux ->fst(evaluate(YaqP key aux,s))=Some TimeOut.
Proof.
intros D;remember(clock s)as n eqn:Eq;revert s Eq;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros st Eq Code A X.
assert(G:eval st(YaLo key)=Some(ValWord(n2w 1)))by(unfold Yir in A;cbn[YaLo YQF eval extra.OPT_MMAP];rewrite A;reflexivity).
unfold YaqP;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
destruct(clock st=?0)eqn:T;[reflexivity|];apply N.eqb_neq in T;rewrite fix_clock_evaluate.
destruct(evaluate(YaWT key aux,dec_clock st))as[r u]eqn:Run.
destruct(classical_dec(r=Some TimeOut))as[->|Ok];[reflexivity|].
destruct(YaWU(dec_clock st)u _ _ _ _ _ _ _ _ _ D Code A X Run Ok)as(-> &Z&Y&_).
pose proof(evaluate_clock _ _ _ _ Run)as Bound;cbn[dec_clock set_clock clock]in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)Z Y).
Qed.
Lemma YaqT {F} (s:state 64 F)key a b c d e f:Yir s key[a;b;c;d;e;f] ->eval s(YaLo key)=Some(ValWord(YQA(N.even(limbs_value[a;b;c;d;e;f])))).
Proof.
intro H;unfold Yir in H;cbn[YaLo YQF eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(if bool_decide(word_and a(n2w 1)=n2w 0)then n2w 1 else n2w 0))=Some(ValWord(YQA(N.even(limbs_value[a;b;c;d;e;f]))))).
change(limbs_value[a;b;c;d;e;f])with(w2n a+18446744073709551616*limbs_value[b;c;d;e;f]).
rewrite N.even_add,N.even_mul;change(N.even 18446744073709551616)with true;rewrite Bool.orb_true_l.
assert(Mask:word_and a(n2w 1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change(n2w(N.land(w2n a)1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64);destruct(w2n a)as[|[p|p|]];reflexivity. }
rewrite Mask;destruct(N.even(w2n a));reflexivity.
Qed.
Definition YaqU {F} key aux(s:state 64 F)n:=mapped s/\ Y94 s aux/\ exists a b c d e f,Yir s key[a;b;c;d;e;f] /\ 0<limbs_value[a;b;c;d;e;f] /\ n=N.log2(limbs_value[a;b;c;d;e;f]).
Lemma YaqV {F} key aux price:key<>aux -> @Yci F YI(YaWT key aux)price ->forall(s:state 64 F)r t k n,YaqU key aux s n ->evaluate(YaqP key aux,s)=(r,t) ->r<>Some TimeOut ->source_work YI(YaqP key aux)s=Some k ->k<=YI(YaqP key aux)+(YI(YaqP key aux)+price)*n.
Proof.
intros D Paid s r t k n I E nt W;eapply(Ynt YI _ _(YaqU key aux)price);[|exact I|exact E|exact nt|exact W].
intros st z v o u(M&X&a&b&c&d&e&f&A&P& ->)G NZ Clock B ok.
split;[intro h;exact(Paid(dec_clock st)_ _ h M B ok)|].
destruct(YaWU(dec_clock st)u key aux _ _ _ _ _ _ _ D(proj1 M)A X B ok)as(-> &Post&Y&Keep).
rewrite(YaqT _ _ _ _ _ _ _ _ A)in G.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:Ev;[|change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction].
assert(1<limbs_value[a;b;c;d;e;f])by(destruct(limbs_value[a;b;c;d;e;f])as[|[p|p|]];try discriminate Ev;lia).
destruct(YaLu _ H)as[Pos Less].
exists(N.log2(N.div2(limbs_value[a;b;c;d;e;f])));split;[exact Less|].
split;[exact(YQ _ _ _ _ B M)|split;[exact Y|]].
exists(YSj a b),(YSj b c),(YSj c d),(YSj d e),(YSj e f),(word_lsr f 1).
split;[exact Post|];change(0<limbs_value(half_limbs[a;b;c;d;e;f]) /\ N.log2(N.div2(limbs_value[a;b;c;d;e;f]))=N.log2(limbs_value(half_limbs[a;b;c;d;e;f])));rewrite YaLP;auto.
Qed.
Definition YaqW c key aux:=option_map(fun cost=>let g:=YI(YaqP key aux)in g+(g+cost)*383) (YdL c(YaWT key aux)).
Theorem YaqX {F} c key aux price: @Ydt F c ->key<>aux ->YaqW c key aux=Some price ->forall(s:state 64 F),mapped s ->Y94 s key ->Y94 s aux ->YbM s(YaqP key aux)price.
Proof.
intros env D Q s M(a&b&h&d&e&f&A)X.
destruct(N.eq_dec(limbs_value[a;b;h;d;e;f])0)as[Z|P].
- rewrite(YaqR _ _ _ _ _ _ Z)in A;pose proof(YaqS _ _ _ D(proj1 M)A X)as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- unfold YaqW in Q;destruct(YdL _ _)as[cost|]eqn:B;[|discriminate Q];injection Q as<-.
intros r t k E nt W;set(n:=N.log2(limbs_value[a;b;h;d;e;f])).
assert(I:YaqU key aux s n)by(split;[exact M|split;[exact X|exists a,b,h,d,e,f;split;[exact A|split;[lia|reflexivity]]]]).
pose proof(YaqV key aux cost D(@Ye8 F _ env _ _ B)s r t k n I E nt W)as Paid.
set(g:=YI(YaqP key aux));change(k<=g+(g+cost)*383);eapply N.le_trans;[exact Paid|change(g+(g+cost)*n<=g+(g+cost)*383);apply N.add_le_mono_l,N.mul_le_mono_l].
pose proof(YaLY[a;b;h;d;e;f])as R;change(limbs_value[a;b;h;d;e;f]<2^384)in R.
assert(Pos:0<limbs_value[a;b;h;d;e;f])by lia;apply(proj1(N.log2_lt_pow2 _ _ Pos))in R;unfold n;lia.
Qed.
Import QcB.
End Qa5M.
Module Qa5N.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import Qe3 QN Qa2o Qa2p.
Local Opaque Yh evaluate.
Import QQ Qa2q QbR QbM QaE Qat QcT Qoe Qa5L Qa1g Qa1y Qa1z Qa5M.
Theorem YaqY {F} key aux(s t:state 64 F)a b c d e f:key<>aux ->code s=Yh ->Yir s key[a;b;c;d;e;f] ->Y94 s aux ->evaluate(YaqP key aux,s)=(None,t) ->exists i j k l m o,Yir t key[i;j;k;l;m;o] /\ halves_to(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;o]) /\
Y94 t aux/\ other_locals key aux s t.
Proof.
intro D;remember(clock s)as n eqn:Eq;revert s t a b c d e f Eq.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t a b c d e f Eq Code H A E.
unfold YaqP in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaqT _ _ _ _ _ _ _ _ H)in E.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:G;cbn[YQA ValWord bool_decide negb]in E.
2:{ injection E as<-;exists a,b,c,d,e,f;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(YaWT key aux,dec_clock s))as[r u]eqn:B.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaWU(dec_clock s)u _ _ _ _ _ _ _ _ _ D Code H A B nt)as[-> [W[Au Keep]]].
pose proof(evaluate_clock _ _ _ _ B)as bound;cbn[dec_clock set_clock clock]in bound.
destruct(IH(clock u)ltac:(lia)u t(YSj a b) (YSj b c) (YSj c d) (YSj d e) (YSj e f) (word_lsr f 1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)Code)W Au E)as(i&j&k&l&m&o&Ht&Step&At&Tail).
exists i,j,k,l,m,o;split;[exact Ht|];split.
- apply strip_even;[exact G|];change(halves_to(limbs_value(half_limbs[a;b;c;d;e;f])) (limbs_value[i;j;k;l;m;o]))in Step.
rewrite YaLP in Step;exact Step.
- split;[exact At|];intros name NK NA;rewrite Tail,Keep by assumption;reflexivity.
Qed.
End Qa5N.
Module Qa5O.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN Qe3 QcT Qa1z Qa1g QbR QQ Qoe QcB QbM QbH Qat Qsz Qlb Qa20 Qa2q Qa5M Qa5N Qa5L.
Definition YaqZ:=outer_step guestFn_bls_fp_inv_raw.
Definition Yaqa:=seq_head YaqZ.
Definition Yaqb:=seq_head(seq_tail 1 YaqZ).
Definition Yaqc:=seq_tail 4 YaqZ.
Lemma Yaqd:YaqZ=Seq Yaqa(Seq Yaqb(Seq(YaqP u_key x1_key) (Seq(YaqP v_key x2_key)Yaqc))).
Proof. reflexivity. Qed.
Definition Yaqe:= (YdL(YaW YaqN)Yaqa,YdL(YaW YaqN)Yaqb,YaqW(YaW YaqN)u_key x1_key,YaqW(YaW YaqN)v_key x2_key,YdL(YaW YaqN)Yaqc).
Definition Yaqf:=match Yaqe with(Some a,Some b,Some c,Some d,Some e)=>Some(1+(a+(1+(b+(1+(c+(1+(d+e))))))))
|_=>None end.
Lemma Yaqg {F} key aux(s t:state 64 F)name:other_locals key aux s t ->name<>key ->name<>aux ->Y94 s name ->Y94 t name.
Proof. intros K D E(a&b&c&d&e&f&V);exists a,b,c,d,e,f;unfold Yir;rewrite K by assumption;exact V. Qed.
Local Opaque YaqN YaW YdL YaqW.
Theorem Yaqh {F} price:Yaqf=Some price ->forall(s:state 64 F),mapped s ->Y94 s u_key ->Y94 s v_key ->Y94 s x1_key ->Y94 s x2_key ->QcT.YbM s YaqZ price.
Proof.
intros Q s M U V X Y;unfold Yaqf,Yaqe in Q.
destruct(YdL _ Yaqa)as[a|]eqn:A;[|discriminate Q].
destruct(YdL _ Yaqb)as[b|]eqn:B;[|discriminate Q].
destruct(YaqW(YaW YaqN)u_key x1_key)as[c|]eqn:C;[|discriminate Q].
destruct(YaqW(YaW YaqN)v_key x2_key)as[d|]eqn:D;[|discriminate Q].
destruct(YdL _ Yaqc)as[e|]eqn:E;[|discriminate Q].
injection Q as<-;rewrite Yaqd;apply YsL.
- intros r t k;exact(@Ye8 F _ YaqO _ _ A s r t k M).
- intros t T;rewrite(YaOw Yaqa eq_refl s t T);apply YsL.
+intros r u k;exact(@Ye8 F _ YaqO _ _ B s r u k M).
+intros u T2;rewrite(YaOw Yaqb eq_refl s u T2);apply YsL.
*exact(@YaqX F _ u_key x1_key _ YaqO ltac:(discriminate)C s M U X).
*intros mid Run;destruct U as(i&j&k&l&m&n&Us).
destruct(YaqY u_key x1_key s mid i j k l m n ltac:(discriminate)
(proj1 M)Us X Run)as(i' &j' &k' &l' &m' &n' &Ui&Half&X' &Keep).
pose proof(YQ _ _ _ _ Run M)as Mmid.
apply YsL.
-- apply(@YaqX F _ v_key x2_key _ YaqO ltac:(discriminate)D mid Mmid).
all:eapply Yaqg;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact(@Ye8 F _ YaqO _ _ E last r t' k0(YQ _ _ _ _ R Mmid)).
Qed.
End Qa5O.
Module Qa5P.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import Qe3 QN Qa2o Qa2p.
Local Opaque Yh evaluate.
Import Qa2q Qio Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20.
Definition Yaqi key other aux aux2 tmp:=DecCall tmp YaWF(strlit "bls_fp_sub_raw") (limb_args key other)
(Seq(Assign Local key(YaWW tmp)) (panLang.Call(Some(Some(Local,aux),None)) (strlit "bls_fp_sub") (limb_args aux aux2))).
Lemma Yaqj {F} (s t:state 64 F)key other aux aux2 tmp a b:key<>tmp ->aux<>tmp ->key<>aux ->code s=Yh ->Yapo s key a ->Yapo s other b ->b<=a ->evaluate(Yaqi key other aux aux2 tmp,s)=(None,t) ->Yapo t key(a-b) /\ Y94 t aux/\ other_locals key aux s t.
Proof.
intros KT AT KA Code X Y Le E;unfold Yaqi in E.
destruct(YQb _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&last&A&L&Sub&Tail&End).
destruct(@Yapt F s key other a b _ _ _ _ _ _ Code X Y A L Sub Le)as(i&j&k&l&m&n&carry& -> &Eq).
set(entry:=set_var tmp(packed[i;j;k;l;m;n;carry]) (set_locals(locals s)u))in*.
assert(V:Yir entry tmp[i;j;k;l;m;n;carry])by(unfold Yir,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite(YaWX _ _ _ _ _ _ _ _ _ V)in Tail.
destruct(is_valid_value _ _ _ _);[|discriminate Tail].
set(mid:=set_var key(six i j k l m n)entry)in*.
destruct(YaMW mid last _ _ _ Tail)as(vs&pc&ls2&shape&value&z&Args&Lookup&Diff&Loc).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sub)Code).
rewrite Cm in Lookup;assert(D:FLOOKUP Yh(strlit "bls_fp_sub")=Some([(strlit "a",YS0);(strlit "b",YS0)],(Yi guestFn_bls_fp_sub,YS0)))by(vm_compute;reflexivity).
rewrite(YaWZ _ _ _ _ _ _ _ _ _ D Lookup)in Diff.
destruct(YaWb(set_locals ls2(dec_clock mid))z value Cm Diff)as(p0&p1&p2&p3&p4&p5& ->).
split.
- exists i,j,k,l,m,n;split;[|exact Eq];unfold Yir;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;reflexivity.
- split;[exists p0,p1,p2,p3,p4,p5;unfold Yir;rewrite End,FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;repeat destruct(decide _);congruence||reflexivity|].
intros z0 K A0;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid,entry;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qa5P.
Module Qa5Q.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import Qe3 QN Qa2o Qa2p.
Local Opaque Yh evaluate.
Import Qa2q Qio Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20 Qa5P.
Import asm.
Definition Yaqk {F} (s:state 64 F)a b:=Yapo s u_key a/\ Yapo s v_key b/\ Y94 s x1_key/\ Y94 s x2_key.
Lemma Yaql {F} (s t:state 64 F)k n:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->Yapo s k n ->Yapo t k n.
Proof. intros Eq(a&b&c&d&e&f&H&V);exists a,b,c,d,e,f;split;[unfold Yir;rewrite Eq;exact H|exact V]. Qed.
Lemma Yaqm {F} (s t:state 64 F)k:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->Y94 s k ->Y94 t k.
Proof. intros Eq(a&b&c&d&e&f&H);exists a,b,c,d,e,f;unfold Yir;rewrite Eq;exact H. Qed.
Lemma Yaqn {F} (s t:state 64 F)a b:
(forall k,k<>strlit "ult" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Yaqk s a b ->Yaqk t a b.
Proof.
intros Loc(U&V&X&Y);repeat split;first[eapply Yaql;[apply Loc;discriminate|eassumption]|eapply Yaqm;[apply Loc;discriminate|eassumption]].
Qed.
Definition Yaqo:prog 64:=If(Cmp asm.Equal(Var Local(strlit "ult"))(panLang.Const(n2w 0)))
(Yaqi u_key v_key x1_key x2_key(strlit "d")) (Yaqi v_key u_key x2_key x1_key(strlit "e")).
Lemma Yaqp:Yaqc=DecCall(strlit "ult")One(strlit "bls_fp_lt_raw") [Var Local u_key;Var Local v_key]Yaqo.
Proof. reflexivity. Qed.
Local Opaque Yh evaluate.
Theorem Yaqq {F} (s t:state 64 F)a b:code s=Yh ->Yaqk s a b ->N.odd a=true ->N.odd b=true ->evaluate(Yaqc,s)=(None,t) ->exists i j,Yaqk t i j/\ Y7I i j<Y7I a b.
Proof.
intros Code I Oa Ob E;rewrite Yaqp in E.
destruct(YQb _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&w&u&last&A&L&C&Branch&End).
destruct I as(U&V&X&Y).
pose proof(@Yapr F s u_key v_key a b args p ls sh w u Code U V A L C)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YQA(a<?b))) (set_locals(locals s)u))in*.
assert(Mid:Yaqk entry a b).
{ eapply(Yaqn s);[|repeat split;assumption].
intros k D;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Out:forall n m,Yaqk last n m ->Yaqk t n m).
{ intros n m;apply Yaqn;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence. }
assert(Code':code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ C)Code).
destruct Mid as(U' &V' &X' &Y').
unfold Yaqo in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YQA(a<?b))))by(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(a<?b)eqn:Ord;cbn[YQA ValWord asm.word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(Yaqj entry last v_key u_key x2_key x1_key(strlit "e")b a ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' V' U' ltac:(lia)Branch)as[New[Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+eapply Yaql;[apply Keep;discriminate|exact U'].
+exact New.
+eapply Yaqm;[apply Keep;discriminate|exact X'].
+exact Coeff.
+unfold Y7I;apply N.add_lt_mono_l,YaLL;assumption||lia.
- apply N.ltb_ge in Ord.
destruct(Yaqj entry last u_key v_key x1_key x2_key(strlit "d")a b ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' U' V' Ord Branch)as[New[Coeff Keep]].
exists(a-b),b;split;[apply Out;repeat split|].
+exact New.
+eapply Yaql;[apply Keep;discriminate|exact V'].
+exact Coeff.
+eapply Yaqm;[apply Keep;discriminate|exact Y'].
+unfold Y7I;apply N.add_lt_mono_r,YaLL;assumption.
Qed.
End Qa5Q.
Module Qa5R.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import Qe3 QN Qa2o Qa2p.
Local Opaque Yh evaluate.
Import Qa2q Qio Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20 Qa5P.
Import asm.
Import QPk Qa5Q Qa5M Qa5N QhW Qjb QbR Qat QQ QcT QbM.
Lemma Yaqr {F} key aux(s t:state 64 F)a:key<>aux ->code s=Yh ->Yapo s key a ->Y94 s aux ->evaluate(YaqP key aux,s)=(None,t) ->exists n,Yapo t key n/\ N.odd n=true/\ YaLJ n<=YaLJ a/\ Y94 t aux/\ other_locals key aux s t.
Proof.
intros D Code(i&j&k&l&m&n&A& <-)X E.
destruct(YaqY key aux s t i j k l m n D Code A X E)as(a&b&c&d&e&f&V&Step&Xt&Keep).
destruct(YaOp _ _ Step)as[P[Odd Bound]];exists(limbs_value[a;b;c;d;e;f]);split;[|auto].
exists a,b,c,d,e,f;auto.
Qed.
Theorem Yaqs {F} (s t:state 64 F)a b:code s=Yh ->Yaqk s a b ->evaluate(YaqZ,s)=(None,t) ->exists i j,Yaqk t i j/\ Y7I i j<Y7I a b.
Proof.
intros Code(U&V&X&Y)E;rewrite Yaqd in E.
destruct(YpV _ _ _ _ E)as(st&Fst&E1);rewrite(YaOw Yaqa eq_refl s st Fst)in E1.
destruct(YpV _ _ _ _ E1)as(st2&Snd&E2);rewrite(YaOw Yaqb eq_refl s st2 Snd)in E2.
destruct(YpV _ _ _ _ E2)as(mid&Uloop&E3).
destruct(YpV _ _ _ _ E3)as(last&Vloop&Tail).
destruct(Yaqr u_key x1_key s mid a ltac:(discriminate)Code U X Uloop)as(i&Ui&Oi&Li&Xm&Keep).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Uloop)Code).
assert(Vm:Yapo mid v_key b)by(eapply Yaql;[apply Keep;discriminate|exact V]).
assert(Ym:Y94 mid x2_key)by(eapply Yaqm;[apply Keep;discriminate|exact Y]).
destruct(Yaqr v_key x2_key mid last b ltac:(discriminate)Cm Vm Ym Vloop)as(j&Vj&Oj&Lj&Yt&Keep2).
assert(I:Yaqk last i j).
{ repeat split;try assumption;first[eapply Yaql;[apply Keep2;discriminate|eassumption]|eapply Yaqm;[apply Keep2;discriminate|eassumption]]. }
destruct(Yaqq last t i j(eq_trans(evaluate_code_invariant _ _ _ _ Vloop)Cm)I Oi Oj Tail)as(n&m&Out&Less);exists n,m;split;[exact Out|unfold Y7I in*;lia].
Qed.
Definition Yaqt:=While(panLang.Const(n2w 1))YaqZ.
Definition Yaqu {F} (s:state 64 F)n:=mapped s/\ exists a b,Yaqk s a b/\ n=1+Y7I a b.
Lemma Yaqv {F} (s:state 64 F)key n:Yapo s key n ->Y94 s key.
Proof. intros(a&b&c&d&e&f&H&V);exists a,b,c,d,e,f;exact H. Qed.
Lemma Yaqw {F} (s:state 64 F)key n:Yapo s key n ->n<2^384.
Proof. intros(a&b&c&d&e&f&H& <-);exact(YaLY[a;b;c;d;e;f]). Qed.
Lemma Yaqx {F} :forall s t:state 64 F,evaluate(YaqZ,s)<>(Some panSem.Continue,t).
Proof.
rewrite Yaqd;repeat apply YaPQ;first[apply YaPR;reflexivity|apply YaIR|apply YEu;reflexivity].
Qed.
Local Opaque Yaqf.
Lemma Yaqy {F} price:Yaqf=Some price ->forall(s:state 64 F)n,Yaqu s n ->YbM s Yaqt(YI Yaqt+(YI Yaqt+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply(Ynt YI _ _(@Yaqu F)price);
[|exact I|exact E|exact nt|exact W].
intros st m g z u(M&a&b&Inv& ->)G NZ Clock Run ok.
split.
- destruct Inv as(U&V&X&Y).
intro j;exact(@Yaqh F price Q(dec_clock st)M(Yaqv _ _ _ U) (Yaqv _ _ _ V)X Y z u _ Run ok).
- destruct z as[z|].
+destruct z;try lia;exfalso;exact(Yaqx _ _ Run).
+destruct(Yaqs(dec_clock st)u _ _(proj1 M)Inv Run)as(i&j&Next&Less).
exists(1+Y7I i j);split;[lia|];split;[exact(YQ _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition Yaqz:=option_map(fun p=>let g:=YI Yaqt in g+(g+p)*1535)Yaqf.
Theorem Yar0 {F} n:Yaqz=Some n ->forall(s:state 64 F)a b,mapped s ->Yaqk s a b ->YbM s Yaqt n.
Proof.
intros Q s a b M I r t k E nt W;unfold Yaqz in Q.
destruct Yaqf as[p|]eqn:P;[|discriminate Q];injection Q as<-.
assert(Inv:Yaqu s(1+Y7I a b))by(split;[exact M|exists a,b;auto]).
pose proof(@Yaqy F p P s _ Inv r t k E nt W)as Bound.
destruct I as[U[V _]];pose proof(YaLM 384 a b ltac:(lia) (Yaqw _ _ _ U) (Yaqw _ _ _ V))as Cap.
set(g:=YI Yaqt)in*;change(Y7I a b<=1534)in Cap.
change(k<=g+(g+p)*1535);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qa5R.
Module Qa5S.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import Qe3 QN Qa2o Qa2p.
Local Opaque Yh evaluate.
Import Qa2q Qio Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20 Qa5P.
Import asm.
Import QPk Qa5Q Qa5M Qa5N QhW Qjb QbR Qat QQ QcT QbM Qa5L Qa5R QhI Qa0Y Qsz QcS QcB Qoe.
Definition Yar1:=Yi guestFn_bls_fp_inv_raw.
Definition Yar2:=match Yar1 with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition Yar3:=seq_head Yar2.
Definition Yar4:=seq_tail 1 Yar2.
Definition Yar5:=seq_tail 1(drop_declarations Yar4).
Definition Yar6:=Yi guestFn_bls_fp_is_zero.
Definition Yar7:=match YdL(YaW YaqN)Yar6,YdL(YaW YaqN)Yar3,Yaqz,YdL(YaW YaqN)Yar5 with|Some a,Some b,Some c,Some d=>Some(YI Yar1+(a+(1+(b+declaration_work Yar4(1+(c+d))))))|_,_,_,_=>None end.
Lemma Yar8(v0:v 64):shape_of v0=YS0 ->YaWQ v0.
Proof.
destruct v0 as[|vs|];try discriminate;intro H.
do 6(let x:=fresh "x" in destruct vs as[|x vs];[discriminate H|];destruct x as[[x]| | ];try discriminate H).
destruct vs;[do 6 eexists;reflexivity|discriminate H].
Qed.
Lemma Yar9 {F} (s:state 64 F) (P:state 64 F->Prop) :mapped s ->
(forall u a b,mapped u ->Yaqk u a b ->P u) ->checked_declarations s Yar4 P.
Proof.
intros M use;cbn[Yar4 seq_tail Yar2 Yar1 Yi guestFn_bls_fp_inv_raw body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct(Yar8 v Sv)as(a&b&c&d&e&f& ->).
destruct(Yar8 w Sw)as(h&k&l&m&n&o& ->).
injection Iv as<-;injection Jv as<-.
apply(use _(limbs_value[a;b;c;d;e;f]) (limbs_value[h;k;l;m;n;o]));[exact M|].
repeat split.
- exists a,b,c,d,e,f;split;[unfold Yir;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists h,k,l,m,n,o;split;[unfold Yir;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists(n2w 1),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yir;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yir;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Local Opaque YaqN YaW YdL Yaqz.
Lemma YarA {F} price:Yar7=Some price ->forall(s:state 64 F),mapped s ->QcT.YbM s Yar1 price.
Proof.
intros Q s M;unfold Yar7 in Q.
destruct(YdL _ Yar6)as[a|]eqn:Z;[|discriminate Q].
destruct(YdL _ Yar3)as[b|]eqn:T;[|discriminate Q].
destruct Yaqz as[c|]eqn:Loop;[|discriminate Q].
destruct(YdL _ Yar5)as[d|]eqn:D;[|discriminate Q].
injection Q as<-;apply(YaPW s(strlit "az")One(strlit "bls_fp_is_zero") [Var Local(strlit "a")]Yar2 a(1+(b+declaration_work Yar4(1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert(Decl:FLOOKUP Yh(strlit "bls_fp_is_zero")=Some([(strlit "a",YS0)],(Yar6,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split.
- intros r t k;exact(@Ye8 F _ YaqO _ _ Z entry r t k M).
- intros ret u E;set(st:=set_var(strlit "az")ret(set_locals(locals s)u)).
assert(Mu:mapped u)by exact(YQ _ entry u _ E M).
change(QcT.YbM st(Seq Yar3 Yar4) (1+(b+declaration_work Yar4(1+(c+d))))).
apply YsL;[intros r t k;exact(@Ye8 F _ YaqO _ _ T st r t k Mu)|].
intros v Test;rewrite(YaOw Yar3 eq_refl st v Test).
apply checked_prefix;apply Yar9;[exact Mu|].
intros mid n m Mm I;change(QcT.YbM mid(Seq Yaqt Yar5) (1+(c+d))).
apply YsL;[exact(@Yar0 F _ Loop mid n m Mm I)|].
intros last R r t k;exact(@Ye8 F _ YaqO _ _ D last r t k(YQ _ _ _ _ R Mm)).
Qed.
Definition YarB:=325364813.
Example checked_bls_inverse:Yar7=Some YarB.
Proof. vm_compute;reflexivity. Qed.
Import Qqd.
Definition YarC:=YaqN|+ (strlit "bls_fp_inv_raw",YarB).
Lemma YarD {F} : @Ydt F(YaW YarC).
Proof.
assert(D:FLOOKUP Yh(strlit "bls_fp_inv_raw")=Some([(strlit "a",YS0)],(Yar1,YS0)))by(vm_compute;reflexivity).
apply(@Ymx F YaqN _ _ _ _ _ YaqO D).
intros s r t k M;exact(@YarA F _ checked_bls_inverse s M r t k).
Qed.
End Qa5S.
Module Qa5T.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbR QcT QPk Qa1c.
Local Opaque evaluate Yh.
Import QhI Qa2j Qoe QcB QbH QGJ Qqd QbM Qa5S.
Definition YarE:=List.map strlit["bls_fp_inv";"g1_normalize";"g1_encode";"bls_g1_add_exec";"pre_bls_g1_add";"fp2_inv";"g2_normalize";"g2_encode";"bls_g2_add_exec";"pre_bls_g2_add";"swu_sqrt_division_fp";"swu_g1";"map_fp_to_g1";"bls_map_fp_to_g1_exec";"pre_bls_map_fp_to_g1";"swu_sqrt_division_fp2";"swu_g2";"map_fp2_to_g2";"bls_map_fp2_to_g2_exec";"pre_bls_map_fp2_to_g2";"bls_g1_msm_exec";"pre_bls_g1_msm";"bls_g2_msm_exec";"pre_bls_g2_msm";"pair_accumulate";"fp6_inv";"fp12_inv";"fp12_final_exp";"bls_pairing_exec";"pre_bls_pairing";"kzg_decompress_g1";"kzg_load_g1";"kzg_verify";"kzg_point_evaluation_exec";"pre_kzg_point_evaluation"].
Definition YarF:=List.fold_left Yul YarE YarC.
Lemma YarG {F}:@Ydt F(YaW YarF).
Proof. apply(YoE Yul(fun t=>@Ydt F(YaW t)) (@YJn F)),YarD. Qed.
End Qa5T.
Module Qa5U.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QcL QU Qdf QdP Qsw Qa0I Qa0t QbR QQ QbM QaE Qat QmB.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qyo Qoe QcB QN QT.
Import Ast.
Open Scope N_scope.
Import QaO Qa5E QGJ Qqd Qa5T Qa2j.
Definition YarH key:=Cmp Less(panLang.Const(n2w 0)) (Var Local key):exp 64.
Lemma YarI {F} key(s:state 64 F)v:eval s(YarH key)=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ 0<w2n w.
Proof.
cbn[YarH eval];destruct(FLOOKUP(locals s)key)as[[[w]| | ]|]eqn:H;try discriminate.
intros A nz;exists w;split;[exact H|];destruct(N.eq_dec(w2n w)0)as[Z|];[|lia].
assert(w=n2w 0)as ->by(apply word_eq_w2n;exact Z);injection A as<-;contradiction nz;reflexivity.
Qed.
Lemma YarJ {F} key rest b:framed key rest=true ->let body:=Seq(Yw3 key)rest in @Yci F YI body b ->let p:=While(YarH key)body in forall(s:state 64 F)r t k,mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=YI p+(YI p+b)*YuD w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply(Ynt YI _ _(fun st j=>mapped st/\ j=YuD w2n st key)b);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz _ run ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map run ok H).
- destruct(YarI _ _ _ G nz)as(w&local&pos).
rewrite(Ywj _ _ _ _ local).
assert(pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as[exit|];[destruct exit|];try exact pos.
all:pose proof(YaKL key rest(dec_clock st)u w _ local keep run I)as step;exists(w2n w-1);split;[lia|split;[exact(YQ _ _ _ _ run Map)|rewrite(Ywj _ _ _ _ step);lia]].
Qed.
Definition YarK m:=Yul(Yapm m) (strlit "bn_mod").
Lemma YarL {F} m:@Ydt F(YaW m) -> @Ydt F(YaW(YarK m)).
Proof. intro E;apply YJn,Yapn,E. Qed.
Definition YarM c g b:=option_map(fun price=>(YI(While g b)+price)*(dimword 64-1)) (YdL c b).
Definition YarN c:=normal_quote_using(YarM c)c(Yi guestFn_modexp).
Lemma YarO {F} c n: @Ydt F c ->YarN c=Some n -> @Yci F YI(Yi guestFn_modexp)n.
Proof.
intro env;apply YBq;[exact env|].
cbn[Yi guestFn_modexp body loop_obligations];repeat split.
match goal with|- forall j,YarM c ?g(Seq ?head ?tail)=Some j ->_=>set(rest:=tail);change head with(Yw3(strlit "t"));change g with(YarH(strlit "t"))end.
intros j;unfold YarM;destruct(YdL _ _)as[price|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E ok W.
pose proof(YarJ(strlit "t")rest price ltac:(reflexivity) (@Ye8 F _ env _ _ Q)s r t k M E ok W)as H.
eapply N.le_trans;[exact H|apply N.add_le_mono_l,N.mul_le_mono_l];unfold YuD.
destruct(FLOOKUP _ _)as[[[w]| | ]|];try apply N.le_0_l;pose proof(w2n_lt w)as Lt;change(w2n w<18446744073709551616)in Lt;change(w2n w<=18446744073709551615);lia.
Qed.
Definition YarP:=2109106183089924738311444891210203504175570656824480969523461.
Definition YarQ:=YarK YarF|+ (strlit "modexp",YarP).
Example checked_exp_cost:YarN(YaW(YarK YarF))=Some YarP.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YarF YarN YarK YaW.
Lemma YarR {F}:@Ydt F(YaW YarQ).
Proof.
pose proof(@YarL F YarF YarG)as Env.
assert(D:FLOOKUP Yh(strlit "modexp")=Some(List.map(fun k=>(strlit k,One)) ["bp";"blen";"ep";"elen";"mp";"mlen";"out"],(Yi guestFn_modexp,One)))by(vm_compute;reflexivity).
exact(@Ymx F _ _ _ _ _ _ Env D(@YarO F _ _ Env checked_exp_cost)).
Qed.
Definition YK4:=Yul YarQ(strlit "pre_modexp").
Lemma YarS {F}:@Ydt F(YaW YK4).
Proof. apply YJn,YarR. Qed.
End Qa5U.
Module QtN.
Import Base.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa2j QT QN Qat QaE QJ QQ QcB QbM QU QcT QUR.
Open Scope N_scope.
Import QjZ QCt Qx8 Qa2u Qqd.
Definition YPk m name:=match FLOOKUP Yh name with|Some(_, (body,_))=>match YmC(YaW m)2 body with|Some n=>m|+ (name,n)|None=>m end|None=>m end.
Lemma YarT {F} root(s:state 64 F)m name:YiD root s(YaW m) ->YiD root s(YaW(YPk m name)).
Proof.
intro Env;unfold YPk;destruct(FLOOKUP Yh name)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmC _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Y8p root s m name ps b sh j Env D(YW4 root s _ 2 Env b j Q)).
Qed.
Definition inverse_table pre:=YC6|+ (strlit "fq12_inv",pre).
Definition check_table pre:=YPk(inverse_table pre)(strlit "bn254_pairing_check").
Definition YarU pre:=YPk(check_table pre)(strlit "pre_alt_bn128_pairing_check").
Import Qa5U.
Local Opaque YC6 YK4 YaW Yh YmC.
Lemma YarV {F} root(s:state 64 F)inv:Yb2 root s(Yi guestFn_fq12_inv)inv ->YiD root s(YaW(inverse_table inv)).
Proof.
intro Inv;apply(Y8p root s YC6(strlit "fq12_inv") [(strlit "d",One);(strlit "a",One)] (Yi guestFn_fq12_inv)One inv).
- intros f ps p rt j D Q;apply Ye1;exact(@YaX5 F f ps p rt j D Q).
- vm_compute;reflexivity.
- exact Inv.
Qed.
Lemma YarW {F} root(s:state 64 F)inv:Yb2 root s(Yi guestFn_fq12_inv)inv ->YiD root s(YaW(YarU inv)).
Proof. intro Inv;unfold YarU,check_table;exact(YarT root s _(strlit "pre_alt_bn128_pairing_check") (YarT root s(inverse_table inv) (strlit "bn254_pairing_check") (YarV root s inv Inv))). Qed.
Definition YarX base imported name p:=match YaW imported name with|Some n=>YdL(YaW(base|+ (name,n)))p|None=>None end.
Lemma YarY {F} root(s:state 64 F)base imported name args body rt p cap:YiD root s(YaW base) ->YiD root s(YaW imported) ->FLOOKUP Yh name=Some(args,(body,rt)) ->YarX base imported name p=Some cap ->Yb2 root s p cap.
Proof.
intros Bas Prices D;unfold YarX;destruct(YaW imported name)as[j|]eqn:Q;[|discriminate].
intro Checked;pose proof(Y8p root s base name args body rt j Bas D(Prices name args body rt j D Q))as Env.
exact(YN6 root s _ _ Env p cap(YTu p)Checked).
Qed.
Example pairing_declaration:FLOOKUP Yh(strlit "pre_alt_bn128_pairing_check")=Some([],(Yi guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YarZ {F} root(s:state 64 F):YiD root s(YaW YK4).
Proof. intros f args p rt j D Q;apply Ye1;exact(@YarS F _ _ _ _ _ D Q). Qed.
Definition Yara {F} root(s:state 64 F)inv cap(Inv:Yb2 root s(Yi guestFn_fq12_inv)inv) :=YarY root s YK4(YarU inv) (strlit "pre_alt_bn128_pairing_check")
[] (Yi guestFn_pre_alt_bn128_pairing_check)One YN1 cap(YarZ root s) (YarW root s inv Inv)pairing_declaration.
Abbreviation inverse_dispatch_quote inv:= (YarX YK4(YarU inv) (strlit "pre_alt_bn128_pairing_check")YN1).
Definition Yarb:=24199884344845902238829632352856609983107506262228795842481192904.
Definition Yarc:=124199884344845902238829632352856609983107506262228795842481192904.
Example reflected_inverse_quotes:(inverse_dispatch_quote 0,inverse_dispatch_quote(10^65))=
(Some Yarb,Some Yarc).
Proof. vm_compute;reflexivity. Qed.
Definition Yard {F} root(s:state 64 F)
(Inv:Yb2 root s(Yi guestFn_fq12_inv) (10^65)):=Yara root s _ _ Inv(f_equal snd reflected_inverse_quotes).
End QtN.
Module Qit.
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
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN.
Definition Yare:=List.map strlit["htab_item";"htab_del";"jdel";"jset";"set_account";"destroy_storage";"destroy_account";"u256_is_zero";"u256_add";"acct_is_empty";"modify_state_commit";"acct_copy";"create_ether";"mul64x64";"u256_mul"].
Definition Yarf:=fold_left YPk Yare system_table.
Definition Yarg:=YaW Yarf.
Definition Yarh:=counted_loop_extra Yarg 1.
Definition Yari:=[strlit "incorporate_tx_into_block"].
Definition Yarj f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some(0,[f])else option_map Y2r(Yarg f).
Definition Yark:=Yan1 Yarh Yarj(Yi guestFn_process_withdrawals).
Definition Yarl:=91707334739996094044070975941090572139322628231525354636366121820823336204167638.
Example withdrawals_reflect:Yark=Some(Yarl,Yari).
Proof. vm_compute;reflexivity. Qed.
Import Qqd.
Local Opaque system_table.
Lemma Yarm {F}:@Ydt F Yarg.
Proof.
unfold Yarg,Yarf;refine(Yahq YPk(fun m=>@Ydt F(YaW m))Yare _ Yare system_table(fun b H=>H)Yanp).
intros m f Env _;unfold YPk;destruct(FLOOKUP Yh f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmC _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Ymx m f ps b sh j Env D(YaIa _ 2 Env b j Q)).
Qed.
Local Opaque Yarg.
Definition Yarn(inc:N)f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else Yarg f.
Theorem Yaro {F} root(start:state 64 F)inc:Yb2 root start(Yi guestFn_incorporate_tx_into_block)inc ->Yb2 root start(Yi guestFn_process_withdrawals) (Yarl+inc).
Proof.
intro Merge.
assert(Env:YiD root start(Yarn inc)).
{ intros f ps p sh n D;unfold Yarn;destruct(bool_decide _)eqn:F0.
- apply bool_decide_spec in F0;subst;intros[= <-];Yanw D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block(@nil(mlstring*shape))One Merge.
- intros Q;apply Ye1;exact(Yarm _ _ _ _ _ D Q). }
assert(Q:YT8(fun _:mlstring=>inc)Yark(normal_quote_using Yarh(Yarn inc) (Yi guestFn_process_withdrawals))).
{ apply Yan2;intro f;unfold Yarj,Yarn;destruct(bool_decide _);[|apply YamC].
intros c[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
specialize(Q _ withdrawals_reflect);change(normal_quote_using Yarh(Yarn inc) (Yi guestFn_process_withdrawals)=Some(Yarl+(inc+0)))in Q;rewrite N.add_0_r in Q.
refine(YN6 root start Yarh(Yarn inc)Env _ _ _ Q).
unfold Yi;cbn[guestFn_process_withdrawals body loop_obligations];repeat apply conj;try exact I.
intros v P;unfold Yarh in P;cbn[counted_loop_extra]in P.
match type of P with context[normal_quote_using ?e ?env ?p]=>destruct(normal_quote_using e env p)eqn:Row;[|discriminate]end.
exact(YaIZ _ _ _ _ P(YaIa _ 0 Yarm _ _ Row)).
Qed.
End Qit.
Module QwE.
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
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QIp Qqd.
Definition access_leaf_table:=YamN|+ (strlit "htab_find_leaf",167189148973).
Definition access_helpers:=List.map strlit["htab_item";"htab_has"].
Definition Yarp:=fold_left Yul access_helpers access_leaf_table.
Definition access_check:=Yi guestFn_validate_block_access_list_gas_limit.
Definition Yarq:=YmC(YaW Yarp)2 access_check.
Definition Yarr:=1792744387588633399111040715717100026696692364388999.
Lemma Yars:Yarq=Some Yarr.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YamN.
Lemma Yart {F}:@Ydt F(YaW Yarp).
Proof.
apply(Yahq Yul(fun m=>@Ydt F(YaW m))access_helpers(fun a b H _=>YJn a b H)access_helpers access_leaf_table(fun b H=>H)).
apply(Ymx YamN(strlit "htab_find_leaf") [(strlit "t",One);(strlit "key",One)]
(Yi guestFn_htab_find_leaf)One 167189148973);[apply YamO|vm_compute;reflexivity|].
apply(@YaJx F _(2+YBl));[vm_compute;reflexivity|exact YaYK].
Qed.
Theorem Yaru {F}:@Yci F YI access_check Yarr.
Proof. exact(YaIa _ 2 Yart _ _ Yars). Qed.
End QwE.
Module QlE.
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
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE.
Definition Yarv message merge access_list state_root(f:mlstring):=if bool_decide(f=strlit "process_unchecked_system_transaction")then Yant message merge
else if bool_decide(f=strlit "process_withdrawals")then Yarl+merge
else if bool_decide(f=strlit "process_general_purpose_requests")then Yanv message merge
else if bool_decide(f=strlit "build_block_access_list_rlp")then access_list
else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then Yarr
else state_root.
End QlE.
Module QtT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU Q26 Qec.
Open Scope N_scope.
Import QdP QaO.
Lemma Yarw {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Zero;[discriminate E|].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Fixpoint framed_stride key(p:prog 64) :option N:=match p with|Seq a b=>match framed_stride key a,framed_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end|If _ a b=>match framed_stride key a,framed_stride key b with|Some x,Some y=>if x=?y then Some x else None|_,_=>None end|Dec name _ _ q|DecCall name _ _ _ q=>if decide(key=name)then None else framed_stride key q|Call(Some(Some(Local,name),None))_ _=>if decide(key=name)then None else Some 0|Call(Some(None,None))_ _=>Some 0|Call _ _ _=>None|While _ b=>if QaO.framed key b then Some 0 else None|_=>counter_effect key p end.
Lemma Yarx {F} key p d:framed_stride key p=Some d ->
@acts F key p(fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve[apply Ya5A;exact C].
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5C;auto.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|]eqn:A,
(framed_stride key p2)as[k|]eqn:B;try discriminate C;injection C as<-.
set(f:=fun w:word 64=>(w+n2w n)%w);set(g:=fun w:word 64=>(w+n2w k)%w).
replace(fun w:word 64=>(w+n2w(n+k))%w)with(fun w=>g(f w))by(apply functional_extensionality;intro w;unfold f,g;rewrite<- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply Ya5D;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|],(framed_stride key p2)as[k|];try discriminate C.
destruct(N.eqb_spec n k)as[<-|];[|discriminate C];injection C as<-;apply Ya5E;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(QaO.framed key p)eqn:B;[|discriminate];injection C as<-.
intros s w W;rewrite(proj1 WORD_ADD_0);destruct(evaluate(While e p,s))as[[r|]t]eqn:E;[destruct r|];try exact I.
+exact(Yarw _ _ s t E).
+change(Ya t key w);unfold Ya;rewrite(Ya7Q _ e _(Ybi key p B)s t None E I);exact W.
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+cbn[framed_stride]in C;destruct(decide(key=name));[discriminate C|].
injection C as<-. intros st w W;rewrite(proj1 WORD_ADD_0);exact(Ya5S _ _ _ _ n st w W).
+apply Ya5A;exact C.
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5T;auto.
Qed.
End QtT.
Module QTO.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QcL QU Qdf QdP Qsw Qa0I Qa0t QbR QQ QbM QaE Qat QmB.
Open Scope N_scope.
Import QJ QjZ QtT.
Definition Yary(g:exp 64)body b:=let price key limit:=if limit<? dimword 64 then match framed_stride key body with|Some 1=>Some((YI(While g body)+b)*limit) |_=>None end else None in
match g with Cmp Lower(Var Local key)rhs=>price key(Ya1p rhs)
|Cmp Less(Var Local key)rhs=>price key(Y6u rhs) |_=>None end.
Fixpoint framed_extra callee depth g b:option N:=match depth with O=>YaEC YI g b|S d=>match normal_quote_using(framed_extra callee d)callee b with|Some n=>Yary g b n|None=>None end end.
Definition Yarz callee depth:=normal_quote_using(framed_extra callee depth)callee.
Lemma Yas0 {F} (valid:prog 64 ->state 64 F ->Prop)project key guard body limit price(step:forall s q u,mapped s ->valid(While guard body)s ->child_run(While guard body)s q u ->valid q u)
(next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,mapped s ->valid(While guard body)s ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ project w<limit)
(stride:framed_stride key body=Some 1)
(cost:YBK valid body price) :let p:=While guard body in YBK valid p(YI p+(YI p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-YuD project st key).
eapply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(Ynt YI guard body(fun st j=>valid p st/\ mapped st/\ j=rank st)price);
[|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w&word&lt).
pose proof(Yarx _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(Ywj _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YQ _ _ _ _ run Map)|rewrite(Ywj _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma Yas1 {F} (valid:prog 64 ->state 64 F ->Prop)g body b extra(step:forall s q u,mapped s ->valid(While g body)s ->child_run(While g body)s q u ->valid q u) :Yary g body b=Some extra ->YBK valid body b ->YBK valid(While g body) (YI(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[Yary]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];destruct(framed_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(Yas0 valid w2n);[exact step| | |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1q _ _ _ U);lia].
- eapply(Yas0 valid Yfa);[exact step| | |exact S|exact B].
+intros;apply(YRD _ 1(Y6u g2));lia.
+intros;eapply Ya0S;eassumption.
Qed.
Lemma Yas2 {F} root(start:state 64 F)callee d:YiD root start callee ->forall p n,Yarz callee d p=Some n ->Yb2 root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YN6;[exact env|apply YTu].
- intros p n;apply YVu;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[framed_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yas1(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QTO.
Module Qa5V.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QcL QU Qdf QdP Qsw Qa0I Qa0t QbR QQ QbM QaE Qat QmB.
Open Scope N_scope.
Import QJ QjZ QtT QTO.
Import mlstring.
Definition Yas3:=mlstring->exp 64->option N.
Definition Yas4(limits:Yas3) (g:exp 64) (body:prog 64)b:=match g with Cmp Less(Var Local key)upper=>match limits key upper,framed_stride key body with|Some cap,Some 1=>if cap<? dimword 64 then Some((YI(While g body)+b)*cap)else None|_,_=>None end|_=>None end.
Fixpoint capped_extra limits callee depth g b:option N:=match depth with O=>None|S d=>match normal_quote_using(capped_extra limits callee d)callee b with|Some n=>Yas4 limits g b n|None=>None end end.
Definition Yas5 {F} root(start:state 64 F) (limits:Yas3) (g:exp 64) (body:prog 64):=forall key upper cap,g=Cmp Less(Var Local key)upper ->limits key upper=Some cap ->forall s v,mapped s ->reached root start(While g body)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ w2n w<cap.
Fixpoint counter_ranges {F} root(start:state 64 F)limits(p:prog 64):Prop:=match p with|While g b=>Yas5 root start limits g b/\counter_ranges root start limits b|Seq a b|If _ a b=>counter_ranges root start limits a/\counter_ranges root start limits b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>counter_ranges root start limits b|_=>True end.
End Qa5V.
Module QOs.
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
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QsR Qo8 QbH Qnd QLx QxI QlY QNv Qis QtN Qit QCt.
Definition root_helpers:=List.map strlit["htab_copy";"ws_storage_root_of";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"encode_account";"cache_get_root"].
Definition Yas6:=fold_left YPk root_helpers Yarf.
Definition Yas7 f:=match YaW Yas6 f with Some n=>Some n|None=>YaW YamN f end.
Definition account_quote:=YdL Yas7(Yi guestFn_encode_account).
Definition root_lookup f:=if bool_decide(f=strlit "encode_account")then account_quote else Yas7 f.
Definition Yas8(u d w:N)f:=if bool_decide(f=strlit "mpt_set")then Some u else
if bool_decide(f=strlit "mpt_root")then Some d else
if bool_decide(f=strlit "mpt_from_witness")then Some w else root_lookup f.
Import QTO Qa5V.
Import Qqd.
Local Opaque Yarf YamN.
Lemma Yas9 {F}:@Ydt F(YaW Yas6).
Proof.
unfold Yas6;refine(Yahq YPk(fun m=>@Ydt F(YaW m))root_helpers _ root_helpers Yarf(fun b H=>H)Yarm).
intros m f Env _;unfold YPk;destruct(FLOOKUP Yh f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmC _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Ymx m f ps b sh j Env D(YaIa _ 2 Env b j Q)).
Qed.
Lemma YasA {F}:@Ydt F Yas7.
Proof.
intros f ps p sh n D;unfold Yas7;destruct(YaW Yas6 f)eqn:H;[intros[= <-];exact(Yas9 _ _ _ _ _ D H)|exact(YamO _ _ _ _ _ D)].
Qed.
Local Opaque Yas7.
Lemma YasB {F}:@Ydt F root_lookup.
Proof.
intros f ps p sh n D;unfold root_lookup;destruct(bool_decide _)eqn:E;[|exact(YasA _ _ _ _ _ D)].
apply bool_decide_spec in E;subst;intro Q;assert(Work:@Yci F YI(Yi guestFn_encode_account)n)by(exact(Ye8 Yas7 YasA _ n Q)).
Yanw D "encode_account" guestFn_encode_account[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);(strlit "code_hash",One);(strlit "out",One)]One Work.
Qed.
Local Opaque root_lookup.
End QOs.
