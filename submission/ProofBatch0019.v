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

Module QmT.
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

Import QaJ Qwj QcK Qac QbL Qb4 Qx4 Qa0 QaX QfU Qa4 Qbe Qdh Qa3U.

Import Qc4 QbS QD1.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Lemma YapB {F} (s t:state 64 F)rv j:
eval s(Yba(strlit "ev")160)=Some(ValWord(n2w 0)) ->
evaluate(Yh guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_frame_epilogue)s=Some j ->
Yl t=Yl s/\ j=11.
Proof.
intros Err E W.
cbv[Yh guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YaaS p _ _ _ _ _(fun a b v H=>Yio p eq_refl a b _ H)E W)
as(mid&g&h&Choose&G&End&H& ->)end.
lazymatch type of Choose with evaluate(If ?test _ _,_)=_=>assert(Off:eval s test=Some(ValWord(n2w 0)))by
(change(eval s(Cmp NotEqual(Yba(strlit "ev")160) (Const(n2w 0)))=Some(ValWord(n2w 0)));
cbn[eval]in*;rewrite Err;reflexivity)end.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite Off in Choose.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Choose.
rewrite evaluate_eqn in Choose;injection Choose as<-.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _<-.
rewrite Ybb in G,H;cbn[work_layer]in G;rewrite Off in G;injection G as<-;injection H as<-;split;reflexivity.
Qed.

Definition Ypc:prog 64:=match Ybv with If _(Seq _(Seq _(If _ p _)))_=>p|_=>panLang.Skip end.
Example root_finish_quote:YaEF YI 0 Ypc=Some 14.
Proof. vm_compute;reflexivity. Qed.
Lemma YapC {F} g a b(s t:state 64 F)k:
eval s g=Some(ValWord(n2w 1)) ->evaluate(If g a b,s)=(None,t) ->
source_work YI(If g a b)s=Some k ->
exists j,evaluate(a,s)=(None,t) /\ source_work YI a s=Some j/\ k=1+operand_steps g+j.
Proof.
intros G E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
rewrite Ybb in W;cbn[work_layer]in W;rewrite G in W.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E,W;rewrite<-Ybb in W.
destruct(YaN YI a s)as(j&J);rewrite J in W;injection W as<-;exists j;auto.
Qed.
Lemma YapD {F} (s t:state 64 F)k:
code s=Yi ->Ya s(strlit "done")(n2w 1) ->
eval s(Yba(strlit "ev")160)=Some(ValWord(n2w 0)) ->
eval s(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(Ybv,s)=(None,t) ->source_work YI Ybv s=Some k ->
k<=40/\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Err Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(YapC _ _ _ _ _ _ On E W)as(j&Selected&J&K).
destruct(YahQ _ _ _ _ _ Selected J)as(u&a&b&Skip&A&Remaining&B& ->).
rewrite evaluate_eqn in Skip;injection Skip as<-;rewrite Ybb in A;injection A as<-.
destruct(YahQ _ _ _ _ _ Remaining B)as(z&c&d&Epi&Cost&Branch&U& ->).
destruct(YCu _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&fin&g&Args&L&Run&G& -> & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YapB(set_locals ls(dec_clock s))fin rv g Err Run G)as(Data& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(R:eval start(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yl fin) (Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Yba(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in*;rewrite R;reflexivity).
destruct(YapC _ _ _ _ _ _ Ctl Branch U)as(h&Finish&H& ->).
assert(Cz:code start=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YZa YI 0 Ypc 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+11)+(7+h))))in K;lia.
- destruct(Ya4 _ _ _ _ Finish)as(x&_&More);destruct(Ya4 _ _ _ _ More)as(y&_&Put).
destruct(YcX _ _ _ _ Put)as(v& [= <-] & ->);apply YaS.
Qed.

Lemma YapE {F} (s t:state 64 F)k:
code s=Yi ->eval s(Yba(strlit "ev")160)=Some(ValWord(n2w 0)) ->
eval s(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->YbS s t k ->4+k<=75.
Proof.
intros C Err Root(mid&u&j&_&D&Same&Run&J&End&Which).
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Same;exact C).
assert(Em:eval mid(Yba(strlit "ev")160)=Some(ValWord(n2w 0)))by
(change(eval(Yl mid) (Yba(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Same;exact Err).
assert(Rm:eval mid(Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by
(change(eval(Yl mid) (Yba(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(YapD mid u j Cm D Em Rm Run J);lia.
Qed.
End QmT.

Module QkU.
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

Import QaJ Qwj QcK Qac QbL Qb4 Qx4 Qa0 QaX QfU Qa4 Qbe Qdh Qa3U.

Import Qc4 QbS QD1.
Import ProtectedGlobal QQY QHD QcV QbW QQ.
Definition journal_key:=strlit "journal_n".
Definition journal_guard:=Cmp Lower(Var Local(strlit "snap")) (Var Global journal_key):exp 64.
Definition journal_body:=match Yh guestFn_state_restore with Seq(While _ p)_=>p|_=>panLang.Skip end.
Definition journal_tail:=match journal_body with Seq _ p=>p|_=>panLang.Skip end.
Definition YapF f:=if bool_decide(f=strlit "htab_del")then YaYM else YaX access_leaf_table f.
Import QaP.
Definition YapG:=695403911365791095273.
Lemma YapH:
(globals_check journal_key(routine_keeps_global journal_key 16)journal_tail,YdJ YapF journal_body)
=(true,Some YapG).
Proof. vm_compute;reflexivity. Qed.
Lemma YapI {F}:@Yds F YapF.
Proof.
intros f args p sh n Fn Q;unfold YapF in Q;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;apply(YaYO _ _ _ _ _ Fn);exact Q.
- exact(Yah3 _ _ _ _ _ Fn Q).
Qed.
Definition YDI {F} (s:state 64 F):=
match FLOOKUP(locals s)(strlit "snap"),FLOOKUP(globals s)journal_key with
|Some(Val(panSem.Word snap)),Some(Val(panSem.Word n))=>w2n n-w2n snap|_,_=>0 end.
Lemma YapJ {F} (s:state 64 F)v:
eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->
exists snap n,Ya s(strlit "snap")snap/\ FLOOKUP(globals s)journal_key=Some(ValWord n) /\ w2n snap<w2n n.
Proof.
cbn[journal_guard eval];destruct(FLOOKUP(locals s)_)as[[[snap]| | ]|]eqn:S,(FLOOKUP(globals s)_)as[[[n]| | ]|]eqn:N;try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(N.ltb_spec(w2n snap) (w2n n));intros[= <-]NZ;[|contradiction].
exists snap,n;split;[exact S|auto].
Qed.
Lemma YapK {F} (s u:state 64 F)v:
mapped s ->eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->
evaluate(journal_body,s)=(None,u) ->YDI u<YDI s.
Proof.
intros M Guard Nz Run;destruct(YapJ _ _ Guard Nz)as(snap&n&S&N&Less).
destruct(Ya4 _ _ _ _ Run)as(mid&Dec&Restore).
assert(Post:FLOOKUP(globals mid)journal_key=Some(ValWord(n-n2w 1)%w)).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;try discriminate Dec;injection Dec as<-.
unfold journal_key;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(globals_check_sound journal_key _(@YvW F journal_key 16)journal_tail
(f_equal fst YapH)mid u _(eq_trans(evaluate_code_invariant _ _ _ _ Dec)(proj1 M))Restore)as Keep.
pose proof(Ybk(strlit "snap")journal_body eq_refl s u None Run I)as L.
unfold YDI;unfold Ya in S;rewrite Keep,L,S,Post,N.
change(w2n(n-n2w 1)%w-w2n snap<w2n n-w2n snap).
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia).
change(w2n n-1-w2n snap<w2n n-w2n snap);lia.
Qed.

Definition YFB:prog 64:=While journal_guard journal_body.
Definition YapL n:=7+(4+YapG)*n.
Local Opaque access_leaf_table YaX YapF YapG YdJ.
End QkU.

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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qac QbL Qb4 Qx4 Qa0 QaX QfU Qa4 Qbe Qdh Qa3U.

Import Qc4 QbS QD1.
Import ProtectedGlobal QQY QHD QcV QbW QQ.
Import QkU Qit QaP.
Import SourceSemantics Parameters.
Definition YapM:=strlit "journal".
Definition YapN(base n:word 64):word 64:=(base+(n-n2w 1)*n2w 32)%w.
Lemma YapO {F} (s t:state 64 F)n:
mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate(journal_body,s)=(None,t) ->
exists base,FLOOKUP(globals s)YapM=Some(ValWord base) /\
FLOOKUP(globals t)YapM=Some(ValWord base) /\
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w) /\ ordinaryDomain(YapN base n).
Proof.
intros M N Run;destruct(Ya4 _ _ _ _ Run)as(mid&Dec&Tail).
assert(Mid:mid=set_global journal_key(ValWord(n-n2w 1)%w)s).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-;reflexivity|discriminate Dec]. }
subst mid;set(st:=set_global journal_key(ValWord(n-n2w 1)%w)s)in*.
assert(Cn:FLOOKUP(globals st)journal_key=Some(ValWord(n-n2w 1)%w))by
(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:FLOOKUP(globals st)YapM=FLOOKUP(globals s)YapM)by
(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdU _ _ _ _ _ _ Tail)as(v&u&Read&Body&Last).
assert(Addr:exists base,FLOOKUP(globals s)YapM=Some(ValWord base) /\ v=ValWord(YapN base n)).
{ cbn[eval extra.OPT_MMAP]in Read;unfold YapM in Cb;unfold journal_key in Cn;rewrite Cb,Cn in Read.
destruct(FLOOKUP(globals s)(strlit "journal"))as[[[base]| | ]|]eqn:R;try discriminate Read.
change(Some(ValWord(base+((n-n2w 1)*n2w 32+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
exists base;split;[exact R|reflexivity]. }
destruct Addr as(base&Base& ->).
destruct(YdU _ _ _ _ _ _ Body)as(cell&z&V&_).
assert(D:memaddrs st(YapN base n)).
{ cbn[eval]in V;rewrite(YaS st(strlit "r") (YapN base n))in V.
cbn[ValWord mem_load mem_load_f]in V;destruct(classical_dec _)as[Ok|Bad];try discriminate V;exact Ok. }
assert(Check:globals_check YapM(routine_keeps_global YapM 16)journal_tail=true)by(vm_compute;reflexivity).
pose proof(globals_check_sound YapM _(@YvW F YapM 16)_ Check st t _(proj1 M)Tail)as B.
pose proof(globals_check_sound journal_key _(@YvW F journal_key 16)_(f_equal fst YapH)st t _(proj1 M)Tail)as K.
exists base;split;[exact Base|split;[rewrite B,Cb;exact Base|split;[rewrite K;exact Cn|]]].
change(memaddrs s(YapN base n))in D;rewrite(proj2 M)in D;exact D.
Qed.

Definition YapP(p:word 64):=let x:=w2n p in
if(sourceBase<=?x) && (x+8<=?heapEnd)then 2+(x-sourceBase)/32 else 1.
Definition YapQ {F} (s:state 64 F):=
match FLOOKUP(globals s)YapM,FLOOKUP(globals s)journal_key with
|Some(Val(panSem.Word base)),Some(Val(panSem.Word n))=>YapP(YapN base n)
|_,_=>1 end.
Lemma YapR base n:ordinaryDomain(YapN base n) ->
YapP(YapN base(n-n2w 1)%w)<YapP(YapN base n).
Proof.
intro D;pose proof(YB5 _ D)as(Lo&Hi).
assert(Next:YapN base(n-n2w 1)%w=(YapN base n-n2w 32)%w)
by(unfold YapN;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
assert(Above:32<=w2n(YapN base n))by(change(2701131776<=w2n(YapN base n))in Lo;lia).
unfold YapP;rewrite Next,word_sub_w2n by(apply WORD_LS;exact Above).
change(w2n(n2w 32:word 64))with 32.
rewrite(proj2(N.leb_le _ _)Lo),(proj2(N.leb_le _ _)Hi).
destruct(N.leb_spec sourceBase(w2n(YapN base n)-32)),(N.leb_spec(w2n(YapN base n)-32+8)heapEnd);
cbn[andb];try lia.

Qed.
Lemma YapS {F} (s:state 64 F):YapQ s<=972029937.
Proof.
unfold YapQ;destruct(FLOOKUP(globals s)YapM)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold YapP;destruct(N.leb_spec sourceBase(w2n(YapN base n))),(N.leb_spec(w2n(YapN base n)+8)heapEnd);cbn[andb];try lia.
change(2701131776<=w2n(YapN base n))in H;change(w2n(YapN base n)+8<=33806089704)in H0;unfold sourceBase;lia.
Qed.
Lemma YapT {F} (s t:state 64 F)v:
mapped s ->eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->
evaluate(journal_body,s)=(None,t) ->YapQ t<YapQ s.
Proof.
intros M Guard Nz Run;destruct(YapJ _ _ Guard Nz)as(_&n&_&N&_).
destruct(YapO s t n M N Run)as(base&B&B' &N' &Cell).
unfold YapQ;rewrite B,B',N,N';apply YapR,Cell.
Qed.

Lemma YapU {F} (s:state 64 F):0<YapQ s.
Proof.
unfold YapQ;destruct(FLOOKUP(globals s)YapM)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold YapP;destruct(_&&_)%bool;lia.
Qed.
Local Opaque YapG YapF YdJ.
Lemma YapV {F} (s t:state 64 F)r k:
mapped s ->evaluate(YFB,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YFB s=Some k ->k<=4+(4+YapG)*YapQ s.
Proof.
intros M E Good W;refine(Ynt YI journal_guard journal_body
(fun st n=>mapped st/\ n=YapQ st)YapG _(YapQ s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros j J;exact(Ye6 _ YapI _ _(f_equal snd YapH) (dec_clock st)res u j Map Run Nt J).
- destruct res as[res|];[destruct res|];try exact(YapU st).
+exfalso;exact(Yio journal_body eq_refl(dec_clock st)u _ Run).
+exists(YapQ u);split;[exact(YapT(dec_clock st)u v Map Guard Nz Run)|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
Qed.
Definition YapW:=YapL 972029937.
Lemma YapX {F}:@Ycm F YI(Yh guestFn_state_restore)YapW.
Proof.
intros s r t k M E Good W;change(evaluate(Seq YFB(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YFB(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W;destruct(evaluate(YFB,s))as[[res|]u]eqn:Loop in E,W.
all:pose proof(N.mul_le_mono_l _ _(4+YapG) (YapS s))as Cap.
- injection E as<- <-;rewrite<-Ybb in W;destruct(YaN YI YFB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YapV _ _ _ _ M Loop Good J);change(1+j<=7+(4+YapG)*972029937);lia.
- rewrite<-Ybb in W;destruct(YaN YI YFB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(YapV _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+YapG)*972029937);lia.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qac QbL Qb4 Qx4 Qa0 QaX QfU Qa4 Qbe Qdh Qa3U.

Import Qc4 QbS QD1.
Import ProtectedGlobal QQY QHD QcV QbW QQ.
Import QmT Qa5C QkU QoW QbK.
Definition YapY:=List.map strlit[
"refill_frame_state_gas";"frame_halt";"charge_state_gas";"jset";"acct_copy";
"set_account";"htab_item";"htab_del";"jdel";"destroy_storage";
"destroy_account";"modify_state_commit";"set_code";"create_finish";"incorporate_child_on_error";
"min";"credit_state_gas_refund";"set_retdata";"lst_push";"log_append";
"htab_union_into";"incorporate_child_on_success";"address_to_u256";"frame_mem_release";"frame_exception";
"frame_epilogue"].
Definition YapZ:=access_leaf_table|+ (strlit "state_restore",YapW).
Definition Yapa:=List.fold_left Yua YapY YapZ.
Definition Yapb repair:=Yapa|+ (strlit "rollback_child_access",repair).
Definition Yapc repair:=YdJ(YaX(Yapb repair)) (Yh guestFn_finish_child).




Import Qqt QQB Qep.
Local Opaque access_leaf_table YaX YapW Yua YdJ.




Local Opaque Yapa.
End Qa5D.

Module QAQ.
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

Import QaJ Qwj QcK Qac QbL Qb4 Qx4 Qa0 QaX QfU Qa4 Qbe Qdh Qa3U.

Import Qc4 QbS QD1.
Import ProtectedGlobal QQY QHD QcV QbW QQ.
Import QmT QkU QoW QbK Qa5D QJ Qqt QQB Qep Qc2.
Local Opaque Yapa YdJ Yi Yh.
Lemma Y70 {F} root(start:state 64 F)m f ps p sh n:
YiY root start(YaX m) ->FLOOKUP Yi f=Some(ps,(p,sh)) ->
Yb2 root start p n ->YiY root start(YaX(m|+ (f,n))).
Proof.
intros Env Fn Budget name args body ret price D Q;unfold YaX in Q;rewrite FLOOKUP_UPDATE in Q;
destruct(decide _)as[->|Dif];[rewrite Fn in D;injection D as _<- _;injection Q as<-;exact Budget|exact(Env _ _ _ _ _ D Q)].
Qed.
Local Opaque YaX.
End QAQ.

Module QUJ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QT QN Qat QcV QbS Qqt Qa5B QJ QAQ Q7k QQ Qa7 Qbi.
Open Scope N_scope.
Import panLang.
Definition Yapd base first p second q n:=
let m:=base|+ (first,n)in
match YdJ(YaX m)p with
|Some j=>YdJ(YaX(m|+ (second,j)))q|None=>None end.
Lemma Yape {F} root(s:state 64 F)base pre_name params body ret name ps p rt q n cap:
YiY root s(YaX base) ->
FLOOKUP Yi pre_name=Some(params,(body,ret)) ->Yb2 root s body n ->
FLOOKUP Yi name=Some(ps,(p,rt)) ->
Yapd base pre_name p name q n=Some cap ->Yb2 root s q cap.
Proof.
intros Base D Paid L;unfold Yapd;set(m:=base|+ (pre_name,n)).
assert(M:YiY root s(YaX m))by exact(Y70 root s base pre_name params body ret n Base D Paid).
destruct(YdJ(YaX m)p)as[j|]eqn:P;[|discriminate].
intro Q;pose proof(YNN root s _ _ M p j(YSR p)P)as Pj.
pose proof(Y70 root s m name ps p rt j M L Pj)as Env.
exact(YNN root s _ _ Env q cap(YSR q)Q).
Qed.

Abbreviation entry_quote:= (Yapd Yagw(strlit "run_precompile")
(Yh guestFn_frame_prologue) (strlit "frame_prologue") (Yh guestFn_frame_start)).
Example startup_lookups:
FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yh guestFn_run_precompile,One)) /\
FLOOKUP Yi(strlit "frame_prologue")=Some([],(Yh guestFn_frame_prologue,One)).
Proof. split;vm_compute;reflexivity. Qed.

Lemma Yapf {F} root(s:state 64 F):YiY root s(YaX Yagw).
Proof. intros f ps p sh price Fn Price;apply Yfi;exact(@Yagx F _ _ _ _ _ Fn Price). Qed.
Definition Yapg {F} root(s:state 64 F)pre cap
(paid:Yb2 root s(Yh guestFn_run_precompile)pre):
entry_quote pre=Some cap ->Yb2 root s(Yh guestFn_frame_start)cap:=
Yape root s Yagw(strlit "run_precompile") [(strlit "idx",One)]
(Yh guestFn_run_precompile)One(strlit "frame_prologue") [] (Yh guestFn_frame_prologue)One
(Yh guestFn_frame_start)pre cap(Yapf root s) (proj1 startup_lookups)paid(proj2 startup_lookups).





Local Opaque Yapd Yi Yagw Yh.
End QUJ.

Module QEM.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qc2 QU Qdl QdY QtG Qa0I Qa0t QbW QQ QbS QaE Qat Qnn.
Open Scope N_scope.

Import QJ QkJ.
Lemma Yaph {F} (valid:prog 64 ->state 64 F ->Prop)project key guard body limit price
(step:forall s q u,mapped s ->valid(While guard body)s ->child_run(While guard body)s q u ->valid q u)
(next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,mapped s ->valid(While guard body)s ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->
exists w,Ya s key w/\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:YDx valid body price) :
let p:=While guard body in YDx valid p(YI p+(YI p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-Yuv project st key).
eapply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(Ynt YI guard body(fun st j=>valid p st/\ mapped st/\ j=rank st)price);
[|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w&word&lt).
pose proof(YhS _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(Yv9 _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YQ _ _ _ _ run Map)|rewrite(Yv9 _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma Yapi {F} (valid:prog 64 ->state 64 F ->Prop)g body b extra
(step:forall s q u,mapped s ->valid(While g body)s ->child_run(While g body)s q u ->valid q u) :
YaE8 YI g body b=Some extra ->YDx valid body b ->
YDx valid(While g body) (YI(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[YaE8]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];
destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(Yaph valid w2n);[exact step| | |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1q _ _ _ U);lia].
- eapply(Yaph valid Ye5);[exact step| | |exact S|exact B].
+intros;apply(YQ7 _ 1(Y6a g2));lia.
+intros;eapply Ya0S;eassumption.
Qed.

Lemma YWv {F} root(start:state 64 F)callee d:
YiY root start callee ->forall p n,Ymv callee d p=Some n ->Yb2 root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YNN;[exact env|apply YSR].
- intros p n;apply YWx;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yapi(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QEM.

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
Import QnN Qdl QU QN QBt QA7 Qa1M QbS Qc2 QbW Qat QT QQ QfG Qnn QaE.
Open Scope N_scope.

Import asm.
Import Qx3 Qa1N Qa1O QaP Qa0I QbL Qa1P.
Definition Yapj:=normal_quote_using(division_loop_extra 2)YaIs(Yh guestFn_bn_divmnu).
Lemma Yapk {F}:@loop_obligations(division_loop_extra 2)F(Yh guestFn_bn_divmnu).
Proof. cbv[Yh guestFn_bn_divmnu body];division_obligations. Qed.
Theorem Yapl {F} n:Yapj=Some n -> @Ycm F YI(Yh guestFn_bn_divmnu)n.
Proof. apply YBe;[apply YaIt|apply Yapk]. Qed.
Definition Yapm:=43556142965880123370332700395151978135777.
Example checked_bn_division:Yapj=Some Yapm.
Proof. vm_compute;reflexivity. Qed.
Import Qqt QcV.
Definition Yapn(m:Yox):=m|+ (strlit "bn_divmnu",Yapm).
Lemma Yapo {F} m:@Yds F(YaX m) -> @Yds F(YaX(Yapn m)).
Proof.
intro Env;assert(D:FLOOKUP Yi(strlit "bn_divmnu")=Some(List.map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n";"un";"vn"],(Yh guestFn_bn_divmnu,One)))by(vm_compute;reflexivity).
exact(@YmM F m _ _ _ _ _ Env D(@Yapl F _ checked_bn_division)).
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
Import QeY QN Qa2o Qa2p.
Local Opaque Yi evaluate.
Import Qa2q Qig Qa2r Qa1y Qa1a Qa1z.
Definition Yapp {F} (s:state 64 F)k n:=exists a b c d e f,Yik s k[a;b;c;d;e;f] /\ limbs_value[a;b;c;d;e;f]=n.
Definition limb_args k j:=[Var Local k;Var Local j]:list(exp 64).
Definition Yapq {F} fn(pred:N->N->v 64->Prop):=forall(s:state 64 F)k j a b args p ls sh ret t,
code s=Yi ->Yapp s k a ->Yapp s j b ->
extra.OPT_MMAP(eval s)(limb_args k j)=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->pred a b ret.
Lemma Yapr {F} fn p sh(pred:N->N->v 64->Prop):
FLOOKUP Yi fn=Some([(strlit "a",YSq);(strlit "b",YSq)],(p,sh)) ->
(forall(entry t:state 64 F)a b c d e f i j k l m n ret,Yik entry(strlit "a") [a;b;c;d;e;f] ->
Yik entry(strlit "b") [i;j;k;l;m;n] ->evaluate(p,entry)=(Some(panSem.Return ret),t) ->
pred(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;n])ret) -> @Yapq F fn pred.
Proof.
intros D spec s k j x y args q ls shape ret t Code(a&b&c&d&e&f&X& <-) (i&h&z&l&m&n&Y& <-)A L E.
unfold Yik in X,Y;cbn[limb_args extra.OPT_MMAP eval]in A;rewrite X,Y in A;injection A as<-.
change(lookup_code(code s)fn[six a b c d e f;six i h z l m n]=Some(q,(ls,shape)))in L.
rewrite Code,(YaWI _ _ _ a b c d e f i h z l m n D)in L;injection L as<- <- <-.
eapply spec;[| |exact E];unfold Yik,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yaps {F}:@Yapq F(strlit "bls_fp_lt_raw") (fun a b v=>v=ValWord(YP9(a<?b))).
Proof.
eapply Yapr with(p:=Yh guestFn_bls_fp_lt_raw)(sh:=One);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E;rewrite(YaOn _ _ _ _ _ _ _ _ _ _ _ _ _ X Y)in E;now injection E.
Qed.
Lemma Yapt xs ys c rs k:subtraction_chain xs ys c rs k ->List.length rs=List.length xs.
Proof. intro C;induction C;cbn;congruence. Qed.
Lemma Yapu {F}:@Yapq F(strlit "bls_fp_sub_raw") (fun x y v=>y<=x ->
exists a b c d e f k,v=packed[a;b;c;d;e;f;k] /\ limbs_value[a;b;c;d;e;f]=x-y).
Proof.
eapply Yapr with(p:=Yh guestFn_bls_fp_sub_raw)(sh:=YaWG);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E Order.
destruct(YaLk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y E)as(rs&carry&chain& ->).
destruct(YaLb _ _ _ _ chain Order)as[V _];pose proof(Yapt _ _ _ _ _ chain)as Len.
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
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qig QeY QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Definition r_key:=strlit "r".
Definition c_key:=strlit "c".
Definition Yapv:exp 64:=panLang.RStruct(List.map(fun w=>panLang.Const w)YaQG).
Definition Yapw:=[Var Local r_key;Yapv].
Lemma Yapx {F} (s:state 64 F)a b c d fn body shape args p ls sh:
code s=Yi ->Yik s r_key[a;b;c;d] ->
FLOOKUP Yi fn=Some(YaP4,(body,shape)) ->
extra.OPT_MMAP(eval s)Yapw=Some args ->
lookup_code(code s)fn args=Some(p,(ls,sh)) ->
let entry:=set_locals ls(dec_clock s)in p=body/\ Yik entry(strlit "a") [a;b;c;d] /\ Yik entry(strlit "b")YaQG.
Proof.
intros Code R D A L entry;unfold Yik in R;cbn[Yapw extra.OPT_MMAP eval]in A;rewrite R in A;injection A as<-.
rewrite Code in L;change(lookup_code Yi fn[quad a b c d;quad(n2w 18446744073709551615) (n2w 4294967295) (n2w 0) (n2w 18446744069414584321)]=Some(p,(ls,sh)))in L.
rewrite(YaM7 fn(strlit "a") (strlit "b")body shape _ _ _ _ _ _ _ _ ltac:(discriminate)D)in L.
injection L as<- <- <-;split;[reflexivity|];split;unfold entry,Yik,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import asm.
Definition sa:=strlit "sa".
Definition Yapy:prog 64:=Seq(Assign Local r_key(panLang.RStruct[YQd sa 0;YQd sa 1;YQd sa 2;YQd sa 3]))
(Assign Local c_key(Op Add[Var Local c_key;YQd sa 4])).
Definition Yapz:=DecCall sa(Comb[One;One;One;One;One]) (strlit "u256_add_carry")Yapw Yapy.
Lemma Yaq0 {F} (s t:state 64 F)w a b c d k:
Yik s sa[a;b;c;d;k] ->Ya s c_key w ->
evaluate(Yapy,s)=(None,t) ->
Yik t r_key[a;b;c;d] /\ Ya t c_key(w+k)%w.
Proof.
intros A W E;unfold Yik in A;unfold Yapy in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval extra.OPT_MMAP YQd]in E;rewrite A in E;cbn in E.
destruct(is_valid_value _ _ _ _)eqn:V;[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP YQd set_kvar set_var set_locals locals]in E;rewrite !FLOOKUP_UPDATE in E.
change(FLOOKUP(locals s)c_key=Some(ValWord w))in W.
rewrite W,A in E;cbn in E;match type of E with context[if ?z then _ else _]=>destruct z end;[|discriminate E].
injection E as<-;unfold Yik,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|].
change(Some(ValWord(w+(k+n2w 0))%w)=Some(ValWord(w+k)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition debt(w:word 64):=if w2n w=?0 then 0 else radix-w2n w.
Lemma Yaq1 w k:0<w2n w ->w2n k<=1 ->debt(w+k)%w=debt w-w2n k.
Proof.
intros NZ C;unfold debt,word_add;rewrite w2n_n2w;change(dimword 64)with radix.
pose proof(w2n_lt w)as B;change(w2n w<radix)in B.
assert(L:(w2n w=?0)=false)by(apply N.eqb_neq;lia);rewrite L.
destruct(N.eq_dec(w2n w+w2n k)radix)as[Eq|Ne].
- rewrite Eq,N.Div0.mod_same;change(0=radix-w2n w-w2n k);lia.
- rewrite N.mod_small by lia;assert(P:(w2n w+w2n k=?0)=false)by(apply N.eqb_neq;lia);rewrite P;lia.
Qed.
Lemma Yaq2 {F} (s t:state 64 F)a b c d w:
code s=Yi ->Yik s r_key[a;b;c;d] ->Ya s c_key w ->0<w2n w ->
evaluate(Yapz,s)=(None,t) ->
exists i j k l w',Yik t r_key[i;j;k;l] /\ Ya t c_key w' /\
2*debt w'+YaQC YTx YaQH(limbs_value[i;j;k;l]) <
2*debt w+YaQC YTx YaQH(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YPJ _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
assert(D:FLOOKUP Yi(strlit "u256_add_carry")=Some(YaP4,(Yh guestFn_u256_add_carry,Comb[One;One;One;One;One])))by(vm_compute;reflexivity).
destruct(Yapx _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> &X&Y).
destruct(YaQL _ a b c d _ _ _ _ X Y)as(i&j&k&l&carry&Result&Small&Balance).
rewrite Run in Result;injection Result as ->.
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in*.
assert(V:Yik entry sa[i;j;k;l;carry])by(unfold entry,Yik;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(Yaq0 entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold Yik;rewrite End,FLOOKUP_pan_res_var_thm;exact R'|].
split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;exact C'|].
rewrite(Yaq1 w carry NZ Small);destruct YaQI as(P&M&Half).
eapply YaQE;try eassumption.
- exact(YaLZ[a;b;c;d]).
- exact(YaLZ[i;j;k;l]).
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
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qig QeY QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5G.
Import asm.
Definition ltp:=strlit "ltp".
Definition Yaq3:prog 64:=Seq(panLang.Call(Some(Some(Local,r_key),None)) (strlit "u256_sub")Yapw)
(Assign Local c_key(Op Sub[Var Local c_key;Var Local ltp])).
Definition Yaq4:=DecCall ltp One(strlit "u256_lt")Yapw Yaq3.
Lemma Yaq5 {F} (s t:state 64 F)a b c d w:
code s=Yi ->Yik s r_key[a;b;c;d] ->Ya s c_key w ->0<w2n w ->
evaluate(Yaq4,s)=(None,t) ->
exists i j k l w',Yik t r_key[i;j;k;l] /\ Ya t c_key w' /\
2*w2n w'+YaQD YaQH(limbs_value[i;j;k;l]) <
2*w2n w+YaQD YaQH(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YPJ _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
assert(D:FLOOKUP Yi(strlit "u256_lt")=Some(YaP4,(Yh guestFn_u256_lt,One)))by(vm_compute;reflexivity).
destruct(Yapx _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> &X&Y).
rewrite(YaOm _ _ _ _ _ _ _ _ _ X Y)in Run;injection Run as<- <-.
set(flag:=YP9(limbs_value[a;b;c;d]<?YaQH)).
change(evaluate(Yaq3,set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))) )=(None,v))in Tail.
set(entry:=set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))))in*.
unfold Yaq3 in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
destruct(YaMX _ _ _ _ _ Sub)as(args' &p' &ls' &sh' &res&last&A' &L' &Body&Loc).
assert(R':Yik entry r_key[a;b;c;d])by(unfold entry,Yik;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Ds:FLOOKUP Yi(strlit "u256_sub")=Some(YaP4,(Yh guestFn_u256_sub,Yg9)))by(vm_compute;reflexivity).
destruct(Yapx entry _ _ _ _ _ _ _ _ _ _ _ Code R' Ds A' L')as(-> &X' &Y').
destruct(YaQJ _ _ _ _ _ _ _ _ X' Y' Body NZ)as(rs&Out&Lower).
destruct(YaMS _ _ _ Body)as(i&j&k&l& ->).
assert(rs=[i;j;k;l])as ->by(apply YaP6;symmetry;exact Out).
assert(W:Ya mid c_key w)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact C).
assert(B:Ya mid ltp flag)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail;unfold Ya in B,W;rewrite W,B in Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as<-;exists i,j,k,l,(w-flag)%w;split.
- unfold Yik;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Bnd:w2n flag<=w2n w)by(unfold flag,YP9;destruct(_<? _);change(1<=w2n w) ||change(0<=w2n w);lia).
rewrite word_sub_w2n by(apply WORD_LS;exact Bnd).
unfold flag,YP9;destruct(limbs_value[a;b;c;d]<?YaQH)eqn:Test;cbn zeta in Lower;rewrite Test in Lower;exact Lower.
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
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qig QeY QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5G.
Import asm.
Import Qa5H.
Lemma Yaq6 {F} (s t:state 64 F)w:
evaluate(Yh guestFn_u256_add_carry,s)=(Some(panSem.Return w),t) ->
exists a b c d k,w=packed[a;b;c;d;k].
Proof.
intro E;pose proof(YaLc(Yh guestFn_u256_add_carry)eq_refl s t w E)as Q.
cbn[Yh guestFn_u256_add_carry body]in Q;fold YaLd in Q.
do 4(let lo:=fresh "lo" in let hi:=fresh "hi" in apply YaMQ in Q;destruct Q as(lo&hi&Q)).
cbn[row_result eval extra.OPT_MMAP YaLe set_var set_locals locals]in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as<-;do 5 eexists;reflexivity.
Qed.
Definition ready {F} (s:state 64 F):=exists a b c d w,Yik s r_key[a;b;c;d] /\ Ya s c_key w.
Lemma Yaq7 {F} (s t:state 64 F)w:code s=Yi ->Ya s c_key w ->
evaluate(Yapz,s)=(None,t) ->ready t.
Proof.
intros Code C E;destruct(YPJ _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
unfold lookup_code in L;rewrite Code,YaMC in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
destruct(Yaq6 _ _ _ Run)as(i&j&k&l&carry& ->).
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in*.
assert(V:Yik entry sa[i;j;k;l;carry])by(unfold entry,Yik;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(Yaq0 entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold Yik|unfold Ya];rewrite End,FLOOKUP_pan_res_var_thm;assumption.
Qed.
Lemma Yaq8 {F} (s t:state 64 F)w:code s=Yi ->Ya s c_key w ->
evaluate(Yaq4,s)=(None,t) ->ready t.
Proof.
intros Code C E;destruct(YPJ _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
set(entry:=set_var ltp ret(set_locals(locals s)u))in*.
unfold Yaq3 in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
assert(Cm:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code).
destruct(YaMY _ _ _ _ _ YaMW Cm Sub)as(i&j&k&l&R).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail.
destruct(FLOOKUP(locals mid)c_key)as[[[cw]| | ]|];try discriminate Tail;
destruct(FLOOKUP(locals mid)ltp)as[[[fw]| | ]|];try discriminate Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as<-;exists i,j,k,l,(cw-fw)%w;split.
- unfold Yik;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R.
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
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qig QeY QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5G.
Import asm.
Import Qa5H Qa5I QbW Qat QaE QQ Qit Qi0.
Definition YXa(negative:bool) :exp 64:=
let z:=panLang.Const(n2w 0)in let c:=Var Local c_key in if negative then Cmp Less c z else Cmp Less z c.
Lemma Yaq9 {F} neg(s:state 64 F)v:eval s(YXa neg)=Some(ValWord v) ->v<>n2w 0 ->
exists w,Ya s c_key w/\ 0<w2n w.
Proof.
destruct neg;cbn[YXa eval];destruct(FLOOKUP(locals s)c_key)as[[[w]| | ]|]eqn:W;try discriminate;
intros[= <-]NZ;exists w;split;try exact W;destruct(N.eq_dec(w2n w)0)as[Z|];try lia.
all:assert(w=n2w 0)as ->by(apply word_eq_w2n;exact Z);contradiction NZ;reflexivity.
Qed.
Definition YFS(negative:bool):=if negative then Yapz else Yaq4.
Definition Y4Q(negative:bool) (w:word 64)r:=if negative then
2*debt w+YaQC YTx YaQH r else 2*w2n w+YaQD YaQH r.
Definition YaqA:=2*radix+3.
Lemma YaqB neg w r:1+Y4Q neg w r<YaqA.
Proof.
unfold YaqA,Y4Q,debt,YaQC,YaQD;pose proof(w2n_lt w)as B;change(w2n w<radix)in B;
destruct neg,(w2n w=?0),(r<?YTx-YaQH),(r<?YaQH);lia.
Qed.
Definition YaqC {F} neg(s:state 64 F)n:=mapped s/\ (n=YaqA \/exists a b c d w,
Yik s r_key[a;b;c;d] /\ Ya s c_key w/\ n=1+Y4Q neg w(limbs_value[a;b;c;d])).
Theorem YaqD {F} neg price: @Ycm F YI(YFS neg)price ->
let loop:=While(YXa neg) (YFS neg)in
@Ycm F YI loop(YI loop+(YI loop+price)*YaqA).
Proof.
intros Paid loop s r t k Map Run Ok Work.
eapply(Ynt YI _ _(YaqC neg)price);[|exact(conj Map(or_introl eq_refl))|exact Run|exact Ok|exact Work].
intros st n v out u[M I]G NZ Clock E good;split;[intro h;exact(Paid(dec_clock st)out u h M E good)|].
destruct(Yaq9 _ _ _ G NZ)as(w&W&Pos).
assert(Npos:0<n)by(destruct I as[->|(a&b&c&d&cw&R&C& ->)];[unfold YaqA|];lia).
destruct out as[out|];[destruct out|];try exact Npos.
- exfalso;apply(YEd(YFS neg)ltac:(destruct neg;reflexivity)_ _ E).
- assert(M':mapped u)by exact(YQ _ _ _ _ E(M:mapped(dec_clock st))).
destruct I as[->|(a&b&c&d&cw&R&C& ->)].
+assert(V:ready u)by(destruct neg;[exact(Yaq7(dec_clock st)u _(proj1 M)W E)|exact(Yaq8(dec_clock st)u _(proj1 M)W E)]).
destruct V as(i&j&k' &l&w' &Rt&Wt).
exists(1+Y4Q neg w' (limbs_value[i;j;k';l]));split;[apply YaqB|split;[exact M'|right;do 5 eexists;eauto]].
+assert(cw=w)as ->by(unfold Ya in C,W;rewrite C in W;now injection W).
assert(D:exists i j k' l w',Yik u r_key[i;j;k';l] /\ Ya u c_key w' /\
Y4Q neg w' (limbs_value[i;j;k';l])<Y4Q neg w(limbs_value[a;b;c;d])).
{ destruct neg;[exact(Yaq2(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)|exact(Yaq5(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)]. }
destruct D as(i&j&k' &l&w' &Rt&Wt&Lt).
exists(1+Y4Q neg w' (limbs_value[i;j;k';l]));split;[lia|split;[exact M'|right;do 5 eexists;eauto]].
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
Import Qa1d Qa1e Qa1f QN QQ QeY Qa1g Qig Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbW Qc9 QO8 Qa1c.
Local Opaque evaluate Yi.
Import QhL Qa2j QoW QbK QGc Qqt QbS Qa2m Qa2s Qa5J QQ QcV QbW Qat QaE.
Definition YaqE:=Yua YaW9(strlit "p256_fp_reduce").
Definition YaqF c(g:exp 64)b:=option_map(fun cost=>(YI(While g b)+cost)*YaqA) (YdJ c b).
Definition reduction_tail d:=let p:=Yh d in suffix_at(YaWd p)p.
Definition YaqG c d:=let p:=Yh d in Yp7(prefix_price c(YaWd p)p)
(normal_quote_using(YaqF c)c(reduction_tail d)).
Lemma YaqH {F} c neg n: @Yds F c ->
YaqF c(YXa neg) (YFS neg)=Some n ->
@Ycm F YI(While(YXa neg) (YFS neg))
(YI(While(YXa neg) (YFS neg))+n).
Proof.
intros env;unfold YaqF;destruct(YdJ c(YFS neg))as[price|]eqn:Q;[|discriminate].
intros[= <-];exact(YaqD neg price(@Ye6 F _ env _ _ Q)).
Qed.
Lemma YaqI {F} c d n: @Yds F c -> (d=guestFn_p256_fp_mul \/d=guestFn_p256_fp_sqr) ->
YaqG c d=Some n -> @Ycm F YI(Yh d)n.
Proof.
intros env choice;unfold YaqG;destruct(prefix_price c _ _)as[a|]eqn:A,(normal_quote_using _ _ _)as[b|]eqn:B;try discriminate.
intros[= <-];apply(@prefix_price_sound F _ env _ _ _ A b).
refine(@YBe F _ _ env _ _ _ B).
destruct choice as[->| ->].
all:repeat split;first[exact(@YaqH F c true _ env)|exact(@YaqH F c false _ env)|intro q;first[exact(@YaqH F c true q env)|exact(@YaqH F c false q env)]].
Qed.
Definition YaqJ:=9112691572412518501134.
Definition YaqK:=9112691572412518500836.
Example checked_reduction_prices:
(YaqG(YaX YaqE)guestFn_p256_fp_mul,YaqG(YaX YaqE)guestFn_p256_fp_sqr)=
(Some YaqJ,Some YaqK).
Proof. vm_compute;reflexivity. Qed.
Import QeY Qa21.
Definition YaqL:=YaqE|+ (strlit "p256_fp_mul",YaqJ) |+ (strlit "p256_fp_sqr",YaqK).
Local Opaque YaW9 YaqG YaX.
Lemma YaqM {F} : @Yds F(YaX YaqL).
Proof.
assert(env:@Yds F(YaX YaqE))by(apply YI6,YaWA).
assert(M:FLOOKUP Yi(strlit "p256_fp_mul")=Some(YaP4,(Yh guestFn_p256_fp_mul,Yg9)))by(vm_compute;reflexivity).
assert(S:FLOOKUP Yi(strlit "p256_fp_sqr")=Some([(strlit "a",Yg9)],(Yh guestFn_p256_fp_sqr,Yg9)))by(vm_compute;reflexivity).
pose proof(@YmM F YaqE _ _ _ _ _ env M(@YaqI F _ _ _ env(or_introl eq_refl) (f_equal fst checked_reduction_prices)))as mid.
exact(@YmM F _ _ _ _ _ _ mid S(@YaqI F _ _ _ env(or_intror eq_refl) (f_equal snd checked_reduction_prices))).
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
Import Qa1d Qa1e Qa1f QN QQ QeY Qa1g Qig Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbW Qc9 QO8 Qa1c.
Local Opaque evaluate Yi.
Import QhL Qa2j QoW QcV QbK QGc Qqt QbS Qa5K.
Definition YaqN:=List.fold_left Yua
(List.map strlit["p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_set_infinity";"p256_set_affine";"p256_ec_double";"p256_ec_add_affine"])YaqL.
Definition YaqO:=List.fold_left Yua(List.map strlit["p256_verify";"pre_p256verify"])
(YaKY YaqN(strlit "p256_ec_mul2")).
Lemma YaqP {F} : @Yds F(YaX YaqO).
Proof.
apply(Yoz Yua(fun t=>@Yds F(YaX t)) (@YI6 F)).
apply YaKZ,(Yoz Yua(fun t=>@Yds F(YaX t)) (@YI6 F)),YaqM.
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
Import QeY QN Qa2o Qa2p.
Local Opaque Yi evaluate.
Import QQ Qa2q QbW QbS QaE Qat Qc9 QoW Qa5L Qa1g Qa1y Qa1z.
Definition YaqQ key aux:=While(YaLp key) (YaWU key aux).
Definition YaqR:list(word 64):=[n2w 0;n2w 0;n2w 0;n2w 0;n2w 0;n2w 0].
Lemma YaqS a b c d e f:limbs_value[a;b;c;d;e;f]=0 -> [a;b;c;d;e;f]=YaqR.
Proof. cbn[limbs_value];intro Z;unfold YaqR;repeat f_equal;apply word_eq_w2n;match goal with|- w2n ?w=_=>change(w2n w=0);lia end. Qed.
Lemma YaqT {F} key aux(s:state 64 F) :key<>aux ->code s=Yi ->
Yik s key YaqR ->Y9x s aux ->fst(evaluate(YaqQ key aux,s))=Some TimeOut.
Proof.
intros D;remember(clock s)as n eqn:Eq;revert s Eq;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros st Eq Code A X.
assert(G:eval st(YaLp key)=Some(ValWord(n2w 1)))by(unfold Yik in A;cbn[YaLp YQd eval extra.OPT_MMAP];rewrite A;reflexivity).
unfold YaqQ;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
destruct(clock st=?0)eqn:T;[reflexivity|];apply N.eqb_neq in T;rewrite fix_clock_evaluate.
destruct(evaluate(YaWU key aux,dec_clock st))as[r u]eqn:Run.
destruct(classical_dec(r=Some TimeOut))as[->|Ok];[reflexivity|].
destruct(YaWV(dec_clock st)u _ _ _ _ _ _ _ _ _ D Code A X Run Ok)as(-> &Z&Y&_).
pose proof(evaluate_clock _ _ _ _ Run)as Bound;cbn[dec_clock set_clock clock]in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)Z Y).
Qed.
Lemma YaqU {F} (s:state 64 F)key a b c d e f:
Yik s key[a;b;c;d;e;f] ->
eval s(YaLp key)=Some(ValWord(YP9(N.even(limbs_value[a;b;c;d;e;f])))).
Proof.
intro H;unfold Yik in H;cbn[YaLp YQd eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(if bool_decide(word_and a(n2w 1)=n2w 0)then n2w 1 else n2w 0))=
Some(ValWord(YP9(N.even(limbs_value[a;b;c;d;e;f]))))).
change(limbs_value[a;b;c;d;e;f])with(w2n a+18446744073709551616*limbs_value[b;c;d;e;f]).
rewrite N.even_add,N.even_mul;change(N.even 18446744073709551616)with true;rewrite Bool.orb_true_l.
assert(Mask:word_and a(n2w 1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change(n2w(N.land(w2n a)1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64);destruct(w2n a)as[|[p|p|]];reflexivity. }
rewrite Mask;destruct(N.even(w2n a));reflexivity.
Qed.
Definition YaqV {F} key aux(s:state 64 F)n:=mapped s/\ Y9x s aux/\ exists a b c d e f,
Yik s key[a;b;c;d;e;f] /\ 0<limbs_value[a;b;c;d;e;f] /\ n=N.log2(limbs_value[a;b;c;d;e;f]).
Lemma YaqW {F} key aux price:key<>aux -> @Ycm F YI(YaWU key aux)price ->
forall(s:state 64 F)r t k n,YaqV key aux s n ->evaluate(YaqQ key aux,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(YaqQ key aux)s=Some k ->
k<=YI(YaqQ key aux)+(YI(YaqQ key aux)+price)*n.
Proof.
intros D Paid s r t k n I E nt W;eapply(Ynt YI _ _(YaqV key aux)price);[|exact I|exact E|exact nt|exact W].
intros st z v o u(M&X&a&b&c&d&e&f&A&P& ->)G NZ Clock B ok.
split;[intro h;exact(Paid(dec_clock st)_ _ h M B ok)|].
destruct(YaWV(dec_clock st)u key aux _ _ _ _ _ _ _ D(proj1 M)A X B ok)as(-> &Post&Y&Keep).
rewrite(YaqU _ _ _ _ _ _ _ _ A)in G.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:Ev;[|change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction].
assert(1<limbs_value[a;b;c;d;e;f])by(destruct(limbs_value[a;b;c;d;e;f])as[|[p|p|]];try discriminate Ev;lia).
destruct(YaLv _ H)as[Pos Less].
exists(N.log2(N.div2(limbs_value[a;b;c;d;e;f])));split;[exact Less|].
split;[exact(YQ _ _ _ _ B M)|split;[exact Y|]].
exists(YRM a b),(YRM b c),(YRM c d),(YRM d e),(YRM e f),(word_lsr f 1).
split;[exact Post|];change(0<limbs_value(half_limbs[a;b;c;d;e;f]) /\ N.log2(N.div2(limbs_value[a;b;c;d;e;f]))=N.log2(limbs_value(half_limbs[a;b;c;d;e;f])));rewrite YaLQ;auto.
Qed.
Definition YaqX c key aux:=
option_map(fun cost=>let g:=YI(YaqQ key aux)in g+(g+cost)*383) (YdJ c(YaWU key aux)).
Theorem YaqY {F} c key aux price: @Yds F c ->key<>aux ->YaqX c key aux=Some price ->
forall(s:state 64 F),mapped s ->Y9x s key ->Y9x s aux ->YbL s(YaqQ key aux)price.
Proof.
intros env D Q s M(a&b&h&d&e&f&A)X.
destruct(N.eq_dec(limbs_value[a;b;h;d;e;f])0)as[Z|P].
- rewrite(YaqS _ _ _ _ _ _ Z)in A;pose proof(YaqT _ _ _ D(proj1 M)A X)as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- unfold YaqX in Q;destruct(YdJ _ _)as[cost|]eqn:B;[|discriminate Q];injection Q as<-.
intros r t k E nt W;set(n:=N.log2(limbs_value[a;b;h;d;e;f])).
assert(I:YaqV key aux s n)by(split;[exact M|split;[exact X|exists a,b,h,d,e,f;split;[exact A|split;[lia|reflexivity]]]]).
pose proof(YaqW key aux cost D(@Ye6 F _ env _ _ B)s r t k n I E nt W)as Paid.
set(g:=YI(YaqQ key aux));change(k<=g+(g+cost)*383);eapply N.le_trans;[exact Paid|change(g+(g+cost)*n<=g+(g+cost)*383);apply N.add_le_mono_l,N.mul_le_mono_l].
pose proof(YaLZ[a;b;h;d;e;f])as R;change(limbs_value[a;b;h;d;e;f]<2^384)in R.
assert(Pos:0<limbs_value[a;b;h;d;e;f])by lia;apply(proj1(N.log2_lt_pow2 _ _ Pos))in R;unfold n;lia.
Qed.
Import QcV.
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
Import QeY QN Qa2o Qa2p.
Local Opaque Yi evaluate.
Import QQ Qa2q QbW QbS QaE Qat Qc9 QoW Qa5L Qa1g Qa1y Qa1z Qa5M.
Theorem YaqZ {F} key aux(s t:state 64 F)a b c d e f:
key<>aux ->code s=Yi ->Yik s key[a;b;c;d;e;f] ->Y9x s aux ->
evaluate(YaqQ key aux,s)=(None,t) ->
exists i j k l m o,Yik t key[i;j;k;l;m;o] /\ halves_to(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;o]) /\
Y9x t aux/\ other_locals key aux s t.
Proof.
intro D;remember(clock s)as n eqn:Eq;revert s t a b c d e f Eq.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t a b c d e f Eq Code H A E.
unfold YaqQ in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaqU _ _ _ _ _ _ _ _ H)in E.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:G;cbn[YP9 ValWord bool_decide negb]in E.
2:{ injection E as<-;exists a,b,c,d,e,f;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(YaWU key aux,dec_clock s))as[r u]eqn:B.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaWV(dec_clock s)u _ _ _ _ _ _ _ _ _ D Code H A B nt)as[-> [W[Au Keep]]].
pose proof(evaluate_clock _ _ _ _ B)as bound;cbn[dec_clock set_clock clock]in bound.
destruct(IH(clock u)ltac:(lia)u t(YRM a b) (YRM b c) (YRM c d) (YRM d e) (YRM e f) (word_lsr f 1)
eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)Code)W Au E)
as(i&j&k&l&m&o&Ht&Step&At&Tail).
exists i,j,k,l,m,o;split;[exact Ht|];split.
- apply strip_even;[exact G|];change(halves_to(limbs_value(half_limbs[a;b;c;d;e;f])) (limbs_value[i;j;k;l;m;o]))in Step.
rewrite YaLQ in Step;exact Step.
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
Import Qa1d Qa1e Qa1f QN QeY Qc9 Qa1z Qa1g QbW QQ QoW QcV QbS QbK Qat QtP Qk9 Qa20 Qa2q Qa5M Qa5N Qa5L.
Definition Yaqa:=outer_step guestFn_bls_fp_inv_raw.
Definition Yaqb:=seq_head Yaqa.
Definition Yaqc:=seq_head(seq_tail 1 Yaqa).
Definition Yaqd:=seq_tail 4 Yaqa.
Lemma Yaqe:Yaqa=Seq Yaqb(Seq Yaqc
(Seq(YaqQ u_key x1_key) (Seq(YaqQ v_key x2_key)Yaqd))).
Proof. reflexivity. Qed.
Definition Yaqf:= (YdJ(YaX YaqO)Yaqb,
YdJ(YaX YaqO)Yaqc,YaqX(YaX YaqO)u_key x1_key,YaqX(YaX YaqO)v_key x2_key,
YdJ(YaX YaqO)Yaqd).
Definition Yaqg:=
match Yaqf with(Some a,Some b,Some c,Some d,Some e)=>Some(1+(a+(1+(b+(1+(c+(1+(d+e))))))))
|_=>None end.

Lemma Yaqh {F} key aux(s t:state 64 F)name:other_locals key aux s t ->
name<>key ->name<>aux ->Y9x s name ->Y9x t name.
Proof. intros K D E(a&b&c&d&e&f&V);exists a,b,c,d,e,f;unfold Yik;rewrite K by assumption;exact V. Qed.
Local Opaque YaqO YaX YdJ YaqX.
Theorem Yaqi {F} price:Yaqg=Some price ->
forall(s:state 64 F),mapped s ->Y9x s u_key ->Y9x s v_key ->Y9x s x1_key ->
Y9x s x2_key ->Qc9.YbL s Yaqa price.
Proof.
intros Q s M U V X Y;unfold Yaqg,Yaqf in Q.
destruct(YdJ _ Yaqb)as[a|]eqn:A;[|discriminate Q].
destruct(YdJ _ Yaqc)as[b|]eqn:B;[|discriminate Q].
destruct(YaqX(YaX YaqO)u_key x1_key)as[c|]eqn:C;[|discriminate Q].
destruct(YaqX(YaX YaqO)v_key x2_key)as[d|]eqn:D;[|discriminate Q].
destruct(YdJ _ Yaqd)as[e|]eqn:E;[|discriminate Q].
injection Q as<-;rewrite Yaqe;apply YsB.
- intros r t k;exact(@Ye6 F _ YaqP _ _ A s r t k M).
- intros t T;rewrite(YaOx Yaqb eq_refl s t T);apply YsB.
+intros r u k;exact(@Ye6 F _ YaqP _ _ B s r u k M).
+intros u T2;rewrite(YaOx Yaqc eq_refl s u T2);apply YsB.
*exact(@YaqY F _ u_key x1_key _ YaqP ltac:(discriminate)C s M U X).
*intros mid Run;destruct U as(i&j&k&l&m&n&Us).
destruct(YaqZ u_key x1_key s mid i j k l m n ltac:(discriminate)
(proj1 M)Us X Run)as(i' &j' &k' &l' &m' &n' &Ui&Half&X' &Keep).
pose proof(YQ _ _ _ _ Run M)as Mmid.
apply YsB.
-- apply(@YaqY F _ v_key x2_key _ YaqP ltac:(discriminate)D mid Mmid).
all:eapply Yaqh;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact(@Ye6 F _ YaqP _ _ E last r t' k0(YQ _ _ _ _ R Mmid)).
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
Import QeY QN Qa2o Qa2p.
Local Opaque Yi evaluate.
Import Qa2q Qig Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20.
Definition Yaqj key other aux aux2 tmp:=DecCall tmp YaWG(strlit "bls_fp_sub_raw") (limb_args key other)
(Seq(Assign Local key(YaWX tmp)) (panLang.Call(Some(Some(Local,aux),None)) (strlit "bls_fp_sub") (limb_args aux aux2))).
Lemma Yaqk {F} (s t:state 64 F)key other aux aux2 tmp a b:
key<>tmp ->aux<>tmp ->key<>aux ->code s=Yi ->Yapp s key a ->Yapp s other b ->b<=a ->
evaluate(Yaqj key other aux aux2 tmp,s)=(None,t) ->
Yapp t key(a-b) /\ Y9x t aux/\ other_locals key aux s t.
Proof.
intros KT AT KA Code X Y Le E;unfold Yaqj in E.
destruct(YPJ _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&last&A&L&Sub&Tail&End).
destruct(@Yapu F s key other a b _ _ _ _ _ _ Code X Y A L Sub Le)as(i&j&k&l&m&n&carry& -> &Eq).
set(entry:=set_var tmp(packed[i;j;k;l;m;n;carry]) (set_locals(locals s)u))in*.
assert(V:Yik entry tmp[i;j;k;l;m;n;carry])by(unfold Yik,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite(YaWY _ _ _ _ _ _ _ _ _ V)in Tail.
destruct(is_valid_value _ _ _ _);[|discriminate Tail].
set(mid:=set_var key(six i j k l m n)entry)in*.
destruct(YaMX mid last _ _ _ Tail)as(vs&pc&ls2&shape&value&z&Args&Lookup&Diff&Loc).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sub)Code).
rewrite Cm in Lookup;assert(D:FLOOKUP Yi(strlit "bls_fp_sub")=Some([(strlit "a",YSq);(strlit "b",YSq)],(Yh guestFn_bls_fp_sub,YSq)))by(vm_compute;reflexivity).
rewrite(YaWa _ _ _ _ _ _ _ _ _ D Lookup)in Diff.
destruct(YaWc(set_locals ls2(dec_clock mid))z value Cm Diff)as(p0&p1&p2&p3&p4&p5& ->).
split.
- exists i,j,k,l,m,n;split;[|exact Eq];unfold Yik;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;reflexivity.
- split;[exists p0,p1,p2,p3,p4,p5;unfold Yik;rewrite End,FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;repeat destruct(decide _);congruence||reflexivity|].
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
Import QeY QN Qa2o Qa2p.
Local Opaque Yi evaluate.
Import Qa2q Qig Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20 Qa5P.
Import asm.
Definition Yaql {F} (s:state 64 F)a b:=Yapp s u_key a/\ Yapp s v_key b/\ Y9x s x1_key/\ Y9x s x2_key.
Lemma Yaqm {F} (s t:state 64 F)k n:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->Yapp s k n ->Yapp t k n.
Proof. intros Eq(a&b&c&d&e&f&H&V);exists a,b,c,d,e,f;split;[unfold Yik;rewrite Eq;exact H|exact V]. Qed.
Lemma Yaqn {F} (s t:state 64 F)k:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->Y9x s k ->Y9x t k.
Proof. intros Eq(a&b&c&d&e&f&H);exists a,b,c,d,e,f;unfold Yik;rewrite Eq;exact H. Qed.
Lemma Yaqo {F} (s t:state 64 F)a b:
(forall k,k<>strlit "ult" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->
Yaql s a b ->Yaql t a b.
Proof.
intros Loc(U&V&X&Y);repeat split;
first[eapply Yaqm;[apply Loc;discriminate|eassumption]|eapply Yaqn;[apply Loc;discriminate|eassumption]].
Qed.
Definition Yaqp:prog 64:=If(Cmp asm.Equal(Var Local(strlit "ult"))(panLang.Const(n2w 0)))
(Yaqj u_key v_key x1_key x2_key(strlit "d")) (Yaqj v_key u_key x2_key x1_key(strlit "e")).
Lemma Yaqq:Yaqd=DecCall(strlit "ult")One(strlit "bls_fp_lt_raw") [Var Local u_key;Var Local v_key]Yaqp.
Proof. reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem Yaqr {F} (s t:state 64 F)a b:code s=Yi ->
Yaql s a b ->N.odd a=true ->N.odd b=true ->evaluate(Yaqd,s)=(None,t) ->
exists i j,Yaql t i j/\ Y7m i j<Y7m a b.
Proof.
intros Code I Oa Ob E;rewrite Yaqq in E.
destruct(YPJ _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&w&u&last&A&L&C&Branch&End).
destruct I as(U&V&X&Y).
pose proof(@Yaps F s u_key v_key a b args p ls sh w u Code U V A L C)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YP9(a<?b))) (set_locals(locals s)u))in*.
assert(Mid:Yaql entry a b).
{ eapply(Yaqo s);[|repeat split;assumption].
intros k D;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Out:forall n m,Yaql last n m ->Yaql t n m).
{ intros n m;apply Yaqo;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence. }
assert(Code':code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ C)Code).
destruct Mid as(U' &V' &X' &Y').
unfold Yaqp in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YP9(a<?b))))by
(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(a<?b)eqn:Ord;cbn[YP9 ValWord asm.word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(Yaqk entry last v_key u_key x2_key x1_key(strlit "e")b a ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' V' U' ltac:(lia)Branch)as[New[Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+eapply Yaqm;[apply Keep;discriminate|exact U'].
+exact New.
+eapply Yaqn;[apply Keep;discriminate|exact X'].
+exact Coeff.
+unfold Y7m;apply N.add_lt_mono_l,YaLM;assumption||lia.
- apply N.ltb_ge in Ord.
destruct(Yaqk entry last u_key v_key x1_key x2_key(strlit "d")a b ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' U' V' Ord Branch)as[New[Coeff Keep]].
exists(a-b),b;split;[apply Out;repeat split|].
+exact New.
+eapply Yaqm;[apply Keep;discriminate|exact V'].
+exact Coeff.
+eapply Yaqn;[apply Keep;discriminate|exact Y'].
+unfold Y7m;apply N.add_lt_mono_r,YaLM;assumption.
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
Import QeY QN Qa2o Qa2p.
Local Opaque Yi evaluate.
Import Qa2q Qig Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20 Qa5P.
Import asm.
Import QO8 Qa5Q Qa5M Qa5N Qh6 Qi0 QbW Qat QQ Qc9 QbS.
Lemma Yaqs {F} key aux(s t:state 64 F)a:key<>aux ->code s=Yi ->
Yapp s key a ->Y9x s aux ->evaluate(YaqQ key aux,s)=(None,t) ->
exists n,Yapp t key n/\ N.odd n=true/\ YaLK n<=YaLK a/\ Y9x t aux/\ other_locals key aux s t.
Proof.
intros D Code(i&j&k&l&m&n&A& <-)X E.
destruct(YaqZ key aux s t i j k l m n D Code A X E)as(a&b&c&d&e&f&V&Step&Xt&Keep).
destruct(YaOq _ _ Step)as[P[Odd Bound]];exists(limbs_value[a;b;c;d;e;f]);split;[|auto].
exists a,b,c,d,e,f;auto.
Qed.
Theorem Yaqt {F} (s t:state 64 F)a b:
code s=Yi ->Yaql s a b ->evaluate(Yaqa,s)=(None,t) ->
exists i j,Yaql t i j/\ Y7m i j<Y7m a b.
Proof.
intros Code(U&V&X&Y)E;rewrite Yaqe in E.
destruct(YpG _ _ _ _ E)as(st&Fst&E1);rewrite(YaOx Yaqb eq_refl s st Fst)in E1.
destruct(YpG _ _ _ _ E1)as(st2&Snd&E2);rewrite(YaOx Yaqc eq_refl s st2 Snd)in E2.
destruct(YpG _ _ _ _ E2)as(mid&Uloop&E3).
destruct(YpG _ _ _ _ E3)as(last&Vloop&Tail).
destruct(Yaqs u_key x1_key s mid a ltac:(discriminate)
Code U X Uloop)as(i&Ui&Oi&Li&Xm&Keep).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Uloop)Code).
assert(Vm:Yapp mid v_key b)by(eapply Yaqm;[apply Keep;discriminate|exact V]).
assert(Ym:Y9x mid x2_key)by(eapply Yaqn;[apply Keep;discriminate|exact Y]).
destruct(Yaqs v_key x2_key mid last b ltac:(discriminate)
Cm Vm Ym Vloop)as(j&Vj&Oj&Lj&Yt&Keep2).
assert(I:Yaql last i j).
{ repeat split;try assumption;first[eapply Yaqm;[apply Keep2;discriminate|eassumption]|
eapply Yaqn;[apply Keep2;discriminate|eassumption]]. }
destruct(Yaqr last t i j(eq_trans(evaluate_code_invariant _ _ _ _ Vloop)Cm)I Oi Oj Tail)
as(n&m&Out&Less);exists n,m;split;[exact Out|unfold Y7m in*;lia].
Qed.

Definition Yaqu:=While(panLang.Const(n2w 1))Yaqa.
Definition Yaqv {F} (s:state 64 F)n:=mapped s/\ exists a b,Yaql s a b/\ n=1+Y7m a b.
Lemma Yaqw {F} (s:state 64 F)key n:Yapp s key n ->Y9x s key.
Proof. intros(a&b&c&d&e&f&H&V);exists a,b,c,d,e,f;exact H. Qed.
Lemma Yaqx {F} (s:state 64 F)key n:Yapp s key n ->n<2^384.
Proof. intros(a&b&c&d&e&f&H& <-);exact(YaLZ[a;b;c;d;e;f]). Qed.
Lemma Yaqy {F} :forall s t:state 64 F,evaluate(Yaqa,s)<>(Some panSem.Continue,t).
Proof.
rewrite Yaqe;repeat apply YaPR;
first[apply YaPS;reflexivity|apply YaIS|apply YEd;reflexivity].
Qed.
Local Opaque Yaqg.
Lemma Yaqz {F} price:Yaqg=Some price ->forall(s:state 64 F)n,
Yaqv s n ->YbL s Yaqu(YI Yaqu+(YI Yaqu+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply(Ynt YI _ _(@Yaqv F)price);
[|exact I|exact E|exact nt|exact W].
intros st m g z u(M&a&b&Inv& ->)G NZ Clock Run ok.
split.
- destruct Inv as(U&V&X&Y).
intro j;exact(@Yaqi F price Q(dec_clock st)M(Yaqw _ _ _ U) (Yaqw _ _ _ V)X Y z u _ Run ok).
- destruct z as[z|].
+destruct z;try lia;exfalso;exact(Yaqy _ _ Run).
+destruct(Yaqt(dec_clock st)u _ _(proj1 M)Inv Run)as(i&j&Next&Less).
exists(1+Y7m i j);split;[lia|];split;[exact(YQ _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition Yar0:=option_map(fun p=>let g:=YI Yaqu in g+(g+p)*1535)Yaqg.
Theorem Yar1 {F} n:Yar0=Some n ->forall(s:state 64 F)a b,
mapped s ->Yaql s a b ->YbL s Yaqu n.
Proof.
intros Q s a b M I r t k E nt W;unfold Yar0 in Q.
destruct Yaqg as[p|]eqn:P;[|discriminate Q];injection Q as<-.
assert(Inv:Yaqv s(1+Y7m a b))by(split;[exact M|exists a,b;auto]).
pose proof(@Yaqz F p P s _ Inv r t k E nt W)as Bound.
destruct I as[U[V _]];pose proof(YaLN 384 a b ltac:(lia) (Yaqx _ _ _ U) (Yaqx _ _ _ V))as Cap.
set(g:=YI Yaqu)in*;change(Y7m a b<=1534)in Cap.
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
Import QeY QN Qa2o Qa2p.
Local Opaque Yi evaluate.
Import Qa2q Qig Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20 Qa5P.
Import asm.
Import QO8 Qa5Q Qa5M Qa5N Qh6 Qi0 QbW Qat QQ Qc9 QbS Qa5L Qa5R QhL Qa0Y QtP Qc7 QcV QoW.
Definition Yar2:=Yh guestFn_bls_fp_inv_raw.
Definition Yar3:=match Yar2 with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition Yar4:=seq_head Yar3.
Definition Yar5:=seq_tail 1 Yar3.
Definition Yar6:=seq_tail 1(drop_declarations Yar5).
Definition Yar7:=Yh guestFn_bls_fp_is_zero.
Definition Yar8:=match YdJ(YaX YaqO)Yar7,
YdJ(YaX YaqO)Yar4,Yar0,
YdJ(YaX YaqO)Yar6 with
|Some a,Some b,Some c,Some d=>Some(YI Yar2+(a+(1+(b+declaration_work Yar5(1+(c+d))))))|_,_,_,_=>None end.

Lemma Yar9(v0:v 64):shape_of v0=YSq ->YaWR v0.
Proof.
destruct v0 as[|vs|];try discriminate;intro H.
do 6(let x:=fresh "x" in destruct vs as[|x vs];[discriminate H|];destruct x as[[x]| | ];try discriminate H).
destruct vs;[do 6 eexists;reflexivity|discriminate H].
Qed.
Lemma YarA {F} (s:state 64 F) (P:state 64 F->Prop) :mapped s ->
(forall u a b,mapped u ->Yaql u a b ->P u) ->checked_declarations s Yar5 P.
Proof.
intros M use;cbn[Yar5 seq_tail Yar3 Yar2 Yh guestFn_bls_fp_inv_raw body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct(Yar9 v Sv)as(a&b&c&d&e&f& ->).
destruct(Yar9 w Sw)as(h&k&l&m&n&o& ->).
injection Iv as<-;injection Jv as<-.
apply(use _(limbs_value[a;b;c;d;e;f]) (limbs_value[h;k;l;m;n;o]));[exact M|].
repeat split.
- exists a,b,c,d,e,f;split;[unfold Yik;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists h,k,l,m,n,o;split;[unfold Yik;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists(n2w 1),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yik;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yik;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Local Opaque YaqO YaX YdJ Yar0.
Lemma YarB {F} price:Yar8=Some price ->
forall(s:state 64 F),mapped s ->
Qc9.YbL s Yar2 price.
Proof.
intros Q s M;unfold Yar8 in Q.
destruct(YdJ _ Yar7)as[a|]eqn:Z;[|discriminate Q].
destruct(YdJ _ Yar4)as[b|]eqn:T;[|discriminate Q].
destruct Yar0 as[c|]eqn:Loop;[|discriminate Q].
destruct(YdJ _ Yar6)as[d|]eqn:D;[|discriminate Q].
injection Q as<-;apply(YaPX s(strlit "az")One(strlit "bls_fp_is_zero") [Var Local(strlit "a")]Yar3 a(1+(b+declaration_work Yar5(1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert(Decl:FLOOKUP Yi(strlit "bls_fp_is_zero")=Some([(strlit "a",YSq)],(Yar7,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split.
- intros r t k;exact(@Ye6 F _ YaqP _ _ Z entry r t k M).
- intros ret u E;set(st:=set_var(strlit "az")ret(set_locals(locals s)u)).
assert(Mu:mapped u)by exact(YQ _ entry u _ E M).
change(Qc9.YbL st(Seq Yar4 Yar5) (1+(b+declaration_work Yar5(1+(c+d))))).
apply YsB;[intros r t k;exact(@Ye6 F _ YaqP _ _ T st r t k Mu)|].
intros v Test;rewrite(YaOx Yar4 eq_refl st v Test).
apply checked_prefix;apply YarA;[exact Mu|].
intros mid n m Mm I;change(Qc9.YbL mid(Seq Yaqu Yar6) (1+(c+d))).
apply YsB;[exact(@Yar1 F _ Loop mid n m Mm I)|].
intros last R r t k;exact(@Ye6 F _ YaqP _ _ D last r t k(YQ _ _ _ _ R Mm)).
Qed.
Definition YarC:=325364813.
Example checked_bls_inverse:Yar8=Some YarC.
Proof. vm_compute;reflexivity. Qed.
Import Qqt.
Definition YarD:=YaqO|+ (strlit "bls_fp_inv_raw",YarC).
Lemma YarE {F} : @Yds F(YaX YarD).
Proof.
assert(D:FLOOKUP Yi(strlit "bls_fp_inv_raw")=Some([(strlit "a",YSq)],(Yar2,YSq)))by(vm_compute;reflexivity).
apply(@YmM F YaqO _ _ _ _ _ YaqP D).
intros s r t k M;exact(@YarB F _ checked_bls_inverse s M r t k).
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
Import Qa1d Qa1e Qa1f QN QQ QeY Qa1g Qig Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbW Qc9 QO8 Qa1c.
Local Opaque evaluate Yi.
Import QhL Qa2j QoW QcV QbK QGc Qqt QbS Qa5S.
Definition YarF:=List.map strlit["bls_fp_inv";"g1_normalize";"g1_encode";"bls_g1_add_exec";"pre_bls_g1_add";"fp2_inv";"g2_normalize";"g2_encode";"bls_g2_add_exec";"pre_bls_g2_add";"swu_sqrt_division_fp";"swu_g1";"map_fp_to_g1";"bls_map_fp_to_g1_exec";"pre_bls_map_fp_to_g1";"swu_sqrt_division_fp2";"swu_g2";"map_fp2_to_g2";"bls_map_fp2_to_g2_exec";"pre_bls_map_fp2_to_g2";"bls_g1_msm_exec";"pre_bls_g1_msm";"bls_g2_msm_exec";"pre_bls_g2_msm";"pair_accumulate";"fp6_inv";"fp12_inv";"fp12_final_exp";"bls_pairing_exec";"pre_bls_pairing";"kzg_decompress_g1";"kzg_load_g1";"kzg_verify";"kzg_point_evaluation_exec";"pre_kzg_point_evaluation"].
Definition YarG:=List.fold_left Yua YarF YarD.
Lemma YarH {F}:@Yds F(YaX YarG).
Proof. apply(Yoz Yua(fun t=>@Yds F(YaX t)) (@YI6 F)),YarE. Qed.
End Qa5T.

Module Qa5U.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qc2 QU Qdl QdY QtG Qa0I Qa0t QbW QQ QbS QaE Qat Qnn.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qx3 QoW QcV QN QT.
Import Ast.
Open Scope N_scope.
Import QaP Qa5E QGc Qqt Qa5T Qa2j.
Definition YarI key:=Cmp Less(panLang.Const(n2w 0)) (Var Local key):exp 64.
Lemma YarJ {F} key(s:state 64 F)v:
eval s(YarI key)=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ 0<w2n w.
Proof.
cbn[YarI eval];destruct(FLOOKUP(locals s)key)as[[[w]| | ]|]eqn:H;try discriminate.
intros A nz;exists w;split;[exact H|];destruct(N.eq_dec(w2n w)0)as[Z|];[|lia].
assert(w=n2w 0)as ->by(apply word_eq_w2n;exact Z);injection A as<-;contradiction nz;reflexivity.
Qed.
Lemma YarK {F} key rest b:framed key rest=true ->
let body:=Seq(YwU key)rest in @Ycm F YI body b ->
let p:=While(YarI key)body in forall(s:state 64 F)r t k,mapped s ->
evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
k<=YI p+(YI p+b)*Yuv w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply(Ynt YI _ _(fun st j=>mapped st/\ j=Yuv w2n st key)b);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz _ run ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map run ok H).
- destruct(YarJ _ _ _ G nz)as(w&local&pos).
rewrite(Yv9 _ _ _ _ local).
assert(pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as[exit|];[destruct exit|];try exact pos.
all:pose proof(YaKM key rest(dec_clock st)u w _ local keep run I)as step;
exists(w2n w-1);split;[lia|split;[exact(YQ _ _ _ _ run Map)|rewrite(Yv9 _ _ _ _ step);lia]].
Qed.

Definition YarL m:=Yua(Yapn m) (strlit "bn_mod").
Lemma YarM {F} m:@Yds F(YaX m) -> @Yds F(YaX(YarL m)).
Proof. intro E;apply YI6,Yapo,E. Qed.
Definition YarN c g b:=option_map(fun price=>(YI(While g b)+price)*(dimword 64-1)) (YdJ c b).
Definition YarO c:=normal_quote_using(YarN c)c(Yh guestFn_modexp).
Lemma YarP {F} c n: @Yds F c ->YarO c=Some n -> @Ycm F YI(Yh guestFn_modexp)n.
Proof.
intro env;apply YBe;[exact env|].
cbn[Yh guestFn_modexp body loop_obligations];repeat split.
match goal with|- forall j,YarN c ?g(Seq ?head ?tail)=Some j ->_=>
set(rest:=tail);change head with(YwU(strlit "t"));change g with(YarI(strlit "t"))end.
intros j;unfold YarN;destruct(YdJ _ _)as[price|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E ok W.
pose proof(YarK(strlit "t")rest price ltac:(reflexivity) (@Ye6 F _ env _ _ Q)s r t k M E ok W)as H.
eapply N.le_trans;[exact H|apply N.add_le_mono_l,N.mul_le_mono_l];unfold Yuv.
destruct(FLOOKUP _ _)as[[[w]| | ]|];try apply N.le_0_l;pose proof(w2n_lt w)as Lt;change(w2n w<18446744073709551616)in Lt;change(w2n w<=18446744073709551615);lia.
Qed.
Definition YarQ:=2109106183089924738311444891210203504175570656824480969523461.
Definition YarR:=YarL YarG|+ (strlit "modexp",YarQ).
Example checked_exp_cost:YarO(YaX(YarL YarG))=Some YarQ.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YarG YarO YarL YaX.
Lemma YarS {F}:@Yds F(YaX YarR).
Proof.
pose proof(@YarM F YarG YarH)as Env.
assert(D:FLOOKUP Yi(strlit "modexp")=Some(List.map(fun k=>(strlit k,One)) ["bp";"blen";"ep";"elen";"mp";"mlen";"out"],(Yh guestFn_modexp,One)))by(vm_compute;reflexivity).
exact(@YmM F _ _ _ _ _ _ Env D(@YarP F _ _ Env checked_exp_cost)).
Qed.
Definition YKN:=Yua YarR(strlit "pre_modexp").
Lemma YarT {F}:@Yds F(YaX YKN).
Proof. apply YI6,YarS. Qed.
End Qa5U.

Module Qvl.
Import Base.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa2j QT QN Qat QaE QJ QQ QcV QbS QU Qc9 QUJ.
Open Scope N_scope.
Import QkJ QEM QAQ Qa2u Qqt.
Definition YOW m name:=match FLOOKUP Yi name with
|Some(_, (body,_))=>match Ymv(YaX m)2 body with
|Some n=>m|+ (name,n)|None=>m end|None=>m end.
Lemma YarU {F} root(s:state 64 F)m name:
YiY root s(YaX m) ->YiY root s(YaX(YOW m name)).
Proof.
intro Env;unfold YOW;destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Ymv _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Y70 root s m name ps b sh j Env D(YWv root s _ 2 Env b j Q)).
Qed.
Definition inverse_table pre:=YCP|+ (strlit "fq12_inv",pre).
Definition check_table pre:=YOW(inverse_table pre)(strlit "bn254_pairing_check").
Definition YarV pre:=YOW(check_table pre)(strlit "pre_alt_bn128_pairing_check").
Import Qa5U.
Local Opaque YCP YKN YaX Yi Ymv.
Lemma YarW {F} root(s:state 64 F)inv:
Yb2 root s(Yh guestFn_fq12_inv)inv ->YiY root s(YaX(inverse_table inv)).
Proof.
intro Inv;apply(Y70 root s YCP(strlit "fq12_inv") [(strlit "d",One);(strlit "a",One)] (Yh guestFn_fq12_inv)One inv).
- intros f ps p rt j D Q;apply Yfi;exact(@YaX6 F f ps p rt j D Q).
- vm_compute;reflexivity.
- exact Inv.
Qed.
Lemma YarX {F} root(s:state 64 F)inv:
Yb2 root s(Yh guestFn_fq12_inv)inv ->YiY root s(YaX(YarV inv)).
Proof. intro Inv;unfold YarV,check_table;exact(YarU root s _(strlit "pre_alt_bn128_pairing_check") (YarU root s(inverse_table inv) (strlit "bn254_pairing_check") (YarW root s inv Inv))). Qed.

Definition YarY base imported name p:=match YaX imported name with
|Some n=>YdJ(YaX(base|+ (name,n)))p|None=>None end.
Lemma YarZ {F} root(s:state 64 F)base imported name args body rt p cap:
YiY root s(YaX base) ->YiY root s(YaX imported) ->
FLOOKUP Yi name=Some(args,(body,rt)) ->YarY base imported name p=Some cap ->
Yb2 root s p cap.
Proof.
intros Bas Prices D;unfold YarY;destruct(YaX imported name)as[j|]eqn:Q;[|discriminate].
intro Checked;pose proof(Y70 root s base name args body rt j Bas D(Prices name args body rt j D Q))as Env.
exact(YNN root s _ _ Env p cap(YSR p)Checked).
Qed.
Example pairing_declaration:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=
Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yara {F} root(s:state 64 F):YiY root s(YaX YKN).
Proof. intros f args p rt j D Q;apply Yfi;exact(@YarT F _ _ _ _ _ D Q). Qed.
Definition Yarb {F} root(s:state 64 F)inv cap
(Inv:Yb2 root s(Yh guestFn_fq12_inv)inv) :=
YarZ root s YKN(YarV inv) (strlit "pre_alt_bn128_pairing_check")
[] (Yh guestFn_pre_alt_bn128_pairing_check)One YNK cap
(Yara root s) (YarX root s inv Inv)pairing_declaration.

Abbreviation inverse_dispatch_quote inv:= (YarY YKN(YarV inv) (strlit "pre_alt_bn128_pairing_check")YNK).
Definition Yarc:=24199884344845902238829632352856609983107506262228795842481192904.
Definition Yard:=124199884344845902238829632352856609983107506262228795842481192904.
Example reflected_inverse_quotes:(inverse_dispatch_quote 0,inverse_dispatch_quote(10^65))=
(Some Yarc,Some Yard).
Proof. vm_compute;reflexivity. Qed.


Definition Yare {F} root(s:state 64 F)
(Inv:Yb2 root s(Yh guestFn_fq12_inv) (10^65)):=
Yarb root s _ _ Inv(f_equal snd reflected_inverse_quotes).
End Qvl.

Module Qja.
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

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl.
Definition Yarf:=List.map strlit["htab_item";"htab_del";"jdel";"jset";"set_account";"destroy_storage";"destroy_account";"u256_is_zero";"u256_add";"acct_is_empty";"modify_state_commit";"acct_copy";"create_ether";"mul64x64";"u256_mul"].
Definition Yarg:=fold_left YOW Yarf system_table.
Definition Yarh:=YaX Yarg.
Definition Yari:=counted_loop_extra Yarh 1.
Definition Yarj:=[strlit "incorporate_tx_into_block"].
Definition Yark f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some(0,[f])
else option_map Y10(Yarh f).
Definition Yarl:=Yan2 Yari Yark(Yh guestFn_process_withdrawals).
Definition Yarm:=91707334739996094044070975941090572139322628231525354636366121820823336204167638.
Example withdrawals_reflect:Yarl=Some(Yarm,Yarj).
Proof. vm_compute;reflexivity. Qed.
Import Qqt.
Local Opaque system_table.
Lemma Yarn {F}:@Yds F Yarh.
Proof.
unfold Yarh,Yarg;refine(Yahr YOW(fun m=>@Yds F(YaX m))Yarf _ Yarf system_table(fun b H=>H)Yanq).
intros m f Env _;unfold YOW;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Ymv _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YmM m f ps b sh j Env D(YaIb _ 2 Env b j Q)).
Qed.
Local Opaque Yarh.
Definition Yaro(inc:N)f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else Yarh f.
Theorem Yarp {F} root(start:state 64 F)inc:
Yb2 root start(Yh guestFn_incorporate_tx_into_block)inc ->
Yb2 root start(Yh guestFn_process_withdrawals) (Yarm+inc).
Proof.
intro Merge.
assert(Env:YiY root start(Yaro inc)).
{ intros f ps p sh n D;unfold Yaro;destruct(bool_decide _)eqn:F0.
- apply bool_decide_spec in F0;subst;intros[= <-];Yanx D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block(@nil(mlstring*shape))One Merge.
- intros Q;apply Yfi;exact(Yarn _ _ _ _ _ D Q). }
assert(Q:YTy(fun _:mlstring=>inc)Yarl(normal_quote_using Yari(Yaro inc) (Yh guestFn_process_withdrawals))).
{ apply Yan3;intro f;unfold Yark,Yaro;destruct(bool_decide _);[|apply YamD].
intros c[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
specialize(Q _ withdrawals_reflect);change(normal_quote_using Yari(Yaro inc) (Yh guestFn_process_withdrawals)=Some(Yarm+(inc+0)))in Q;rewrite N.add_0_r in Q.
refine(YNN root start Yari(Yaro inc)Env _ _ _ Q).
unfold Yh;cbn[guestFn_process_withdrawals body loop_obligations];repeat apply conj;try exact I.
intros v P;unfold Yari in P;cbn[counted_loop_extra]in P.
match type of P with context[normal_quote_using ?e ?env ?p]=>destruct(normal_quote_using e env p)eqn:Row;[|discriminate]end.
exact(YaIa _ _ _ _ P(YaIb _ 0 Yarn _ _ Row)).
Qed.
End Qja.

Module Qw9.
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

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QHD Qqt.
Definition access_leaf_table:=YamO|+ (strlit "htab_find_leaf",167189148973).
Definition access_helpers:=List.map strlit["htab_item";"htab_has"].
Definition Yarq:=fold_left Yua access_helpers access_leaf_table.
Definition access_check:=Yh guestFn_validate_block_access_list_gas_limit.
Definition Yarr:=Ymv(YaX Yarq)2 access_check.
Definition Yars:=1792744387588633399111040715717100026696692364388999.
Lemma Yart:Yarr=Some Yars.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YamO.
Lemma Yaru {F}:@Yds F(YaX Yarq).
Proof.
apply(Yahr Yua(fun m=>@Yds F(YaX m))access_helpers
(fun a b H _=>YI6 a b H)access_helpers access_leaf_table(fun b H=>H)).
apply(YmM YamO(strlit "htab_find_leaf") [(strlit "t",One);(strlit "key",One)]
(Yh guestFn_htab_find_leaf)One 167189148973);[apply YamP|vm_compute;reflexivity|].
apply(@YaJy F _(2+YA9));[vm_compute;reflexivity|exact YaYK].
Qed.
Theorem Yarv {F}:@Ycm F YI access_check Yars.
Proof. exact(YaIb _ 2 Yaru _ _ Yart). Qed.
End Qw9.

Module Qmx.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9.
Definition Yarw message merge access_list state_root(f:mlstring):=
if bool_decide(f=strlit "process_unchecked_system_transaction")then Yanu message merge
else if bool_decide(f=strlit "process_withdrawals")then Yarm+merge
else if bool_decide(f=strlit "process_general_purpose_requests")then Yanw message merge
else if bool_decide(f=strlit "build_block_access_list_rlp")then access_list
else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then Yars
else state_root.
End Qmx.

Module QvA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU Q2U Qeg.
Open Scope N_scope.

Import QdY QaP.
Lemma Yarx {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Zero;[discriminate E|].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;
apply N.eqb_neq in Zero;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Fixpoint framed_stride key(p:prog 64) :option N:=
match p with
|Seq a b=>match framed_stride key a,framed_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end
|If _ a b=>match framed_stride key a,framed_stride key b with
|Some x,Some y=>if x=?y then Some x else None|_,_=>None end
|Dec name _ _ q|DecCall name _ _ _ q=>if decide(key=name)then None else framed_stride key q
|Call(Some(Some(Local,name),None))_ _=>if decide(key=name)then None else Some 0
|Call(Some(None,None))_ _=>Some 0
|Call _ _ _=>None
|While _ b=>if QaP.framed key b then Some 0 else None
|_=>counter_effect key p end.
Lemma Yary {F} key p d:framed_stride key p=Some d ->
@acts F key p(fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve[apply Ya5A;exact C].
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5C;auto.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|]eqn:A,
(framed_stride key p2)as[k|]eqn:B;try discriminate C;injection C as<-.
set(f:=fun w:word 64=>(w+n2w n)%w);set(g:=fun w:word 64=>(w+n2w k)%w).
replace(fun w:word 64=>(w+n2w(n+k))%w)with(fun w=>g(f w))by
(apply functional_extensionality;intro w;unfold f,g;rewrite<- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply Ya5D;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|],(framed_stride key p2)as[k|];try discriminate C.
destruct(N.eqb_spec n k)as[<-|];[|discriminate C];injection C as<-;apply Ya5E;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(QaP.framed key p)eqn:B;[|discriminate];injection C as<-.
intros s w W;rewrite(proj1 WORD_ADD_0);destruct(evaluate(While e p,s))as[[r|]t]eqn:E;[destruct r|];try exact I.
+exact(Yarx _ _ s t E).
+change(Ya t key w);unfold Ya;rewrite(Ya7R _ e _(Ybk key p B)s t None E I);exact W.
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+cbn[framed_stride]in C;destruct(decide(key=name));[discriminate C|].
injection C as<-. intros st w W;rewrite(proj1 WORD_ADD_0);exact(Ya5S _ _ _ _ n st w W).
+apply Ya5A;exact C.
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5T;auto.
Qed.
End QvA.

Module QTQ.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qc2 QU Qdl QdY QtG Qa0I Qa0t QbW QQ QbS QaE Qat Qnn.
Open Scope N_scope.

Import QJ QkJ QvA.
Definition Yarz(g:exp 64)body b:=
let price key limit:=if limit<? dimword 64 then match framed_stride key body with
|Some 1=>Some((YI(While g body)+b)*limit) |_=>None end else None in
match g with Cmp Lower(Var Local key)rhs=>price key(Ya1p rhs)
|Cmp Less(Var Local key)rhs=>price key(Y6a rhs) |_=>None end.
Fixpoint framed_extra callee depth g b:option N:=match depth with O=>YaED YI g b
|S d=>match normal_quote_using(framed_extra callee d)callee b with
|Some n=>Yarz g b n|None=>None end end.
Definition Yas0 callee depth:=normal_quote_using(framed_extra callee depth)callee.
Lemma Yas1 {F} (valid:prog 64 ->state 64 F ->Prop)project key guard body limit price
(step:forall s q u,mapped s ->valid(While guard body)s ->child_run(While guard body)s q u ->valid q u)
(next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,mapped s ->valid(While guard body)s ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->
exists w,Ya s key w/\ project w<limit)
(stride:framed_stride key body=Some 1)
(cost:YDx valid body price) :
let p:=While guard body in YDx valid p(YI p+(YI p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-Yuv project st key).
eapply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(Ynt YI guard body(fun st j=>valid p st/\ mapped st/\ j=rank st)price);
[|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w&word&lt).
pose proof(Yary _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(Yv9 _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YQ _ _ _ _ run Map)|rewrite(Yv9 _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma Yas2 {F} (valid:prog 64 ->state 64 F ->Prop)g body b extra
(step:forall s q u,mapped s ->valid(While g body)s ->child_run(While g body)s q u ->valid q u) :
Yarz g body b=Some extra ->YDx valid body b ->
YDx valid(While g body) (YI(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[Yarz]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];
destruct(framed_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(Yas1 valid w2n);[exact step| | |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1q _ _ _ U);lia].
- eapply(Yas1 valid Ye5);[exact step| | |exact S|exact B].
+intros;apply(YQ7 _ 1(Y6a g2));lia.
+intros;eapply Ya0S;eassumption.
Qed.

Lemma Yas3 {F} root(start:state 64 F)callee d:
YiY root start callee ->forall p n,Yas0 callee d p=Some n ->Yb2 root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YNN;[exact env|apply YSR].
- intros p n;apply YWx;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[framed_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yas2(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QTQ.

Module Qa5V.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qc2 QU Qdl QdY QtG Qa0I Qa0t QbW QQ QbS QaE Qat Qnn.
Open Scope N_scope.

Import QJ QkJ QvA QTQ.
Import mlstring.
Definition Yas4:=mlstring->exp 64->option N.
Definition Yas5(limits:Yas4) (g:exp 64) (body:prog 64)b:=
match g with Cmp Less(Var Local key)upper=>
match limits key upper,framed_stride key body with
|Some cap,Some 1=>if cap<? dimword 64 then Some((YI(While g body)+b)*cap)else None
|_,_=>None end|_=>None end.
Fixpoint capped_extra limits callee depth g b:option N:=match depth with O=>None
|S d=>match normal_quote_using(capped_extra limits callee d)callee b with
|Some n=>Yas5 limits g b n|None=>None end end.


Definition Yas6 {F} root(start:state 64 F) (limits:Yas4) (g:exp 64) (body:prog 64):=
forall key upper cap,g=Cmp Less(Var Local key)upper ->limits key upper=Some cap ->
forall s v,mapped s ->reached root start(While g body)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->
exists w,Ya s key w/\ w2n w<cap.
Fixpoint counter_ranges {F} root(start:state 64 F)limits(p:prog 64):Prop:=match p with
|While g b=>Yas6 root start limits g b/\counter_ranges root start limits b
|Seq a b|If _ a b=>counter_ranges root start limits a/\counter_ranges root start limits b
|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>counter_ranges root start limits b
|_=>True end.
End Qa5V.

Module QRQ.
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

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM.
Definition root_helpers:=List.map strlit["htab_copy";"ws_storage_root_of";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"encode_account";"cache_get_root"].
Definition Yas7:=fold_left YOW root_helpers Yarg.
Definition Yas8 f:=match YaX Yas7 f with Some n=>Some n|None=>YaX YamO f end.
Definition account_quote:=YdJ Yas8(Yh guestFn_encode_account).
Definition root_lookup f:=if bool_decide(f=strlit "encode_account")then account_quote else Yas8 f.
Definition Yas9(u d w:N)f:=
if bool_decide(f=strlit "mpt_set")then Some u else
if bool_decide(f=strlit "mpt_root")then Some d else
if bool_decide(f=strlit "mpt_from_witness")then Some w else root_lookup f.
Import QTQ Qa5V.










Import Qqt.
Local Opaque Yarg YamO.
Lemma YasA {F}:@Yds F(YaX Yas7).
Proof.
unfold Yas7;refine(Yahr YOW(fun m=>@Yds F(YaX m))root_helpers _ root_helpers Yarg(fun b H=>H)Yarn).
intros m f Env _;unfold YOW;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Ymv _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YmM m f ps b sh j Env D(YaIb _ 2 Env b j Q)).
Qed.
Lemma YasB {F}:@Yds F Yas8.
Proof.
intros f ps p sh n D;unfold Yas8;destruct(YaX Yas7 f)eqn:H;[intros[= <-];exact(YasA _ _ _ _ _ D H)|exact(YamP _ _ _ _ _ D)].
Qed.
Local Opaque Yas8.
Lemma YasC {F}:@Yds F root_lookup.
Proof.
intros f ps p sh n D;unfold root_lookup;destruct(bool_decide _)eqn:E;[|exact(YasB _ _ _ _ _ D)].
apply bool_decide_spec in E;subst;intro Q;assert(Work:@Ycm F YI(Yh guestFn_encode_account)n)by(exact(Ye6 Yas8 YasB _ n Q)).
Yanx D "encode_account" guestFn_encode_account[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);(strlit "code_hash",One);(strlit "out",One)]One Work.
Qed.
Local Opaque root_lookup.
End QRQ.
