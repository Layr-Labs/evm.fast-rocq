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
Module Qlx.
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
Import Qbe QT QU Qap QN Qam Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qay Qa7 Qum Qd1 QkZ QbM.
Import QcL Qab QbC QaZ.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import Qcm QBT.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Lemma Yapg {F} (s t:state 64 F)rv j:eval s(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)) ->evaluate(Yh guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->source_work YA(Yh guestFn_frame_epilogue)s=Some j ->Yj t=Yj s/\ j=11.
Proof.
intros Err E W.
cbv[Yh guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YaaS p _ _ _ _ _(fun a b v H=>YiM p eq_refl a b _ H)E W)as(mid&g&h&Choose&G&End&H& ->)end.
lazymatch type of Choose with evaluate(If ?test _ _,_)=_=>assert(Off:eval s test=Some(ValWord(n2w 0)))by(change(eval s(Cmp NotEqual(Ybc(strlit "ev")160) (Const(n2w 0)))=Some(ValWord(n2w 0)));cbn[eval]in*;rewrite Err;reflexivity)end.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite Off in Choose.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Choose.
rewrite evaluate_eqn in Choose;injection Choose as<-.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _<-.
rewrite YaO in G,H;cbn[work_layer]in G;rewrite Off in G;injection G as<-;injection H as<-;split;reflexivity.
Qed.
Definition YoO:prog 64:=match Ybo with If _(Seq _(Seq _(If _ p _)))_=>p|_=>panLang.Skip end.
Example root_finish_quote:YaEB YA 0 YoO=Some 14.
Proof. vm_compute;reflexivity. Qed.
Lemma Yaph {F} g a b(s t:state 64 F)k:eval s g=Some(ValWord(n2w 1)) ->evaluate(If g a b,s)=(None,t) ->source_work YA(If g a b)s=Some k ->exists j,evaluate(a,s)=(None,t) /\ source_work YA a s=Some j/\ k=1+operand_steps g+j.
Proof.
intros G E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E,W;rewrite<-YaO in W.
destruct(Yaz YA a s)as(j&J);rewrite J in W;injection W as<-;exists j;auto.
Qed.
Lemma Yapi {F} (s t:state 64 F)k:code s=Yi ->Ya s(strlit "done")(n2w 1) ->eval s(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)) ->eval s(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->evaluate(Ybo,s)=(None,t) ->source_work YA Ybo s=Some k ->k<=40/\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Err Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(Yaph _ _ _ _ _ _ On E W)as(j&Selected&J&K).
destruct(YMn _ _ _ _ _ Selected J)as(u&a&b&Skip&A&Remaining&B& ->).
rewrite evaluate_eqn in Skip;injection Skip as<-;rewrite YaO in A;injection A as<-.
destruct(YMn _ _ _ _ _ Remaining B)as(z&c&d&Epi&Cost&Branch&U& ->).
destruct(YCb _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&fin&g&Args&L&Run&G& -> & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(Yapg(set_locals ls(dec_clock s))fin rv g Err Run G)as(Data& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(R:eval start(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yj fin) (Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Ybc(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in*;rewrite R;reflexivity).
destruct(Yaph _ _ _ _ _ _ Ctl Branch U)as(h&Finish&H& ->).
assert(Cz:code start=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YMb YA 0 YoO 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+11)+(7+h))))in K;lia.
- destruct(Ya5 _ _ _ _ Finish)as(x&_&More);destruct(Ya5 _ _ _ _ More)as(y&_&Put).
destruct(Yc5 _ _ _ _ Put)as(v& [= <-] & ->);apply YaS.
Qed.
Lemma Yapj {F} (s t:state 64 F)k:code s=Yi ->eval s(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)) ->eval s(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->YbS s t k ->4+k<=75.
Proof.
intros C Err Root(mid&u&j&_&D&Same&Run&J&End&Which).
assert(Cm:code mid=Yi)by(change(code(Yj mid)=Yi);rewrite Same;exact C).
assert(Em:eval mid(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)))by(change(eval(Yj mid) (Ybc(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Same;exact Err).
assert(Rm:eval mid(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by(change(eval(Yj mid) (Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(Yapi mid u j Cm D Em Rm Run J);lia.
Qed.
End Qlx.
Module QnT.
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
Import Qbe QT QU Qap QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
Import Qab QaZ.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import Qa8.
Import ProtectedGlobal Qy2 QKp Qbx QQ.
Definition journal_key:=strlit "journal_n".
Definition journal_guard:=Cmp Lower(Var Local(strlit "snap")) (Var Global journal_key):exp 64.
Definition journal_body:=match Yh guestFn_state_restore with Seq(While _ p)_=>p|_=>panLang.Skip end.
Definition journal_tail:=match journal_body with Seq _ p=>p|_=>panLang.Skip end.
Definition Yapk f:=if bool_decide(f=strlit "htab_del")then YaYF else YaI access_leaf_table f.
Import QaN.
Definition Yapl:=695403911365791095273.
Lemma Yapm: (globals_check journal_key(routine_keeps_global journal_key 16)journal_tail,Yda Yapk journal_body) =(true,Some Yapl).
Proof. vm_compute;reflexivity. Qed.
Lemma journal_env {F}:@Ydq F Yapk.
Proof.
intros f args p sh n Fn Q;unfold Yapk in Q;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;apply(YaYH _ _ _ _ _ Fn);exact Q.
- exact(Yahb _ _ _ _ _ Fn Q).
Qed.
Definition Yx0 {F} (s:state 64 F):=match FLOOKUP(locals s)(strlit "snap"),FLOOKUP(globals s)journal_key with|Some(Val(panSem.Word snap)),Some(Val(panSem.Word n))=>w2n n-w2n snap|_,_=>0 end.
Lemma Yapn {F} (s:state 64 F)v:eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->exists snap n,Ya s(strlit "snap")snap/\ FLOOKUP(globals s)journal_key=Some(ValWord n) /\ w2n snap<w2n n.
Proof.
cbn[journal_guard eval];destruct(FLOOKUP(locals s)_)as[[[snap]| | ]|]eqn:S,(FLOOKUP(globals s)_)as[[[n]| | ]|]eqn:N;try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(N.ltb_spec(w2n snap) (w2n n));intros[= <-]NZ;[|contradiction].
exists snap,n;split;[exact S|auto].
Qed.
Lemma Yapo {F} (s u:state 64 F)v:mapped s ->eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->evaluate(journal_body,s)=(None,u) ->Yx0 u<Yx0 s.
Proof.
intros M Guard Nz Run;destruct(Yapn _ _ Guard Nz)as(snap&n&S&N&Less).
destruct(Ya5 _ _ _ _ Run)as(mid&Dec&Restore).
assert(Post:FLOOKUP(globals mid)journal_key=Some(ValWord(n-n2w 1)%w)).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;try discriminate Dec;injection Dec as<-.
unfold journal_key;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(globals_check_sound journal_key _(@Yuj F journal_key 16)journal_tail(f_equal fst Yapm)mid u _(eq_trans(evaluate_code_invariant _ _ _ _ Dec)(proj1 M))Restore)as Keep.
pose proof(Ybg(strlit "snap")journal_body eq_refl s u None Run I)as L.
unfold Yx0;unfold Ya in S;rewrite Keep,L,S,Post,N.
change(w2n(n-n2w 1)%w-w2n snap<w2n n-w2n snap).
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia).
change(w2n n-1-w2n snap<w2n n-w2n snap);lia.
Qed.
Definition YAu:prog 64:=While journal_guard journal_body.
Definition Yapp n:=7+(4+Yapl)*n.
Local Opaque access_leaf_table YaI Yapk Yapl Yda.
End QnT.
Module Qa5B.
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
Import Qbe QT Qap QaC QN QQ Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qay Qa7 Qum QbM.
Import QcL Qab QaZ.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import Qa8.
Import ProtectedGlobal Qbn QQ.
Import QnT Qfj.
Import SourceSemantics Parameters.
Definition Yapq:=strlit "journal".
Definition Yapr(base n:word 64):word 64:=(base+(n-n2w 1)*n2w 32)%w.
Lemma Yaps {F} (s t:state 64 F)n:mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(journal_body,s)=(None,t) ->exists base,FLOOKUP(globals s)Yapq=Some(ValWord base) /\ FLOOKUP(globals t)Yapq=Some(ValWord base) /\ FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w) /\ ordinaryDomain(Yapr base n).
Proof.
intros M N Run;destruct(Ya5 _ _ _ _ Run)as(mid&Dec&Tail).
assert(Mid:mid=set_global journal_key(ValWord(n-n2w 1)%w)s).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-;reflexivity|discriminate Dec]. }
subst mid;set(st:=set_global journal_key(ValWord(n-n2w 1)%w)s)in*.
assert(Cn:FLOOKUP(globals st)journal_key=Some(ValWord(n-n2w 1)%w))by(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:FLOOKUP(globals st)Yapq=FLOOKUP(globals s)Yapq)by(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yd3 _ _ _ _ _ _ Tail)as(v&u&Read&Body&Last).
assert(Addr:exists base,FLOOKUP(globals s)Yapq=Some(ValWord base) /\ v=ValWord(Yapr base n)).
{ cbn[eval extra.OPT_MMAP]in Read;unfold Yapq in Cb;unfold journal_key in Cn;rewrite Cb,Cn in Read.
destruct(FLOOKUP(globals s)(strlit "journal"))as[[[base]| | ]|]eqn:R;try discriminate Read.
change(Some(ValWord(base+((n-n2w 1)*n2w 32+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
exists base;split;[exact R|reflexivity]. }
destruct Addr as(base&Base& ->).
destruct(Yd3 _ _ _ _ _ _ Body)as(cell&z&V&_).
assert(D:memaddrs st(Yapr base n)).
{ cbn[eval]in V;rewrite(YaS st(strlit "r") (Yapr base n))in V.
cbn[ValWord mem_load mem_load_f]in V;destruct(classical_dec _)as[Ok|Bad];try discriminate V;exact Ok. }
assert(Check:globals_check Yapq(routine_keeps_global Yapq 16)journal_tail=true)by(vm_compute;reflexivity).
pose proof(globals_check_sound Yapq _(@Yuj F Yapq 16)_ Check st t _(proj1 M)Tail)as B.
pose proof(globals_check_sound journal_key _(@Yuj F journal_key 16)_(f_equal fst Yapm)st t _(proj1 M)Tail)as K.
exists base;split;[exact Base|split;[rewrite B,Cb;exact Base|split;[rewrite K;exact Cn|]]].
change(memaddrs s(Yapr base n))in D;rewrite(proj2 M)in D;exact D.
Qed.
Definition Yapt(p:word 64):=let x:=w2n p in if(sourceBase<=?x) && (x+8<=?heapEnd)then 2+(x-sourceBase)/32 else 1.
Definition Yapu {F} (s:state 64 F):=match FLOOKUP(globals s)Yapq,FLOOKUP(globals s)journal_key with|Some(Val(panSem.Word base)),Some(Val(panSem.Word n))=>Yapt(Yapr base n) |_,_=>1 end.
Lemma Yapv base n:ordinaryDomain(Yapr base n) ->Yapt(Yapr base(n-n2w 1)%w)<Yapt(Yapr base n).
Proof.
intro D;pose proof(YDy _ D)as(Lo&Hi).
assert(Next:Yapr base(n-n2w 1)%w=(Yapr base n-n2w 32)%w)by(unfold Yapr;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
assert(Above:32<=w2n(Yapr base n))by(change(2701131776<=w2n(Yapr base n))in Lo;lia).
unfold Yapt;rewrite Next,word_sub_w2n by(apply WORD_LS;exact Above).
change(w2n(n2w 32:word 64))with 32.
rewrite(proj2(N.leb_le _ _)Lo),(proj2(N.leb_le _ _)Hi).
destruct(N.leb_spec sourceBase(w2n(Yapr base n)-32)),(N.leb_spec(w2n(Yapr base n)-32+8)heapEnd);cbn[andb];try lia.
Qed.
Lemma Yapw {F} (s:state 64 F):Yapu s<=972029937.
Proof.
unfold Yapu;destruct(FLOOKUP(globals s)Yapq)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold Yapt;destruct(N.leb_spec sourceBase(w2n(Yapr base n))),(N.leb_spec(w2n(Yapr base n)+8)heapEnd);cbn[andb];try lia.
change(2701131776<=w2n(Yapr base n))in H;change(w2n(Yapr base n)+8<=33806089704)in H0;unfold sourceBase;lia.
Qed.
Lemma Yapx {F} (s t:state 64 F)v:mapped s ->eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->evaluate(journal_body,s)=(None,t) ->Yapu t<Yapu s.
Proof.
intros M Guard Nz Run;destruct(Yapn _ _ Guard Nz)as(_&n&_&N&_).
destruct(Yaps s t n M N Run)as(base&B&B' &N' &Cell).
unfold Yapu;rewrite B,B',N,N';apply Yapv,Cell.
Qed.
Lemma Yapy {F} (s:state 64 F):0<Yapu s.
Proof.
unfold Yapu;destruct(FLOOKUP(globals s)Yapq)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold Yapt;destruct(_&&_)%bool;lia.
Qed.
Local Opaque Yapl Yapk Yda.
Lemma Yapz {F} (s t:state 64 F)r k:mapped s ->evaluate(YAu,s)=(r,t) ->r<>Some TimeOut ->source_work YA YAu s=Some k ->k<=4+(4+Yapl)*Yapu s.
Proof.
intros M E Good W;refine(Yos YA journal_guard journal_body(fun st n=>mapped st/\ n=Yapu st)Yapl _(Yapu s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros j J;exact(YdY _ journal_env _ _(f_equal snd Yapm) (dec_clock st)res u j Map Run Nt J).
- destruct res as[res|];[destruct res|];try exact(Yapy st).
+exfalso;exact(YiM journal_body eq_refl(dec_clock st)u _ Run).
+exists(Yapu u);split;[exact(Yapx(dec_clock st)u v Map Guard Nz Run)|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
Qed.
Definition Yaq0:=Yapp 972029937.
Lemma Yaq1 {F}:@Yb1 F YA(Yh guestFn_state_restore)Yaq0.
Proof.
intros s r t k M E Good W;change(evaluate(Seq YAu(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YA(Seq YAu(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaO in W;cbn[work_layer]in W;destruct(evaluate(YAu,s))as[[res|]u]eqn:Loop in E,W.
all:pose proof(N.mul_le_mono_l _ _(4+Yapl) (Yapw s))as Cap.
- injection E as<- <-;rewrite<-YaO in W;destruct(Yaz YA YAu s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Yapz _ _ _ _ M Loop Good J);change(1+j<=7+(4+Yapl)*972029937);lia.
- rewrite<-YaO in W;destruct(Yaz YA YAu s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Yapz _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+Yapl)*972029937);lia.
Qed.
End Qa5B.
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
Import Qbe QT Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
Import Qab.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import Qa8.
Import ProtectedGlobal Qy2 Qbx.
Import Qa5B Qk7.
Definition Yaq2:=List.map strlit[
"refill_frame_state_gas";"frame_halt";"charge_state_gas";"jset";"acct_copy";
"set_account";"htab_item";"htab_del";"jdel";"destroy_storage";
"destroy_account";"modify_state_commit";"set_code";"create_finish";"incorporate_child_on_error";
"min";"credit_state_gas_refund";"set_retdata";"lst_push";"log_append";
"htab_union_into";"incorporate_child_on_success";"address_to_u256";"frame_mem_release";"frame_exception";
"frame_epilogue"].
Definition Yaq3:=access_leaf_table|+ (strlit "state_restore",Yaq0).
Definition Yaq4:=List.fold_left YvT Yaq2 Yaq3.
Definition Yaq5 repair:=Yaq4|+ (strlit "rollback_child_access",repair).
Definition Yaq6 repair:=Yda(YaI(Yaq5 repair)) (Yh guestFn_finish_child).
Import QeG.
Local Opaque access_leaf_table YaI Yaq0 YvT Yda.
Local Opaque Yaq4.
End Qa5C.
Module Qpq.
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
Import Qbe QT Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
Import Qab.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import Qa8.
Import ProtectedGlobal Qbx.
Import Qa5C QJ QeG.
Local Opaque Yaq4 Yda Yi Yh.
Lemma YXE {F} root(start:state 64 F)m f ps p sh n:Yhi root start(YaI m) ->FLOOKUP Yi f=Some(ps,(p,sh)) ->YbZ root start p n ->Yhi root start(YaI(m|+ (f,n))).
Proof.
intros Env Fn Budget name args body ret price D Q;unfold YaI in Q;rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[->|Dif];[rewrite Fn in D;injection D as _<- _;injection Q as<-;exact Budget|exact(Env _ _ _ _ _ D Q)].
Qed.
Local Opaque YaI.
End Qpq.
Module QYa.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QT QN Qbx Qa8 Qa5A QJ Qpq Q7i.
Open Scope N_scope.
Import panLang.
Definition Yaq7 base first p second q n:=let m:=base|+ (first,n)in match Yda(YaI m)p with|Some j=>Yda(YaI(m|+ (second,j)))q|None=>None end.
Lemma Yaq8 {F} root(s:state 64 F)base pre_name params body ret name ps p rt q n cap:Yhi root s(YaI base) ->FLOOKUP Yi pre_name=Some(params,(body,ret)) ->YbZ root s body n ->FLOOKUP Yi name=Some(ps,(p,rt)) ->Yaq7 base pre_name p name q n=Some cap ->YbZ root s q cap.
Proof.
intros Base D Paid L;unfold Yaq7;set(m:=base|+ (pre_name,n)).
assert(M:Yhi root s(YaI m))by exact(YXE root s base pre_name params body ret n Base D Paid).
destruct(Yda(YaI m)p)as[j|]eqn:P;[|discriminate].
intro Q;pose proof(YMu root s _ _ M p j(YSG p)P)as Pj.
pose proof(YXE root s m name ps p rt j M L Pj)as Env.
exact(YMu root s _ _ Env q cap(YSG q)Q).
Qed.
Abbreviation entry_quote:= (Yaq7 YahU(strlit "run_precompile") (Yh guestFn_frame_prologue) (strlit "frame_prologue") (Yh guestFn_frame_start)).
Example startup_lookups:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yh guestFn_run_precompile,One)) /\ FLOOKUP Yi(strlit "frame_prologue")=Some([],(Yh guestFn_frame_prologue,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma Yaq9 {F} root(s:state 64 F):Yhi root s(YaI YahU).
Proof. intros f ps p sh price Fn Price;apply Ydr;exact(@YahV F _ _ _ _ _ Fn Price). Qed.
Definition YaqA {F} root(s:state 64 F)pre cap(paid:YbZ root s(Yh guestFn_run_precompile)pre):entry_quote pre=Some cap ->YbZ root s(Yh guestFn_frame_start)cap:=Yaq8 root s YahU(strlit "run_precompile") [(strlit "idx",One)] (Yh guestFn_run_precompile)One(strlit "frame_prologue") [] (Yh guestFn_frame_prologue)One(Yh guestFn_frame_start)pre cap(Yaq9 root s) (proj1 startup_lookups)paid(proj2 startup_lookups).
Local Opaque Yaq7 Yi YahU Yh.
End QYa.
Module Quq.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QbA QU QcQ Qdo Qa0s Qbn QQ Qa8 Qao.
Open Scope N_scope.
Import QJ Qe4.
Lemma YaqB {F} (valid:prog 64 ->state 64 F ->Prop)project key guard body limit price(step:forall s q u,mapped s ->valid(While guard body)s ->child_run(While guard body)s q u ->valid q u) (next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1) (taken:forall(s:state 64 F)v,mapped s ->valid(While guard body)s ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ project w<limit) (stride:nested_stride key body=Some 1) (cost:YDP valid body price) :let p:=While guard body in YDP valid p(YA p+(YA p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-YvP project st key).
eapply N.le_trans with(m:=YA p+(YA p+price)*rank s);[|unfold rank;nia].
eapply(Yos YA guard body(fun st j=>valid p st/\ mapped st/\ j=rank st)price); [|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w&word&lt).
pose proof(YhI _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(YxL _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YI _ _ _ _ run Map)|rewrite(YxL _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma YaqC {F} (valid:prog 64 ->state 64 F ->Prop)g body b extra(step:forall s q u,mapped s ->valid(While g body)s ->child_run(While g body)s q u ->valid q u) :YaE4 YA g body b=Some extra ->YDP valid body b ->YDP valid(While g body) (YA(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[YaE4]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(YaqB valid w2n);[exact step| | |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1s _ _ _ U);lia].
- eapply(YaqB valid YeS);[exact step| | |exact S|exact B].
+intros;apply(YO9 _ 1(Ya0S g2));lia.
+intros;eapply Ya0T;eassumption.
Qed.
Lemma YWd {F} root(start:state 64 F)callee d:Yhi root start callee ->forall p n,Ym4 callee d p=Some n ->YbZ root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YMu;[exact env|apply YSG].
- intros p n;apply YUL;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(YaqC(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Quq.
Module Qa5D.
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
Import QN Qa8 QbA Qbn Qao QT.
Open Scope N_scope.
Import asm.
Import Qa1M Qa1O.
Definition YaqD:=normal_quote_using(division_loop_extra 2)YaIm(Yh guestFn_bn_divmnu).
Lemma YaqE {F}:@loop_obligations(division_loop_extra 2)F(Yh guestFn_bn_divmnu).
Proof. cbv[Yh guestFn_bn_divmnu body];division_obligations. Qed.
Theorem YaqF {F} n:YaqD=Some n -> @Yb1 F YA(Yh guestFn_bn_divmnu)n.
Proof. apply YCj;[apply YaIn|apply YaqE]. Qed.
Definition YaqG:=43556142965880123370332700395151978135777.
Example checked_bn_division:YaqD=Some YaqG.
Proof. vm_compute;reflexivity. Qed.
Import Qpk Qbx.
Definition YaqH(m:YoP):=m|+ (strlit "bn_divmnu",YaqG).
Lemma YaqI {F} m:@Ydq F(YaI m) -> @Ydq F(YaI(YaqH m)).
Proof.
intro Env;assert(D:FLOOKUP Yi(strlit "bn_divmnu")=Some(List.map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n";"un";"vn"],(Yh guestFn_bn_divmnu,One)))by(vm_compute;reflexivity).
exact(@YlX F m _ _ _ _ _ Env D(@YaqF F _ checked_bn_division)).
Qed.
End Qa5D.
Module Qa5E.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1a Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d Qa1e.
Local Opaque evaluate.
Import QfR QN Qa2o.
Local Opaque Yi evaluate.
Import QkO Qa2q Qa1x Qa1Z Qa1y.
Definition YaqJ {F} (s:state 64 F)k n:=exists a b c d e f,Yjg s k[a;b;c;d;e;f] /\ limbs_value[a;b;c;d;e;f]=n.
Definition limb_args k j:=[Var Local k;Var Local j]:list(exp 64).
Definition YaqK {F} fn(pred:N->N->v 64->Prop):=forall(s:state 64 F)k j a b args p ls sh ret t,code s=Yi ->YaqJ s k a ->YaqJ s j b ->extra.OPT_MMAP(eval s)(limb_args k j)=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->pred a b ret.
Lemma YaqL {F} fn p sh(pred:N->N->v 64->Prop):FLOOKUP Yi fn=Some([(strlit "a",YWt);(strlit "b",YWt)],(p,sh)) -> (forall(entry t:state 64 F)a b c d e f i j k l m n ret,Yjg entry(strlit "a") [a;b;c;d;e;f] ->Yjg entry(strlit "b") [i;j;k;l;m;n] ->evaluate(p,entry)=(Some(panSem.Return ret),t) ->pred(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;n])ret) -> @YaqK F fn pred.
Proof.
intros D spec s k j x y args q ls shape ret t Code(a&b&c&d&e&f&X& <-) (i&h&z&l&m&n&Y& <-)A L E.
unfold Yjg in X,Y;cbn[limb_args extra.OPT_MMAP eval]in A;rewrite X,Y in A;injection A as<-.
change(lookup_code(code s)fn[six a b c d e f;six i h z l m n]=Some(q,(ls,shape)))in L.
rewrite Code,(YaW9 _ _ _ a b c d e f i h z l m n D)in L;injection L as<- <- <-.
eapply spec;[| |exact E];unfold Yjg,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaqM {F}:@YaqK F(strlit "bls_fp_lt_raw") (fun a b v=>v=ValWord(YTR(a<?b))).
Proof.
eapply YaqL with(p:=Yh guestFn_bls_fp_lt_raw)(sh:=One);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E;rewrite(YaOg _ _ _ _ _ _ _ _ _ _ _ _ _ X Y)in E;now injection E.
Qed.
Lemma YaqN xs ys c rs k:subtraction_chain xs ys c rs k ->List.length rs=List.length xs.
Proof. intro C;induction C;cbn;congruence. Qed.
Lemma YaqO {F}:@YaqK F(strlit "bls_fp_sub_raw") (fun x y v=>y<=x ->exists a b c d e f k,v=packed[a;b;c;d;e;f;k] /\ limbs_value[a;b;c;d;e;f]=x-y).
Proof.
eapply YaqL with(p:=Yh guestFn_bls_fp_sub_raw)(sh:=YaW7);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E Order.
destruct(YaLe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y E)as(rs&carry&chain& ->).
destruct(YaLV _ _ _ _ chain Order)as[V _];pose proof(YaqN _ _ _ _ _ chain)as Len.
do 6(destruct rs as[|? rs];[discriminate Len|]);destruct rs;[|discriminate Len].
do 7 eexists;split;[reflexivity|exact V].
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
Import QT Qa1a Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d Qa25 Qa1e.
Local Opaque evaluate.
Import lemmas.
Import Qa20 Qa1x Qa25 Qa26 QkO QfR QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Definition r_key:=strlit "r".
Definition c_key:=strlit "c".
Definition YaqP:exp 64:=panLang.RStruct(List.map(fun w=>panLang.Const w)YaQ9).
Definition YaqQ:=[Var Local r_key;YaqP].
Lemma YaqR {F} (s:state 64 F)a b c d fn body shape args p ls sh:code s=Yi ->Yjg s r_key[a;b;c;d] ->FLOOKUP Yi fn=Some(YaOx,(body,shape)) ->extra.OPT_MMAP(eval s)YaqQ=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->let entry:=set_locals ls(dec_clock s)in p=body/\ Yjg entry(strlit "a") [a;b;c;d] /\ Yjg entry(strlit "b")YaQ9.
Proof.
intros Code R D A L entry;unfold Yjg in R;cbn[YaqQ extra.OPT_MMAP eval]in A;rewrite R in A;injection A as<-.
rewrite Code in L;change(lookup_code Yi fn[quad a b c d;quad(n2w 18446744073709551615) (n2w 4294967295) (n2w 0) (n2w 18446744069414584321)]=Some(p,(ls,sh)))in L.
rewrite(YaLz fn(strlit "a") (strlit "b")body shape _ _ _ _ _ _ _ _ ltac:(discriminate)D)in L.
injection L as<- <- <-;split;[reflexivity|];split;unfold entry,Yjg,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import asm.
Definition sa:=strlit "sa".
Definition YaqS:prog 64:=Seq(Assign Local r_key(panLang.RStruct[YTZ sa 0;YTZ sa 1;YTZ sa 2;YTZ sa 3])) (Assign Local c_key(Op Add[Var Local c_key;YTZ sa 4])).
Definition YaqT:=DecCall sa(Comb[One;One;One;One;One]) (strlit "u256_add_carry")YaqQ YaqS.
Lemma YaqU {F} (s t:state 64 F)w a b c d k:Yjg s sa[a;b;c;d;k] ->Ya s c_key w ->evaluate(YaqS,s)=(None,t) ->Yjg t r_key[a;b;c;d] /\ Ya t c_key(w+k)%w.
Proof.
intros A W E;unfold Yjg in A;unfold YaqS in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval extra.OPT_MMAP YTZ]in E;rewrite A in E;cbn in E.
destruct(is_valid_value _ _ _ _)eqn:V;[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP YTZ set_kvar set_var set_locals locals]in E;rewrite !FLOOKUP_UPDATE in E.
change(FLOOKUP(locals s)c_key=Some(ValWord w))in W.
rewrite W,A in E;cbn in E;match type of E with context[if ?z then _ else _]=>destruct z end;[|discriminate E].
injection E as<-;unfold Yjg,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|].
change(Some(ValWord(w+(k+n2w 0))%w)=Some(ValWord(w+k)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition debt(w:word 64):=if w2n w=?0 then 0 else radix-w2n w.
Lemma YaqV w k:0<w2n w ->w2n k<=1 ->debt(w+k)%w=debt w-w2n k.
Proof.
intros NZ C;unfold debt,word_add;rewrite w2n_n2w;change(dimword 64)with radix.
pose proof(w2n_lt w)as B;change(w2n w<radix)in B.
assert(L:(w2n w=?0)=false)by(apply N.eqb_neq;lia);rewrite L.
destruct(N.eq_dec(w2n w+w2n k)radix)as[Eq|Ne].
- rewrite Eq,N.Div0.mod_same;change(0=radix-w2n w-w2n k);lia.
- rewrite N.mod_small by lia;assert(P:(w2n w+w2n k=?0)=false)by(apply N.eqb_neq;lia);rewrite P;lia.
Qed.
Lemma YaqW {F} (s t:state 64 F)a b c d w:code s=Yi ->Yjg s r_key[a;b;c;d] ->Ya s c_key w ->0<w2n w ->evaluate(YaqT,s)=(None,t) ->exists i j k l w',Yjg t r_key[i;j;k;l] /\ Ya t c_key w' /\ 2*debt w'+YaQ5 YXD YaQA(limbs_value[i;j;k;l]) <2*debt w+YaQ5 YXD YaQA(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YTx _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
assert(D:FLOOKUP Yi(strlit "u256_add_carry")=Some(YaOx,(Yh guestFn_u256_add_carry,Comb[One;One;One;One;One])))by(vm_compute;reflexivity).
destruct(YaqR _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> &X&Y).
destruct(YaQE _ a b c d _ _ _ _ X Y)as(i&j&k&l&carry&Result&Small&Balance).
rewrite Run in Result;injection Result as ->.
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in*.
assert(V:Yjg entry sa[i;j;k;l;carry])by(unfold entry,Yjg;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(YaqU entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold Yjg;rewrite End,FLOOKUP_pan_res_var_thm;exact R'|].
split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;exact C'|].
rewrite(YaqV w carry NZ Small);destruct YaQB as(P&M&Half).
eapply YaQ7;try eassumption.
- exact(YaLT[a;b;c;d]).
- exact(YaLT[i;j;k;l]).
- unfold debt;destruct(N.eqb_spec(w2n w)0);[lia|];pose proof(w2n_lt w)as B;change(w2n w<radix)in B;lia.
- rewrite N.mul_comm;exact Balance.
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
Import QT Qa1a Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d Qa25.
Local Opaque evaluate.
Import lemmas.
Import Qa20 Qa1x Qa25 QkO QfR QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5F.
Import asm.
Definition ltp:=strlit "ltp".
Definition YaqX:prog 64:=Seq(panLang.Call(Some(Some(Local,r_key),None)) (strlit "u256_sub")YaqQ) (Assign Local c_key(Op Sub[Var Local c_key;Var Local ltp])).
Definition YaqY:=DecCall ltp One(strlit "u256_lt")YaqQ YaqX.
Lemma YaqZ {F} (s t:state 64 F)a b c d w:code s=Yi ->Yjg s r_key[a;b;c;d] ->Ya s c_key w ->0<w2n w ->evaluate(YaqY,s)=(None,t) ->exists i j k l w',Yjg t r_key[i;j;k;l] /\ Ya t c_key w' /\ 2*w2n w'+YaQ6 YaQA(limbs_value[i;j;k;l]) <2*w2n w+YaQ6 YaQA(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YTx _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
assert(D:FLOOKUP Yi(strlit "u256_lt")=Some(YaOx,(Yh guestFn_u256_lt,One)))by(vm_compute;reflexivity).
destruct(YaqR _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> &X&Y).
rewrite(YaOf _ _ _ _ _ _ _ _ _ X Y)in Run;injection Run as<- <-.
set(flag:=YTR(limbs_value[a;b;c;d]<?YaQA)).
change(evaluate(YaqX,set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))) )=(None,v))in Tail.
set(entry:=set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))))in*.
unfold YaqX in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
destruct(YaMP _ _ _ _ _ Sub)as(args' &p' &ls' &sh' &res&last&A' &L' &Body&Loc).
assert(R':Yjg entry r_key[a;b;c;d])by(unfold entry,Yjg;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Ds:FLOOKUP Yi(strlit "u256_sub")=Some(YaOx,(Yh guestFn_u256_sub,YhN)))by(vm_compute;reflexivity).
destruct(YaqR entry _ _ _ _ _ _ _ _ _ _ _ Code R' Ds A' L')as(-> &X' &Y').
destruct(YaQC _ _ _ _ _ _ _ _ X' Y' Body NZ)as(rs&Out&Lower).
destruct(YaMK _ _ _ Body)as(i&j&k&l& ->).
assert(rs=[i;j;k;l])as ->by(apply YaOz;symmetry;exact Out).
assert(W:Ya mid c_key w)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact C).
assert(B:Ya mid ltp flag)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail;unfold Ya in B,W;rewrite W,B in Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as<-;exists i,j,k,l,(w-flag)%w;split.
- unfold Yjg;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Bnd:w2n flag<=w2n w)by(unfold flag,YTR;destruct(_<? _);change(1<=w2n w) ||change(0<=w2n w);lia).
rewrite word_sub_w2n by(apply WORD_LS;exact Bnd).
unfold flag,YTR;destruct(limbs_value[a;b;c;d]<?YaQA)eqn:Test;cbn zeta in Lower;rewrite Test in Lower;exact Lower.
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
Import QT Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d Qa1e.
Local Opaque evaluate.
Import lemmas.
Import Qa1x QkO QfR QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5F.
Import asm.
Import Qa5G.
Lemma Yaqa {F} (s t:state 64 F)w:evaluate(Yh guestFn_u256_add_carry,s)=(Some(panSem.Return w),t) ->exists a b c d k,w=packed[a;b;c;d;k].
Proof.
intro E;pose proof(YaLW(Yh guestFn_u256_add_carry)eq_refl s t w E)as Q.
cbn[Yh guestFn_u256_add_carry body]in Q;fold YaLX in Q.
do 4(let lo:=fresh "lo" in let hi:=fresh "hi" in apply YaMI in Q;destruct Q as(lo&hi&Q)).
cbn[row_result eval extra.OPT_MMAP YaLY set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;injection Q as<-;do 5 eexists;reflexivity.
Qed.
Definition ready {F} (s:state 64 F):=exists a b c d w,Yjg s r_key[a;b;c;d] /\ Ya s c_key w.
Lemma Yaqb {F} (s t:state 64 F)w:code s=Yi ->Ya s c_key w ->evaluate(YaqT,s)=(None,t) ->ready t.
Proof.
intros Code C E;destruct(YTx _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
unfold lookup_code in L;rewrite Code,YaM4 in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
destruct(Yaqa _ _ _ Run)as(i&j&k&l&carry& ->).
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in*.
assert(V:Yjg entry sa[i;j;k;l;carry])by(unfold entry,Yjg;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(YaqU entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold Yjg|unfold Ya];rewrite End,FLOOKUP_pan_res_var_thm;assumption.
Qed.
Lemma Yaqc {F} (s t:state 64 F)w:code s=Yi ->Ya s c_key w ->evaluate(YaqY,s)=(None,t) ->ready t.
Proof.
intros Code C E;destruct(YTx _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
set(entry:=set_var ltp ret(set_locals(locals s)u))in*.
unfold YaqX in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
assert(Cm:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code).
destruct(YaMQ _ _ _ _ _ YaMO Cm Sub)as(i&j&k&l&R).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail.
destruct(FLOOKUP(locals mid)c_key)as[[[cw]| | ]|];try discriminate Tail;destruct(FLOOKUP(locals mid)ltp)as[[[fw]| | ]|];try discriminate Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as<-;exists i,j,k,l,(cw-fw)%w;split.
- unfold Yjg;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R.
- unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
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
Import QT Qa1a Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d Qa25.
Local Opaque evaluate.
Import lemmas.
Import Qa1x Qa25 QkO QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5F.
Import asm.
Import Qa5G Qa5H Qbn Qao QQ Qlv.
Definition Y1n(negative:bool) :exp 64:=let z:=panLang.Const(n2w 0)in let c:=Var Local c_key in if negative then Cmp Less c z else Cmp Less z c.
Lemma Yaqd {F} neg(s:state 64 F)v:eval s(Y1n neg)=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s c_key w/\ 0<w2n w.
Proof.
destruct neg;cbn[Y1n eval];destruct(FLOOKUP(locals s)c_key)as[[[w]| | ]|]eqn:W;try discriminate;intros[= <-]NZ;exists w;split;try exact W;destruct(N.eq_dec(w2n w)0)as[Z|];try lia.
all:assert(w=n2w 0)as ->by(apply word_eq_w2n;exact Z);contradiction NZ;reflexivity.
Qed.
Definition YIl(negative:bool):=if negative then YaqT else YaqY.
Definition Y9J(negative:bool) (w:word 64)r:=if negative then 2*debt w+YaQ5 YXD YaQA r else 2*w2n w+YaQ6 YaQA r.
Definition Yaqe:=2*radix+3.
Lemma Yaqf neg w r:1+Y9J neg w r<Yaqe.
Proof.
unfold Yaqe,Y9J,debt,YaQ5,YaQ6;pose proof(w2n_lt w)as B;change(w2n w<radix)in B;destruct neg,(w2n w=?0),(r<?YXD-YaQA),(r<?YaQA);lia.
Qed.
Definition Yaqg {F} neg(s:state 64 F)n:=mapped s/\ (n=Yaqe \/exists a b c d w,Yjg s r_key[a;b;c;d] /\ Ya s c_key w/\ n=1+Y9J neg w(limbs_value[a;b;c;d])).
Theorem Yaqh {F} neg price: @Yb1 F YA(YIl neg)price ->let loop:=While(Y1n neg) (YIl neg)in @Yb1 F YA loop(YA loop+(YA loop+price)*Yaqe).
Proof.
intros Paid loop s r t k Map Run Ok Work.
eapply(Yos YA _ _(Yaqg neg)price);[|exact(conj Map(or_introl eq_refl))|exact Run|exact Ok|exact Work].
intros st n v out u[M I]G NZ Clock E good;split;[intro h;exact(Paid(dec_clock st)out u h M E good)|].
destruct(Yaqd _ _ _ G NZ)as(w&W&Pos).
assert(Npos:0<n)by(destruct I as[->|(a&b&c&d&cw&R&C& ->)];[unfold Yaqe|];lia).
destruct out as[out|];[destruct out|];try exact Npos.
- exfalso;apply(YD6(YIl neg)ltac:(destruct neg;reflexivity)_ _ E).
- assert(M':mapped u)by exact(YI _ _ _ _ E(M:mapped(dec_clock st))).
destruct I as[->|(a&b&c&d&cw&R&C& ->)].
+assert(V:ready u)by(destruct neg;[exact(Yaqb(dec_clock st)u _(proj1 M)W E)|exact(Yaqc(dec_clock st)u _(proj1 M)W E)]).
destruct V as(i&j&k' &l&w' &Rt&Wt).
exists(1+Y9J neg w' (limbs_value[i;j;k';l]));split;[apply Yaqf|split;[exact M'|right;do 5 eexists;eauto]].
+assert(cw=w)as ->by(unfold Ya in C,W;rewrite C in W;now injection W).
assert(D:exists i j k' l w',Yjg u r_key[i;j;k';l] /\ Ya u c_key w' /\ Y9J neg w' (limbs_value[i;j;k';l])<Y9J neg w(limbs_value[a;b;c;d])).
{ destruct neg;[exact(YaqW(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)|exact(YaqZ(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)]. }
destruct D as(i&j&k' &l&w' &Rt&Wt&Lt).
exists(1+Y9J neg w' (limbs_value[i;j;k';l]));split;[lia|split;[exact M'|right;do 5 eexists;eauto]].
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
Import SourceSemantics.
Import QT Qa1b.
Open Scope N_scope.
Import asm.
Import Qa1c QN QfR QkO Qa1x Qa1Z Qa20 Qa1y Qao Qbn Qa1b.
Local Opaque evaluate Yi.
Import Qa2i Qk7 Qpk Qa8 Qa2l Qa2r Qa5I Qbx Qbn Qao.
Definition Yaqi:=YvT YaW0(strlit "p256_fp_reduce").
Definition Yaqj c(g:exp 64)b:=option_map(fun cost=>(YA(While g b)+cost)*Yaqe) (Yda c b).
Definition reduction_tail d:=let p:=Yh d in suffix_at(YaWV p)p.
Definition Yaqk c d:=let p:=Yh d in Yn4(prefix_price c(YaWV p)p) (normal_quote_using(Yaqj c)c(reduction_tail d)).
Lemma Yaql {F} c neg n: @Ydq F c ->Yaqj c(Y1n neg) (YIl neg)=Some n -> @Yb1 F YA(While(Y1n neg) (YIl neg)) (YA(While(Y1n neg) (YIl neg))+n).
Proof.
intros env;unfold Yaqj;destruct(Yda c(YIl neg))as[price|]eqn:Q;[|discriminate].
intros[= <-];exact(Yaqh neg price(@YdY F _ env _ _ Q)).
Qed.
Lemma Yaqm {F} c d n: @Ydq F c -> (d=guestFn_p256_fp_mul \/d=guestFn_p256_fp_sqr) ->Yaqk c d=Some n -> @Yb1 F YA(Yh d)n.
Proof.
intros env choice;unfold Yaqk;destruct(prefix_price c _ _)as[a|]eqn:A,(normal_quote_using _ _ _)as[b|]eqn:B;try discriminate.
intros[= <-];apply(@prefix_price_sound F _ env _ _ _ A b).
refine(@YCj F _ _ env _ _ _ B).
destruct choice as[->| ->].
all:repeat split;first[exact(@Yaql F c true _ env)|exact(@Yaql F c false _ env)|intro q;first[exact(@Yaql F c true q env)|exact(@Yaql F c false q env)]].
Qed.
Definition Yaqn:=9112691572412518501134.
Definition Yaqo:=9112691572412518500836.
Example checked_reduction_prices: (Yaqk(YaI Yaqi)guestFn_p256_fp_mul,Yaqk(YaI Yaqi)guestFn_p256_fp_sqr)= (Some Yaqn,Some Yaqo).
Proof. vm_compute;reflexivity. Qed.
Import QfR Qa20.
Definition Yaqp:=Yaqi|+ (strlit "p256_fp_mul",Yaqn) |+ (strlit "p256_fp_sqr",Yaqo).
Local Opaque YaW0 Yaqk YaI.
Lemma Yaqq {F} : @Ydq F(YaI Yaqp).
Proof.
assert(env:@Ydq F(YaI Yaqi))by(apply YLU,YaW1).
assert(M:FLOOKUP Yi(strlit "p256_fp_mul")=Some(YaOx,(Yh guestFn_p256_fp_mul,YhN)))by(vm_compute;reflexivity).
assert(S:FLOOKUP Yi(strlit "p256_fp_sqr")=Some([(strlit "a",YhN)],(Yh guestFn_p256_fp_sqr,YhN)))by(vm_compute;reflexivity).
pose proof(@YlX F Yaqi _ _ _ _ _ env M(@Yaqm F _ _ _ env(or_introl eq_refl) (f_equal fst checked_reduction_prices)))as mid.
exact(@YlX F _ _ _ _ _ _ mid S(@Yaqm F _ _ _ env(or_intror eq_refl) (f_equal snd checked_reduction_prices))).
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
Import QT Qa1b.
Open Scope N_scope.
Import asm.
Import Qa1c QN QkO Qa1x Qa1Z Qa1y Qa1b.
Local Opaque evaluate Yi.
Import Qa2i Qk7 Qbx Qbq QK3 Qa8 Qa5J.
Definition Yaqr:=List.fold_left YvT(List.map strlit["p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_set_infinity";"p256_set_affine";"p256_ec_double";"p256_ec_add_affine"])Yaqp.
Definition Yaqs:=List.fold_left YvT(List.map strlit["p256_verify";"pre_p256verify"]) (YaKS Yaqr(strlit "p256_ec_mul2")).
Lemma Yaqt {F} : @Ydq F(YaI Yaqs).
Proof.
apply(Yp4 YvT(fun t=>@Ydq F(YaI t)) (@YLU F)).
apply YaKT,(Yp4 YvT(fun t=>@Ydq F(YaI t)) (@YLU F)),Yaqq.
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
Import QT Qa1a Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d.
Local Opaque evaluate.
Import QN.
Local Opaque Yi evaluate.
Import QQ Qa2p Qbn Qa8 Qay Qao QbT Qa1x Qa1y.
Definition Yaqu key aux:=While(YaLj key) (YaWM key aux).
Definition Yaqv:list(word 64):=[n2w 0;n2w 0;n2w 0;n2w 0;n2w 0;n2w 0].
Lemma Yaqw a b c d e f:limbs_value[a;b;c;d;e;f]=0 -> [a;b;c;d;e;f]=Yaqv.
Proof. cbn[limbs_value];intro Z;unfold Yaqv;repeat f_equal;apply word_eq_w2n;match goal with|- w2n ?w=_=>change(w2n w=0);lia end. Qed.
Lemma Yaqx {F} key aux(s:state 64 F) :key<>aux ->code s=Yi ->Yjg s key Yaqv ->YaWJ s aux ->fst(evaluate(Yaqu key aux,s))=Some TimeOut.
Proof.
intros D;remember(clock s)as n eqn:Eq;revert s Eq;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros st Eq Code A X.
assert(G:eval st(YaLj key)=Some(ValWord(n2w 1)))by(unfold Yjg in A;cbn[YaLj YTZ eval extra.OPT_MMAP];rewrite A;reflexivity).
unfold Yaqu;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
destruct(clock st=?0)eqn:T;[reflexivity|];apply N.eqb_neq in T;rewrite fix_clock_evaluate.
destruct(evaluate(YaWM key aux,dec_clock st))as[r u]eqn:Run.
destruct(classical_dec(r=Some TimeOut))as[->|Ok];[reflexivity|].
destruct(YaWN(dec_clock st)u _ _ _ _ _ _ _ _ _ D Code A X Run Ok)as(-> &Z&Y&_).
pose proof(evaluate_clock _ _ _ _ Run)as Bound;cbn[dec_clock set_clock clock]in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)Z Y).
Qed.
Lemma Yaqy {F} (s:state 64 F)key a b c d e f:Yjg s key[a;b;c;d;e;f] ->eval s(YaLj key)=Some(ValWord(YTR(N.even(limbs_value[a;b;c;d;e;f])))).
Proof.
intro H;unfold Yjg in H;cbn[YaLj YTZ eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(if bool_decide(word_and a(n2w 1)=n2w 0)then n2w 1 else n2w 0))=Some(ValWord(YTR(N.even(limbs_value[a;b;c;d;e;f]))))).
change(limbs_value[a;b;c;d;e;f])with(w2n a+18446744073709551616*limbs_value[b;c;d;e;f]).
rewrite N.even_add,N.even_mul;change(N.even 18446744073709551616)with true;rewrite Bool.orb_true_l.
assert(Mask:word_and a(n2w 1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change(n2w(N.land(w2n a)1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64);destruct(w2n a)as[|[p|p|]];reflexivity. }
rewrite Mask;destruct(N.even(w2n a));reflexivity.
Qed.
Definition Yaqz {F} key aux(s:state 64 F)n:=mapped s/\ YaWJ s aux/\ exists a b c d e f,Yjg s key[a;b;c;d;e;f] /\ 0<limbs_value[a;b;c;d;e;f] /\ n=N.log2(limbs_value[a;b;c;d;e;f]).
Lemma Yar0 {F} key aux price:key<>aux -> @Yb1 F YA(YaWM key aux)price ->forall(s:state 64 F)r t k n,Yaqz key aux s n ->evaluate(Yaqu key aux,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yaqu key aux)s=Some k ->k<=YA(Yaqu key aux)+(YA(Yaqu key aux)+price)*n.
Proof.
intros D Paid s r t k n I E nt W;eapply(Yos YA _ _(Yaqz key aux)price);[|exact I|exact E|exact nt|exact W].
intros st z v o u(M&X&a&b&c&d&e&f&A&P& ->)G NZ Clock B ok.
split;[intro h;exact(Paid(dec_clock st)_ _ h M B ok)|].
destruct(YaWN(dec_clock st)u key aux _ _ _ _ _ _ _ D(proj1 M)A X B ok)as(-> &Post&Y&Keep).
rewrite(Yaqy _ _ _ _ _ _ _ _ A)in G.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:Ev;[|change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction].
assert(1<limbs_value[a;b;c;d;e;f])by(destruct(limbs_value[a;b;c;d;e;f])as[|[p|p|]];try discriminate Ev;lia).
destruct(YaLp _ H)as[Pos Less].
exists(N.log2(N.div2(limbs_value[a;b;c;d;e;f])));split;[exact Less|].
split;[exact(YI _ _ _ _ B M)|split;[exact Y|]].
exists(YVP a b),(YVP b c),(YVP c d),(YVP d e),(YVP e f),(word_lsr f 1).
split;[exact Post|];change(0<limbs_value(half_limbs[a;b;c;d;e;f]) /\ N.log2(N.div2(limbs_value[a;b;c;d;e;f]))=N.log2(limbs_value(half_limbs[a;b;c;d;e;f])));rewrite YaLK;auto.
Qed.
Definition Yar1 c key aux:=option_map(fun cost=>let g:=YA(Yaqu key aux)in g+(g+cost)*383) (Yda c(YaWM key aux)).
Theorem Yar2 {F} c key aux price: @Ydq F c ->key<>aux ->Yar1 c key aux=Some price ->forall(s:state 64 F),mapped s ->YaWJ s key ->YaWJ s aux ->Ybq s(Yaqu key aux)price.
Proof.
intros env D Q s M(a&b&h&d&e&f&A)X.
destruct(N.eq_dec(limbs_value[a;b;h;d;e;f])0)as[Z|P].
- rewrite(Yaqw _ _ _ _ _ _ Z)in A;pose proof(Yaqx _ _ _ D(proj1 M)A X)as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- unfold Yar1 in Q;destruct(Yda _ _)as[cost|]eqn:B;[|discriminate Q];injection Q as<-.
intros r t k E nt W;set(n:=N.log2(limbs_value[a;b;h;d;e;f])).
assert(I:Yaqz key aux s n)by(split;[exact M|split;[exact X|exists a,b,h,d,e,f;split;[exact A|split;[lia|reflexivity]]]]).
pose proof(Yar0 key aux cost D(@YdY F _ env _ _ B)s r t k n I E nt W)as Paid.
set(g:=YA(Yaqu key aux));change(k<=g+(g+cost)*383);eapply N.le_trans;[exact Paid|change(g+(g+cost)*n<=g+(g+cost)*383);apply N.add_le_mono_l,N.mul_le_mono_l].
pose proof(YaLT[a;b;h;d;e;f])as R;change(limbs_value[a;b;h;d;e;f]<2^384)in R.
assert(Pos:0<limbs_value[a;b;h;d;e;f])by lia;apply(proj1(N.log2_lt_pow2 _ _ Pos))in R;unfold n;lia.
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
Import QT Qa1a Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d.
Local Opaque evaluate.
Import QN.
Local Opaque Yi evaluate.
Import Qa2p Qa1x Qa1y Qa5L.
Theorem Yar3 {F} key aux(s t:state 64 F)a b c d e f:key<>aux ->code s=Yi ->Yjg s key[a;b;c;d;e;f] ->YaWJ s aux ->evaluate(Yaqu key aux,s)=(None,t) ->exists i j k l m o,Yjg t key[i;j;k;l;m;o] /\ halves_to(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;o]) /\ YaWJ t aux/\ other_locals key aux s t.
Proof.
intro D;remember(clock s)as n eqn:Eq;revert s t a b c d e f Eq.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t a b c d e f Eq Code H A E.
unfold Yaqu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yaqy _ _ _ _ _ _ _ _ H)in E.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:G;cbn[YTR ValWord bool_decide negb]in E.
2:{ injection E as<-;exists a,b,c,d,e,f;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(YaWM key aux,dec_clock s))as[r u]eqn:B.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaWN(dec_clock s)u _ _ _ _ _ _ _ _ _ D Code H A B nt)as[-> [W[Au Keep]]].
pose proof(evaluate_clock _ _ _ _ B)as bound;cbn[dec_clock set_clock clock]in bound.
destruct(IH(clock u)ltac:(lia)u t(YVP a b) (YVP b c) (YVP c d) (YVP d e) (YVP e f) (word_lsr f 1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)Code)W Au E)as(i&j&k&l&m&o&Ht&Step&At&Tail).
exists i,j,k,l,m,o;split;[exact Ht|];split.
- apply strip_even;[exact G|];change(halves_to(limbs_value(half_limbs[a;b;c;d;e;f])) (limbs_value[i;j;k;l;m;o]))in Step.
rewrite YaLK in Step;exact Step.
- split;[exact At|];intros name NK NA;rewrite Tail,Keep by assumption;reflexivity.
Qed.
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
Import SourceSemantics.
Import QT Qa1b.
Open Scope N_scope.
Import asm.
Import Qa1c Qa1d QbT Qa1y QQ Qbx Qa8 Qn0 Qnm Qa1z Qa2p Qa5L Qa5M Qa5K.
Definition Yar4:=outer_step guestFn_bls_fp_inv_raw.
Definition Yar5:=seq_head Yar4.
Definition Yar6:=seq_head(seq_tail 1 Yar4).
Definition Yar7:=seq_tail 4 Yar4.
Lemma Yar8:Yar4=Seq Yar5(Seq Yar6(Seq(Yaqu u_key x1_key) (Seq(Yaqu v_key x2_key)Yar7))).
Proof. reflexivity. Qed.
Definition Yar9:= (Yda(YaI Yaqs)Yar5,Yda(YaI Yaqs)Yar6,Yar1(YaI Yaqs)u_key x1_key,Yar1(YaI Yaqs)v_key x2_key,Yda(YaI Yaqs)Yar7).
Definition YarA:=match Yar9 with(Some a,Some b,Some c,Some d,Some e)=>Some(1+(a+(1+(b+(1+(c+(1+(d+e)))))))) |_=>None end.
Lemma YarB {F} key aux(s t:state 64 F)name:other_locals key aux s t ->name<>key ->name<>aux ->YaWJ s name ->YaWJ t name.
Proof. intros K D E(a&b&c&d&e&f&V);exists a,b,c,d,e,f;unfold Yjg;rewrite K by assumption;exact V. Qed.
Local Opaque Yaqs YaI Yda Yar1.
Theorem YarC {F} price:YarA=Some price ->forall(s:state 64 F),mapped s ->YaWJ s u_key ->YaWJ s v_key ->YaWJ s x1_key ->YaWJ s x2_key ->QbT.Ybq s Yar4 price.
Proof.
intros Q s M U V X Y;unfold YarA,Yar9 in Q.
destruct(Yda _ Yar5)as[a|]eqn:A;[|discriminate Q].
destruct(Yda _ Yar6)as[b|]eqn:B;[|discriminate Q].
destruct(Yar1(YaI Yaqs)u_key x1_key)as[c|]eqn:C;[|discriminate Q].
destruct(Yar1(YaI Yaqs)v_key x2_key)as[d|]eqn:D;[|discriminate Q].
destruct(Yda _ Yar7)as[e|]eqn:E;[|discriminate Q].
injection Q as<-;rewrite Yar8;apply Yr1.
- intros r t k;exact(@YdY F _ Yaqt _ _ A s r t k M).
- intros t T;rewrite(YaOq Yar5 eq_refl s t T);apply Yr1.
+intros r u k;exact(@YdY F _ Yaqt _ _ B s r u k M).
+intros u T2;rewrite(YaOq Yar6 eq_refl s u T2);apply Yr1.
*exact(@Yar2 F _ u_key x1_key _ Yaqt ltac:(discriminate)C s M U X).
*intros mid Run;destruct U as(i&j&k&l&m&n&Us).
destruct(Yar3 u_key x1_key s mid i j k l m n ltac:(discriminate) (proj1 M)Us X Run)as(i' &j' &k' &l' &m' &n' &Ui&Half&X' &Keep).
pose proof(YI _ _ _ _ Run M)as Mmid.
apply Yr1.
-- apply(@Yar2 F _ v_key x2_key _ Yaqt ltac:(discriminate)D mid Mmid).
all:eapply YarB;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact(@YdY F _ Yaqt _ _ E last r t' k0(YI _ _ _ _ R Mmid)).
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
Import QT Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d Qa1e.
Local Opaque evaluate.
Import QN Qa2o.
Local Opaque Yi evaluate.
Import Qa2p QkO Qa2q Qa1x Qa1Z Qa1y Qa5E.
Definition YarD key other aux aux2 tmp:=DecCall tmp YaW7(strlit "bls_fp_sub_raw") (limb_args key other) (Seq(Assign Local key(YaWP tmp)) (panLang.Call(Some(Some(Local,aux),None)) (strlit "bls_fp_sub") (limb_args aux aux2))).
Lemma YarE {F} (s t:state 64 F)key other aux aux2 tmp a b:key<>tmp ->aux<>tmp ->key<>aux ->code s=Yi ->YaqJ s key a ->YaqJ s other b ->b<=a ->evaluate(YarD key other aux aux2 tmp,s)=(None,t) ->YaqJ t key(a-b) /\ YaWJ t aux/\ other_locals key aux s t.
Proof.
intros KT AT KA Code X Y Le E;unfold YarD in E.
destruct(YTx _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&last&A&L&Sub&Tail&End).
destruct(@YaqO F s key other a b _ _ _ _ _ _ Code X Y A L Sub Le)as(i&j&k&l&m&n&carry& -> &Eq).
set(entry:=set_var tmp(packed[i;j;k;l;m;n;carry]) (set_locals(locals s)u))in*.
assert(V:Yjg entry tmp[i;j;k;l;m;n;carry])by(unfold Yjg,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite(YaWQ _ _ _ _ _ _ _ _ _ V)in Tail.
destruct(is_valid_value _ _ _ _);[|discriminate Tail].
set(mid:=set_var key(six i j k l m n)entry)in*.
destruct(YaMP mid last _ _ _ Tail)as(vs&pc&ls2&shape&value&z&Args&Lookup&Diff&Loc).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sub)Code).
rewrite Cm in Lookup;assert(D:FLOOKUP Yi(strlit "bls_fp_sub")=Some([(strlit "a",YWt);(strlit "b",YWt)],(Yh guestFn_bls_fp_sub,YWt)))by(vm_compute;reflexivity).
rewrite(YaWS _ _ _ _ _ _ _ _ _ D Lookup)in Diff.
destruct(YaWU(set_locals ls2(dec_clock mid))z value Cm Diff)as(p0&p1&p2&p3&p4&p5& ->).
split.
- exists i,j,k,l,m,n;split;[|exact Eq];unfold Yjg;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;reflexivity.
- split;[exists p0,p1,p2,p3,p4,p5;unfold Yjg;rewrite End,FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;repeat destruct(decide _);congruence||reflexivity|].
intros z0 K A0;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid,entry;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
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
Import QT Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d.
Local Opaque evaluate.
Import QN.
Local Opaque Yi evaluate.
Import Qa2p QkO Qa2q Qa1x Qa1Z Qa1y Qa5E Qa5N Qa1z Qa5O.
Import asm.
Definition YarF {F} (s:state 64 F)a b:=YaqJ s u_key a/\ YaqJ s v_key b/\ YaWJ s x1_key/\ YaWJ s x2_key.
Lemma YarG {F} (s t:state 64 F)k n:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->YaqJ s k n ->YaqJ t k n.
Proof. intros Eq(a&b&c&d&e&f&H&V);exists a,b,c,d,e,f;split;[unfold Yjg;rewrite Eq;exact H|exact V]. Qed.
Lemma YarH {F} (s t:state 64 F)k:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->YaWJ s k ->YaWJ t k.
Proof. intros Eq(a&b&c&d&e&f&H);exists a,b,c,d,e,f;unfold Yjg;rewrite Eq;exact H. Qed.
Lemma YarI {F} (s t:state 64 F)a b: (forall k,k<>strlit "ult" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->YarF s a b ->YarF t a b.
Proof.
intros Loc(U&V&X&Y);repeat split;first[eapply YarG;[apply Loc;discriminate|eassumption]|eapply YarH;[apply Loc;discriminate|eassumption]].
Qed.
Definition YarJ:prog 64:=If(Cmp asm.Equal(Var Local(strlit "ult"))(panLang.Const(n2w 0))) (YarD u_key v_key x1_key x2_key(strlit "d")) (YarD v_key u_key x2_key x1_key(strlit "e")).
Lemma YarK:Yar7=DecCall(strlit "ult")One(strlit "bls_fp_lt_raw") [Var Local u_key;Var Local v_key]YarJ.
Proof. reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem YarL {F} (s t:state 64 F)a b:code s=Yi ->YarF s a b ->N.odd a=true ->N.odd b=true ->evaluate(Yar7,s)=(None,t) ->exists i j,YarF t i j/\ YaLE i j<YaLE a b.
Proof.
intros Code I Oa Ob E;rewrite YarK in E.
destruct(YTx _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&w&u&last&A&L&C&Branch&End).
destruct I as(U&V&X&Y).
pose proof(@YaqM F s u_key v_key a b args p ls sh w u Code U V A L C)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YTR(a<?b))) (set_locals(locals s)u))in*.
assert(Mid:YarF entry a b).
{ eapply(YarI s);[|repeat split;assumption].
intros k D;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Out:forall n m,YarF last n m ->YarF t n m).
{ intros n m;apply YarI;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence. }
assert(Code':code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ C)Code).
destruct Mid as(U' &V' &X' &Y').
unfold YarJ in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YTR(a<?b))))by(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(a<?b)eqn:Ord;cbn[YTR ValWord asm.word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(YarE entry last v_key u_key x2_key x1_key(strlit "e")b a ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' V' U' ltac:(lia)Branch)as[New[Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+eapply YarG;[apply Keep;discriminate|exact U'].
+exact New.
+eapply YarH;[apply Keep;discriminate|exact X'].
+exact Coeff.
+unfold YaLE;apply N.add_lt_mono_l,YaLG;assumption||lia.
- apply N.ltb_ge in Ord.
destruct(YarE entry last u_key v_key x1_key x2_key(strlit "d")a b ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' U' V' Ord Branch)as[New[Coeff Keep]].
exists(a-b),b;split;[apply Out;repeat split|].
+exact New.
+eapply YarG;[apply Keep;discriminate|exact V'].
+exact Coeff.
+eapply YarH;[apply Keep;discriminate|exact Y'].
+unfold YaLE;apply N.add_lt_mono_r,YaLG;assumption.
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
Import QT Qa1a Qa1b.
Open Scope N_scope.
Import Qa1c.
Local Opaque evaluate.
Import QN.
Local Opaque Yi evaluate.
Import Qa2p QkO Qa2q Qa1x Qa1Z Qa1y Qa5E Qa5N Qa1z.
Import asm.
Import QMo Qa5P Qa5L Qa5M Qf6 Qlv Qbn Qao QQ QbT.
Lemma YarM {F} key aux(s t:state 64 F)a:key<>aux ->code s=Yi ->YaqJ s key a ->YaWJ s aux ->evaluate(Yaqu key aux,s)=(None,t) ->exists n,YaqJ t key n/\ N.odd n=true/\ YaLD n<=YaLD a/\ YaWJ t aux/\ other_locals key aux s t.
Proof.
intros D Code(i&j&k&l&m&n&A& <-)X E.
destruct(Yar3 key aux s t i j k l m n D Code A X E)as(a&b&c&d&e&f&V&Step&Xt&Keep).
destruct(YaOj _ _ Step)as[P[Odd Bound]];exists(limbs_value[a;b;c;d;e;f]);split;[|auto].
exists a,b,c,d,e,f;auto.
Qed.
Theorem YarN {F} (s t:state 64 F)a b:code s=Yi ->YarF s a b ->evaluate(Yar4,s)=(None,t) ->exists i j,YarF t i j/\ YaLE i j<YaLE a b.
Proof.
intros Code(U&V&X&Y)E;rewrite Yar8 in E.
destruct(Ypv _ _ _ _ E)as(st&Fst&E1);rewrite(YaOq Yar5 eq_refl s st Fst)in E1.
destruct(Ypv _ _ _ _ E1)as(st2&Snd&E2);rewrite(YaOq Yar6 eq_refl s st2 Snd)in E2.
destruct(Ypv _ _ _ _ E2)as(mid&Uloop&E3).
destruct(Ypv _ _ _ _ E3)as(last&Vloop&Tail).
destruct(YarM u_key x1_key s mid a ltac:(discriminate)Code U X Uloop)as(i&Ui&Oi&Li&Xm&Keep).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Uloop)Code).
assert(Vm:YaqJ mid v_key b)by(eapply YarG;[apply Keep;discriminate|exact V]).
assert(Ym:YaWJ mid x2_key)by(eapply YarH;[apply Keep;discriminate|exact Y]).
destruct(YarM v_key x2_key mid last b ltac:(discriminate)Cm Vm Ym Vloop)as(j&Vj&Oj&Lj&Yt&Keep2).
assert(I:YarF last i j).
{ repeat split;try assumption;first[eapply YarG;[apply Keep2;discriminate|eassumption]|eapply YarH;[apply Keep2;discriminate|eassumption]]. }
destruct(YarL last t i j(eq_trans(evaluate_code_invariant _ _ _ _ Vloop)Cm)I Oi Oj Tail)as(n&m&Out&Less);exists n,m;split;[exact Out|unfold YaLE in*;lia].
Qed.
Definition YarO:=While(panLang.Const(n2w 1))Yar4.
Definition YarP {F} (s:state 64 F)n:=mapped s/\ exists a b,YarF s a b/\ n=1+YaLE a b.
Lemma YarQ {F} (s:state 64 F)key n:YaqJ s key n ->YaWJ s key.
Proof. intros(a&b&c&d&e&f&H&V);exists a,b,c,d,e,f;exact H. Qed.
Lemma YarR {F} (s:state 64 F)key n:YaqJ s key n ->n<2^384.
Proof. intros(a&b&c&d&e&f&H& <-);exact(YaLT[a;b;c;d;e;f]). Qed.
Lemma YarS {F} :forall s t:state 64 F,evaluate(Yar4,s)<>(Some panSem.Continue,t).
Proof.
rewrite Yar8;repeat apply YaPL;first[apply YaPM;reflexivity|apply YaIM|apply YD6;reflexivity].
Qed.
Local Opaque YarA.
Lemma YarT {F} price:YarA=Some price ->forall(s:state 64 F)n,YarP s n ->Ybq s YarO(YA YarO+(YA YarO+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply(Yos YA _ _(@YarP F)price); [|exact I|exact E|exact nt|exact W].
intros st m g z u(M&a&b&Inv& ->)G NZ Clock Run ok.
split.
- destruct Inv as(U&V&X&Y).
intro j;exact(@YarC F price Q(dec_clock st)M(YarQ _ _ _ U) (YarQ _ _ _ V)X Y z u _ Run ok).
- destruct z as[z|].
+destruct z;try lia;exfalso;exact(YarS _ _ Run).
+destruct(YarN(dec_clock st)u _ _(proj1 M)Inv Run)as(i&j&Next&Less).
exists(1+YaLE i j);split;[lia|];split;[exact(YI _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition YarU:=option_map(fun p=>let g:=YA YarO in g+(g+p)*1535)YarA.
Theorem YarV {F} n:YarU=Some n ->forall(s:state 64 F)a b,mapped s ->YarF s a b ->Ybq s YarO n.
Proof.
intros Q s a b M I r t k E nt W;unfold YarU in Q.
destruct YarA as[p|]eqn:P;[|discriminate Q];injection Q as<-.
assert(Inv:YarP s(1+YaLE a b))by(split;[exact M|exists a,b;auto]).
pose proof(@YarT F p P s _ Inv r t k E nt W)as Bound.
destruct I as[U[V _]];pose proof(YaLH 384 a b ltac:(lia) (YarR _ _ _ U) (YarR _ _ _ V))as Cap.
set(g:=YA YarO)in*;change(YaLE a b<=1534)in Cap.
change(k<=g+(g+p)*1535);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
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
Import QT Qa1a Qa1b.
Open Scope N_scope.
Import Qa1c Qa1d.
Local Opaque evaluate.
Import QN Qa2o.
Local Opaque Yi evaluate.
Import Qa2p QkO Qa2q Qa1x Qa1Z Qa1y Qa1z.
Import asm.
Import Qa5P Qao QQ QbT Qa8 Qa5K Qa5Q Qir Qa0X Qn0 QbM Qbx.
Definition YarW:=Yh guestFn_bls_fp_inv_raw.
Definition YarX:=match YarW with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition YarY:=seq_head YarX.
Definition YarZ:=seq_tail 1 YarX.
Definition Yara:=seq_tail 1(drop_declarations YarZ).
Definition Yarb:=Yh guestFn_bls_fp_is_zero.
Definition Yarc:=match Yda(YaI Yaqs)Yarb,Yda(YaI Yaqs)YarY,YarU,Yda(YaI Yaqs)Yara with|Some a,Some b,Some c,Some d=>Some(YA YarW+(a+(1+(b+declaration_work YarZ(1+(c+d))))))|_,_,_,_=>None end.
Lemma Yard(v0:v 64):shape_of v0=YWt ->YaWI v0.
Proof.
destruct v0 as[|vs|];try discriminate;intro H.
do 6(let x:=fresh "x" in destruct vs as[|x vs];[discriminate H|];destruct x as[[x]| | ];try discriminate H).
destruct vs;[do 6 eexists;reflexivity|discriminate H].
Qed.
Lemma Yare {F} (s:state 64 F) (P:state 64 F->Prop) :mapped s -> (forall u a b,mapped u ->YarF u a b ->P u) ->checked_declarations s YarZ P.
Proof.
intros M use;cbn[YarZ seq_tail YarX YarW Yh guestFn_bls_fp_inv_raw body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct(Yard v Sv)as(a&b&c&d&e&f& ->).
destruct(Yard w Sw)as(h&k&l&m&n&o& ->).
injection Iv as<-;injection Jv as<-.
apply(use _(limbs_value[a;b;c;d;e;f]) (limbs_value[h;k;l;m;n;o]));[exact M|].
repeat split.
- exists a,b,c,d,e,f;split;[unfold Yjg;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists h,k,l,m,n,o;split;[unfold Yjg;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists(n2w 1),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yjg;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yjg;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Local Opaque Yaqs YaI Yda YarU.
Lemma Yarf {F} price:Yarc=Some price ->forall(s:state 64 F),mapped s ->QbT.Ybq s YarW price.
Proof.
intros Q s M;unfold Yarc in Q.
destruct(Yda _ Yarb)as[a|]eqn:Z;[|discriminate Q].
destruct(Yda _ YarY)as[b|]eqn:T;[|discriminate Q].
destruct YarU as[c|]eqn:Loop;[|discriminate Q].
destruct(Yda _ Yara)as[d|]eqn:D;[|discriminate Q].
injection Q as<-;apply(YaPR s(strlit "az")One(strlit "bls_fp_is_zero") [Var Local(strlit "a")]YarX a(1+(b+declaration_work YarZ(1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert(Decl:FLOOKUP Yi(strlit "bls_fp_is_zero")=Some([(strlit "a",YWt)],(Yarb,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split.
- intros r t k;exact(@YdY F _ Yaqt _ _ Z entry r t k M).
- intros ret u E;set(st:=set_var(strlit "az")ret(set_locals(locals s)u)).
assert(Mu:mapped u)by exact(YI _ entry u _ E M).
change(QbT.Ybq st(Seq YarY YarZ) (1+(b+declaration_work YarZ(1+(c+d))))).
apply Yr1;[intros r t k;exact(@YdY F _ Yaqt _ _ T st r t k Mu)|].
intros v Test;rewrite(YaOq YarY eq_refl st v Test).
apply checked_prefix;apply Yare;[exact Mu|].
intros mid n m Mm I;change(QbT.Ybq mid(Seq YarO Yara) (1+(c+d))).
apply Yr1;[exact(@YarV F _ Loop mid n m Mm I)|].
intros last R r t k;exact(@YdY F _ Yaqt _ _ D last r t k(YI _ _ _ _ R Mm)).
Qed.
Definition Yarg:=325364813.
Example checked_bls_inverse:Yarc=Some Yarg.
Proof. vm_compute;reflexivity. Qed.
Import Qpk.
Definition Yarh:=Yaqs|+ (strlit "bls_fp_inv_raw",Yarg).
Lemma Yari {F} : @Ydq F(YaI Yarh).
Proof.
assert(D:FLOOKUP Yi(strlit "bls_fp_inv_raw")=Some([(strlit "a",YWt)],(YarW,YWt)))by(vm_compute;reflexivity).
apply(@YlX F Yaqs _ _ _ _ _ Yaqt D).
intros s r t k M;exact(@Yarf F _ checked_bls_inverse s M r t k).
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
Import SourceSemantics.
Import QT Qa1b.
Open Scope N_scope.
Import asm.
Import Qa1c QN QkO Qa1x Qa1Z Qa1y Qa1b.
Local Opaque evaluate Yi.
Import Qa2i Qk7 Qbx Qbq Qa8 Qa5R.
Definition Yarj:=List.map strlit["bls_fp_inv";"g1_normalize";"g1_encode";"bls_g1_add_exec";"pre_bls_g1_add";"fp2_inv";"g2_normalize";"g2_encode";"bls_g2_add_exec";"pre_bls_g2_add";"swu_sqrt_division_fp";"swu_g1";"map_fp_to_g1";"bls_map_fp_to_g1_exec";"pre_bls_map_fp_to_g1";"swu_sqrt_division_fp2";"swu_g2";"map_fp2_to_g2";"bls_map_fp2_to_g2_exec";"pre_bls_map_fp2_to_g2";"bls_g1_msm_exec";"pre_bls_g1_msm";"bls_g2_msm_exec";"pre_bls_g2_msm";"pair_accumulate";"fp6_inv";"fp12_inv";"fp12_final_exp";"bls_pairing_exec";"pre_bls_pairing";"kzg_decompress_g1";"kzg_load_g1";"kzg_verify";"kzg_point_evaluation_exec";"pre_kzg_point_evaluation"].
Definition Yark:=List.fold_left YvT Yarj Yarh.
Lemma Yarl {F}:@Ydq F(YaI Yark).
Proof. apply(Yp4 YvT(fun t=>@Ydq F(YaI t)) (@YLU F)),Yari. Qed.
End Qa5S.
Module Qa5T.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QU QcQ Qbn QQ Qa8 Qay Qao.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import QCq Qk7 Qbx QN QT.
Import Ast.
Open Scope N_scope.
Import QaN Qa5D QK3 Qpk Qa5S Qa2i.
Definition Yarm key:=Cmp Less(panLang.Const(n2w 0)) (Var Local key):exp 64.
Lemma Yarn {F} key(s:state 64 F)v:eval s(Yarm key)=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ 0<w2n w.
Proof.
cbn[Yarm eval];destruct(FLOOKUP(locals s)key)as[[[w]| | ]|]eqn:H;try discriminate.
intros A nz;exists w;split;[exact H|];destruct(N.eq_dec(w2n w)0)as[Z|];[|lia].
assert(w=n2w 0)as ->by(apply word_eq_w2n;exact Z);injection A as<-;contradiction nz;reflexivity.
Qed.
Lemma Yaro {F} key rest b:framed key rest=true ->let body:=Seq(YyE key)rest in @Yb1 F YA body b ->let p:=While(Yarm key)body in forall(s:state 64 F)r t k,mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k<=YA p+(YA p+b)*YvP w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply(Yos YA _ _(fun st j=>mapped st/\ j=YvP w2n st key)b); [|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz _ run ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map run ok H).
- destruct(Yarn _ _ _ G nz)as(w&local&pos).
rewrite(YxL _ _ _ _ local).
assert(pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as[exit|];[destruct exit|];try exact pos.
all:pose proof(YaKG key rest(dec_clock st)u w _ local keep run I)as step;exists(w2n w-1);split;[lia|split;[exact(YI _ _ _ _ run Map)|rewrite(YxL _ _ _ _ step);lia]].
Qed.
Definition Yarp m:=YvT(YaqH m) (strlit "bn_mod").
Lemma Yarq {F} m:@Ydq F(YaI m) -> @Ydq F(YaI(Yarp m)).
Proof. intro E;apply YLU,YaqI,E. Qed.
Definition Yarr c g b:=option_map(fun price=>(YA(While g b)+price)*(dimword 64-1)) (Yda c b).
Definition Yars c:=normal_quote_using(Yarr c)c(Yh guestFn_modexp).
Lemma Yart {F} c n: @Ydq F c ->Yars c=Some n -> @Yb1 F YA(Yh guestFn_modexp)n.
Proof.
intro env;apply YCj;[exact env|].
cbn[Yh guestFn_modexp body loop_obligations];repeat split.
match goal with|- forall j,Yarr c ?g(Seq ?head ?tail)=Some j ->_=>set(rest:=tail);change head with(YyE(strlit "t"));change g with(Yarm(strlit "t"))end.
intros j;unfold Yarr;destruct(Yda _ _)as[price|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E ok W.
pose proof(Yaro(strlit "t")rest price ltac:(reflexivity) (@YdY F _ env _ _ Q)s r t k M E ok W)as H.
eapply N.le_trans;[exact H|apply N.add_le_mono_l,N.mul_le_mono_l];unfold YvP.
destruct(FLOOKUP _ _)as[[[w]| | ]|];try apply N.le_0_l;pose proof(w2n_lt w)as Lt;change(w2n w<18446744073709551616)in Lt;change(w2n w<=18446744073709551615);lia.
Qed.
Definition Yaru:=2109106183089924738311444891210203504175570656824480969523461.
Definition Yarv:=Yarp Yark|+ (strlit "modexp",Yaru).
Example checked_exp_cost:Yars(YaI(Yarp Yark))=Some Yaru.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yark Yars Yarp YaI.
Lemma Yarw {F}:@Ydq F(YaI Yarv).
Proof.
pose proof(@Yarq F Yark Yarl)as Env.
assert(D:FLOOKUP Yi(strlit "modexp")=Some(List.map(fun k=>(strlit k,One)) ["bp";"blen";"ep";"elen";"mp";"mlen";"out"],(Yh guestFn_modexp,One)))by(vm_compute;reflexivity).
exact(@YlX F _ _ _ _ _ _ Env D(@Yart F _ _ Env checked_exp_cost)).
Qed.
Definition YKI:=YvT Yarv(strlit "pre_modexp").
Lemma Yarx {F}:@Ydq F(YaI YKI).
Proof. apply YLU,Yarw. Qed.
End Qa5T.
Module Qm3.
Import Base.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa2i QT QN QJ Qbx Qa8.
Open Scope N_scope.
Import Qe4 Quq Qpq Qa2t.
Definition YQm m name:=match FLOOKUP Yi name with|Some(_, (body,_))=>match Ym4(YaI m)2 body with|Some n=>m|+ (name,n)|None=>m end|None=>m end.
Lemma Yary {F} root(s:state 64 F)m name:Yhi root s(YaI m) ->Yhi root s(YaI(YQm m name)).
Proof.
intro Env;unfold YQm;destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Ym4 _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YXE root s m name ps b sh j Env D(YWd root s _ 2 Env b j Q)).
Qed.
Definition inverse_table pre:=Yyq|+ (strlit "fq12_inv",pre).
Definition check_table pre:=YQm(inverse_table pre)(strlit "bn254_pairing_check").
Definition Yarz pre:=YQm(check_table pre)(strlit "pre_alt_bn128_pairing_check").
Import Qa5T.
Local Opaque Yyq YKI YaI Yi Ym4.
Lemma Yas0 {F} root(s:state 64 F)inv:YbZ root s(Yh guestFn_fq12_inv)inv ->Yhi root s(YaI(inverse_table inv)).
Proof.
intro Inv;apply(YXE root s Yyq(strlit "fq12_inv") [(strlit "d",One);(strlit "a",One)] (Yh guestFn_fq12_inv)One inv).
- intros f ps p rt j D Q;apply Ydr;exact(@YXR F f ps p rt j D Q).
- vm_compute;reflexivity.
- exact Inv.
Qed.
Lemma Yas1 {F} root(s:state 64 F)inv:YbZ root s(Yh guestFn_fq12_inv)inv ->Yhi root s(YaI(Yarz inv)).
Proof. intro Inv;unfold Yarz,check_table;exact(Yary root s _(strlit "pre_alt_bn128_pairing_check") (Yary root s(inverse_table inv) (strlit "bn254_pairing_check") (Yas0 root s inv Inv))). Qed.
Definition Yas2 base imported name p:=match YaI imported name with|Some n=>Yda(YaI(base|+ (name,n)))p|None=>None end.
Lemma Yas3 {F} root(s:state 64 F)base imported name args body rt p cap:Yhi root s(YaI base) ->Yhi root s(YaI imported) ->FLOOKUP Yi name=Some(args,(body,rt)) ->Yas2 base imported name p=Some cap ->YbZ root s p cap.
Proof.
intros Bas Prices D;unfold Yas2;destruct(YaI imported name)as[j|]eqn:Q;[|discriminate].
intro Checked;pose proof(YXE root s base name args body rt j Bas D(Prices name args body rt j D Q))as Env.
exact(YMu root s _ _ Env p cap(YSG p)Checked).
Qed.
Example pairing_declaration:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yas4 {F} root(s:state 64 F):Yhi root s(YaI YKI).
Proof. intros f args p rt j D Q;apply Ydr;exact(@Yarx F _ _ _ _ _ D Q). Qed.
Definition Yas5 {F} root(s:state 64 F)inv cap(Inv:YbZ root s(Yh guestFn_fq12_inv)inv) :=Yas3 root s YKI(Yarz inv) (strlit "pre_alt_bn128_pairing_check") [] (Yh guestFn_pre_alt_bn128_pairing_check)One YzE cap(Yas4 root s) (Yas1 root s inv Inv)pairing_declaration.
Abbreviation inverse_dispatch_quote inv:= (Yas2 YKI(Yarz inv) (strlit "pre_alt_bn128_pairing_check")YzE).
Definition Yas6:=24199884344845902238829632352856609983107506262228795842481192904.
Definition Yas7:=124199884344845902238829632352856609983107506262228795842481192904.
Example reflected_inverse_quotes:(inverse_dispatch_quote 0,inverse_dispatch_quote(10^65))= (Some Yas6,Some Yas7).
Proof. vm_compute;reflexivity. Qed.
Definition Yas8 {F} root(s:state 64 F) (Inv:YbZ root s(Yh guestFn_fq12_inv) (10^65)):=Yas5 root s _ _ Inv(f_equal snd reflected_inverse_quotes).
End Qm3.
Module Qeo.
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
Import QT Qa8 QN Qbx QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QxO.
Import list.
Import QJ Qe4 Qsx QoT Qyc QrR Qhj Qem Qm3.
Definition Yas9:=List.map strlit["htab_item";"htab_del";"jdel";"jset";"set_account";"destroy_storage";"destroy_account";"u256_is_zero";"u256_add";"acct_is_empty";"modify_state_commit";"acct_copy";"create_ether";"mul64x64";"u256_mul"].
Definition YasA:=fold_left YQm Yas9 system_table.
Definition YasB:=YaI YasA.
Definition YasC:=counted_loop_extra YasB 1.
Definition YasD:=[strlit "incorporate_tx_into_block"].
Definition YasE f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some(0,[f])else option_map Y4y(YasB f).
Definition YasF:=YanW YasC YasE(Yh guestFn_process_withdrawals).
Definition YasG:=91707334739996094044070975941090572139322628231525354636366121820823336204167638.
Example withdrawals_reflect:YasF=Some(YasG,YasD).
Proof. vm_compute;reflexivity. Qed.
Import Qpk.
Local Opaque system_table.
Lemma YasH {F}:@Ydq F YasB.
Proof.
unfold YasB,YasA;refine(YaiN YQm(fun m=>@Ydq F(YaI m))Yas9 _ Yas9 system_table(fun b H=>H)YaoL).
intros m f Env _;unfold YQm;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Ym4 _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YlX m f ps b sh j Env D(YaIV _ 2 Env b j Q)).
Qed.
Local Opaque YasB.
Definition YasI(inc:N)f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else YasB f.
Theorem YasJ {F} root(start:state 64 F)inc:YbZ root start(Yh guestFn_incorporate_tx_into_block)inc ->YbZ root start(Yh guestFn_process_withdrawals) (YasG+inc).
Proof.
intro Merge.
assert(Env:Yhi root start(YasI inc)).
{ intros f ps p sh n D;unfold YasI;destruct(bool_decide _)eqn:F0.
- apply bool_decide_spec in F0;subst;intros[= <-];YaoS D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block(@nil(mlstring*shape))One Merge.
- intros Q;apply Ydr;exact(YasH _ _ _ _ _ D Q). }
assert(Q:YWb(fun _:mlstring=>inc)YasF(normal_quote_using YasC(YasI inc) (Yh guestFn_process_withdrawals))).
{ apply YanX;intro f;unfold YasE,YasI;destruct(bool_decide _);[|apply Yamh].
intros c[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
specialize(Q _ withdrawals_reflect);change(normal_quote_using YasC(YasI inc) (Yh guestFn_process_withdrawals)=Some(YasG+(inc+0)))in Q;rewrite N.add_0_r in Q.
refine(YMu root start YasC(YasI inc)Env _ _ _ Q).
unfold Yh;cbn[guestFn_process_withdrawals body loop_obligations];repeat apply conj;try exact I.
intros v P;unfold YasC in P;cbn[counted_loop_extra]in P.
match type of P with context[normal_quote_using ?e ?env ?p]=>destruct(normal_quote_using e env p)eqn:Row;[|discriminate]end.
exact(YaIU _ _ _ _ P(YaIV _ 0 YasH _ _ Row)).
Qed.
End Qeo.
Module QrD.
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
Import QT Qa8 Qao QN Qbx Qbn QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QxO Qk7.
Import list.
Import QJ Qk5 Qe4 Qsx QoT Qhj QKp Qpk.
Definition access_leaf_table:=Yams|+ (strlit "htab_find_leaf",167189148973).
Definition access_helpers:=List.map strlit["htab_item";"htab_has"].
Definition YasK:=fold_left YvT access_helpers access_leaf_table.
Definition access_check:=Yh guestFn_validate_block_access_list_gas_limit.
Definition YasL:=Ym4(YaI YasK)2 access_check.
Definition YasM:=1792744387588633399111040715717100026696692364388999.
Lemma YasN:YasL=Some YasM.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yams.
Lemma YasO {F}:@Ydq F(YaI YasK).
Proof.
apply(YaiN YvT(fun m=>@Ydq F(YaI m))access_helpers(fun a b H _=>YLU a b H)access_helpers access_leaf_table(fun b H=>H)).
apply(YlX Yams(strlit "htab_find_leaf") [(strlit "t",One);(strlit "key",One)] (Yh guestFn_htab_find_leaf)One 167189148973);[apply Yamt|vm_compute;reflexivity|].
apply(@YaJs F _(2+YDu));[vm_compute;reflexivity|exact YaYD].
Qed.
Theorem YasP {F}:@Yb1 F YA access_check YasM.
Proof. exact(YaIV _ 2 YasO _ _ YasN). Qed.
End QrD.
Module Qhn.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem Qeo QrD.
Definition YasQ message merge access_list state_root(f:mlstring):=if bool_decide(f=strlit "process_unchecked_system_transaction")then YaoP message merge else if bool_decide(f=strlit "process_withdrawals")then YasG+merge else if bool_decide(f=strlit "process_general_purpose_requests")then YaoR message merge else if bool_decide(f=strlit "build_block_access_list_rlp")then access_list else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then YasM else state_root.
End Qhn.
Module Qlm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU Q8F QdH.
Open Scope N_scope.
Import Qdo QaN.
Lemma YasR {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Zero;[discriminate E|].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Fixpoint framed_stride key(p:prog 64) :option N:=match p with|Seq a b=>match framed_stride key a,framed_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end|If _ a b=>match framed_stride key a,framed_stride key b with|Some x,Some y=>if x=?y then Some x else None|_,_=>None end|Dec name _ _ q|DecCall name _ _ _ q=>if decide(key=name)then None else framed_stride key q|Call(Some(Some(Local,name),None))_ _=>if decide(key=name)then None else Some 0|Call(Some(None,None))_ _=>Some 0|Call _ _ _=>None|While _ b=>if QaN.framed key b then Some 0 else None|_=>counter_effect key p end.
Lemma YasS {F} key p d:framed_stride key p=Some d -> @acts F key p(fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve[apply Ya5D;exact C].
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5F;auto.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|]eqn:A, (framed_stride key p2)as[k|]eqn:B;try discriminate C;injection C as<-.
set(f:=fun w:word 64=>(w+n2w n)%w);set(g:=fun w:word 64=>(w+n2w k)%w).
replace(fun w:word 64=>(w+n2w(n+k))%w)with(fun w=>g(f w))by(apply functional_extensionality;intro w;unfold f,g;rewrite<- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply Ya5G;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|],(framed_stride key p2)as[k|];try discriminate C.
destruct(N.eqb_spec n k)as[<-|];[|discriminate C];injection C as<-;apply Ya5H;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(QaN.framed key p)eqn:B;[|discriminate];injection C as<-.
intros s w W;rewrite(proj1 WORD_ADD_0);destruct(evaluate(While e p,s))as[[r|]t]eqn:E;[destruct r|];try exact I.
+exact(YasR _ _ s t E).
+change(Ya t key w);unfold Ya;rewrite(Ya7R _ e _(Ybg key p B)s t None E I);exact W.
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+cbn[framed_stride]in C;destruct(decide(key=name));[discriminate C|].
injection C as<-. intros st w W;rewrite(proj1 WORD_ADD_0);exact(Ya5W _ _ _ _ n st w W).
+apply Ya5D;exact C.
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5X;auto.
Qed.
End Qlm.
Module QVi.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QbA QU QcQ Qbn QQ Qa8 Qao Qkn.
Open Scope N_scope.
Import QJ Qlm.
Definition YasT(g:exp 64)body b:=let price key limit:=if limit<? dimword 64 then match framed_stride key body with|Some 1=>Some((YA(While g body)+b)*limit) |_=>None end else None in match g with Cmp Lower(Var Local key)rhs=>price key(Ya1r rhs) |Cmp Less(Var Local key)rhs=>price key(Ya0S rhs) |_=>None end.
Fixpoint framed_extra callee depth g b:option N:=match depth with O=>YaE9 YA g b|S d=>match normal_quote_using(framed_extra callee d)callee b with|Some n=>YasT g b n|None=>None end end.
Definition YasU callee depth:=normal_quote_using(framed_extra callee depth)callee.
Lemma YasV {F} (valid:prog 64 ->state 64 F ->Prop)project key guard body limit price(step:forall s q u,mapped s ->valid(While guard body)s ->child_run(While guard body)s q u ->valid q u) (next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1) (taken:forall(s:state 64 F)v,mapped s ->valid(While guard body)s ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ project w<limit) (stride:framed_stride key body=Some 1) (cost:YDP valid body price) :let p:=While guard body in YDP valid p(YA p+(YA p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-YvP project st key).
eapply N.le_trans with(m:=YA p+(YA p+price)*rank s);[|unfold rank;nia].
eapply(Yos YA guard body(fun st j=>valid p st/\ mapped st/\ j=rank st)price); [|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w&word&lt).
pose proof(YasS _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(YxL _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YI _ _ _ _ run Map)|rewrite(YxL _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma YasW {F} (valid:prog 64 ->state 64 F ->Prop)g body b extra(step:forall s q u,mapped s ->valid(While g body)s ->child_run(While g body)s q u ->valid q u) :YasT g body b=Some extra ->YDP valid body b ->YDP valid(While g body) (YA(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[YasT]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];destruct(framed_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(YasV valid w2n);[exact step| | |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1s _ _ _ U);lia].
- eapply(YasV valid YeS);[exact step| | |exact S|exact B].
+intros;apply(YO9 _ 1(Ya0S g2));lia.
+intros;eapply Ya0T;eassumption.
Qed.
Lemma YasX {F} root(start:state 64 F)callee d:Yhi root start callee ->forall p n,YasU callee d p=Some n ->YbZ root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YMu;[exact env|apply YSG].
- intros p n;apply YUL;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[framed_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(YasW(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QVi.
Module Qa5U.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QU QQ Qa8 Qao.
Open Scope N_scope.
Import QJ Qlm.
Import mlstring.
Definition YasY:=mlstring->exp 64->option N.
Definition YasZ(limits:YasY) (g:exp 64) (body:prog 64)b:=match g with Cmp Less(Var Local key)upper=>match limits key upper,framed_stride key body with|Some cap,Some 1=>if cap<? dimword 64 then Some((YA(While g body)+b)*cap)else None|_,_=>None end|_=>None end.
Fixpoint capped_extra limits callee depth g b:option N:=match depth with O=>None|S d=>match normal_quote_using(capped_extra limits callee d)callee b with|Some n=>YasZ limits g b n|None=>None end end.
Definition Yasa {F} root(start:state 64 F) (limits:YasY) (g:exp 64) (body:prog 64):=forall key upper cap,g=Cmp Less(Var Local key)upper ->limits key upper=Some cap ->forall s v,mapped s ->reached root start(While g body)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ w2n w<cap.
Fixpoint counter_ranges {F} root(start:state 64 F)limits(p:prog 64):Prop:=match p with|While g b=>Yasa root start limits g b/\counter_ranges root start limits b|Seq a b|If _ a b=>counter_ranges root start limits a/\counter_ranges root start limits b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>counter_ranges root start limits b|_=>True end.
End Qa5U.
Module Qzm.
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
Import QT Qa8 Qao QN Qbx Qbn QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QxO.
Import list.
Import QJ Qk5 Qe4 Qsx QoT Qhj Qem Qm3 Qeo.
Definition root_helpers:=List.map strlit["htab_copy";"ws_storage_root_of";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"encode_account";"cache_get_root"].
Definition Yasb:=fold_left YQm root_helpers YasA.
Definition Yasc f:=match YaI Yasb f with Some n=>Some n|None=>YaI Yams f end.
Definition account_quote:=Yda Yasc(Yh guestFn_encode_account).
Definition root_lookup f:=if bool_decide(f=strlit "encode_account")then account_quote else Yasc f.
Definition Yasd(u d w:N)f:=if bool_decide(f=strlit "mpt_set")then Some u else if bool_decide(f=strlit "mpt_root")then Some d else if bool_decide(f=strlit "mpt_from_witness")then Some w else root_lookup f.
Import Qpk.
Local Opaque YasA Yams.
Lemma Yase {F}:@Ydq F(YaI Yasb).
Proof.
unfold Yasb;refine(YaiN YQm(fun m=>@Ydq F(YaI m))root_helpers _ root_helpers YasA(fun b H=>H)YasH).
intros m f Env _;unfold YQm;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Ym4 _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YlX m f ps b sh j Env D(YaIV _ 2 Env b j Q)).
Qed.
Lemma Yasf {F}:@Ydq F Yasc.
Proof.
intros f ps p sh n D;unfold Yasc;destruct(YaI Yasb f)eqn:H;[intros[= <-];exact(Yase _ _ _ _ _ D H)|exact(Yamt _ _ _ _ _ D)].
Qed.
Local Opaque Yasc.
Lemma Yasg {F}:@Ydq F root_lookup.
Proof.
intros f ps p sh n D;unfold root_lookup;destruct(bool_decide _)eqn:E;[|exact(Yasf _ _ _ _ _ D)].
apply bool_decide_spec in E;subst;intro Q;assert(Work:@Yb1 F YA(Yh guestFn_encode_account)n)by(exact(YdY Yasc Yasf _ n Q)).
YaoS D "encode_account" guestFn_encode_account[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);(strlit "code_hash",One);(strlit "out",One)]One Work.
Qed.
Local Opaque root_lookup.
End Qzm.
