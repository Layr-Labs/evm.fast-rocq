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
Module QlE.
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
Import Qap Qaz Qa6 QuX Qek Qlk QbZ.
Import QcG Qab QbB QaZ.
Import FrameIterationWork QfR QaR.
Import Qa4.
Import Qcp QA6.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Lemma Yapk {F} (s t:state 64 F)rv j:eval s(Ybb(strlit "ev")160)=Some(ValWord(n2w 0)) ->evaluate(Yh guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->source_work YE(Yh guestFn_frame_epilogue)s=Some j ->Yj t=Yj s/\ j=11.
Proof.
intros Err E W.
cbv[Yh guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YaaY p _ _ _ _ _(fun a b v H=>YiD p eq_refl a b _ H)E W)as(mid&g&h&Choose&G&End&H& ->)end.
lazymatch type of Choose with evaluate(If ?test _ _,_)=_=>assert(Off:eval s test=Some(ValWord(n2w 0)))by(change(eval s(Cmp NotEqual(Ybb(strlit "ev")160) (Const(n2w 0)))=Some(ValWord(n2w 0)));cbn[eval]in*;rewrite Err;reflexivity)end.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite Off in Choose.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Choose.
rewrite evaluate_eqn in Choose;injection Choose as<-.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _<-.
rewrite YaR in G,H;cbn[work_layer]in G;rewrite Off in G;injection G as<-;injection H as<-;split;reflexivity.
Qed.
Definition YoT:prog 64:=match Ybo with If _(Seq _(Seq _(If _ p _)))_=>p|_=>panLang.Skip end.
Example root_finish_quote:YaEE YE 0 YoT=Some 14.
Proof. vm_compute;reflexivity. Qed.
Lemma Yapl {F} g a b(s t:state 64 F)k:eval s g=Some(ValWord(n2w 1)) ->evaluate(If g a b,s)=(None,t) ->source_work YE(If g a b)s=Some k ->exists j,evaluate(a,s)=(None,t) /\ source_work YE a s=Some j/\ k=1+operand_steps g+j.
Proof.
intros G E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
rewrite YaR in W;cbn[work_layer]in W;rewrite G in W.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E,W;rewrite<-YaR in W.
destruct(YaB YE a s)as(j&J);rewrite J in W;injection W as<-;exists j;auto.
Qed.
Lemma Yapm {F} (s t:state 64 F)k:code s=Yi ->Ya s(strlit "done")(n2w 1) ->eval s(Ybb(strlit "ev")160)=Some(ValWord(n2w 0)) ->eval s(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->evaluate(Ybo,s)=(None,t) ->source_work YE Ybo s=Some k ->k<=40/\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Err Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(Yapl _ _ _ _ _ _ On E W)as(j&Selected&J&K).
destruct(YPR _ _ _ _ _ Selected J)as(u&a&b&Skip&A&Remaining&B& ->).
rewrite evaluate_eqn in Skip;injection Skip as<-;rewrite YaR in A;injection A as<-.
destruct(YPR _ _ _ _ _ Remaining B)as(z&c&d&Epi&Cost&Branch&U& ->).
destruct(YBE _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&fin&g&Args&L&Run&G& -> & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(Yapk(set_locals ls(dec_clock s))fin rv g Err Run G)as(Data& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(R:eval start(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yj fin) (Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Ybb(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in*;rewrite R;reflexivity).
destruct(Yapl _ _ _ _ _ _ Ctl Branch U)as(h&Finish&H& ->).
assert(Cz:code start=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YEw YE 0 YoT 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+11)+(7+h))))in K;lia.
- destruct(Ya2 _ _ _ _ Finish)as(x&_&More);destruct(Ya2 _ _ _ _ More)as(y&_&Put).
destruct(YcZ _ _ _ _ Put)as(v& [= <-] & ->);apply YaT.
Qed.
Lemma Yapn {F} (s t:state 64 F)k:code s=Yi ->eval s(Ybb(strlit "ev")160)=Some(ValWord(n2w 0)) ->eval s(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->YbH s t k ->4+k<=75.
Proof.
intros C Err Root(mid&u&j&_&D&Same&Run&J&End&Which).
assert(Cm:code mid=Yi)by(change(code(Yj mid)=Yi);rewrite Same;exact C).
assert(Em:eval mid(Ybb(strlit "ev")160)=Some(ValWord(n2w 0)))by(change(eval(Yj mid) (Ybb(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Same;exact Err).
assert(Rm:eval mid(Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by(change(eval(Yj mid) (Ybb(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(Yapm mid u j Cm D Em Rm Run J);lia.
Qed.
End QlE.
Module Qng.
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
Import Qbb QT QU Qao QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 QuX QbZ.
Import Qab QaZ.
Import FrameIterationWork QfR QaR.
Import Qa4.
Import Qbf.
Import ProtectedGlobal QB0 QKD QbQ QQ.
Definition journal_key:=strlit "journal_n".
Definition journal_guard:=Cmp Lower(Var Local(strlit "snap")) (Var Global journal_key):exp 64.
Definition journal_body:=match Yh guestFn_state_restore with Seq(While _ p)_=>p|_=>panLang.Skip end.
Definition journal_tail:=match journal_body with Seq _ p=>p|_=>panLang.Skip end.
Definition Yapo f:=if bool_decide(f=strlit "htab_del")then YaYM else YaN access_leaf_table f.
Import QaO.
Definition Yapp:=695403911365791095273.
Lemma Yapq: (globals_check journal_key(routine_keeps_global journal_key 16)journal_tail,Ydp Yapo journal_body) =(true,Some Yapp).
Proof. vm_compute;reflexivity. Qed.
Lemma Yapr {F}:@Yds F Yapo.
Proof.
intros f args p sh n Fn Q;unfold Yapo in Q;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;apply(YaYO _ _ _ _ _ Fn);exact Q.
- exact(Yahf _ _ _ _ _ Fn Q).
Qed.
Definition YB2 {F} (s:state 64 F):=match FLOOKUP(locals s)(strlit "snap"),FLOOKUP(globals s)journal_key with|Some(Val(panSem.Word snap)),Some(Val(panSem.Word n))=>w2n n-w2n snap|_,_=>0 end.
Lemma Yaps {F} (s:state 64 F)v:eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->exists snap n,Ya s(strlit "snap")snap/\ FLOOKUP(globals s)journal_key=Some(ValWord n) /\ w2n snap<w2n n.
Proof.
cbn[journal_guard eval];destruct(FLOOKUP(locals s)_)as[[[snap]| | ]|]eqn:S,(FLOOKUP(globals s)_)as[[[n]| | ]|]eqn:N;try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(N.ltb_spec(w2n snap) (w2n n));intros[= <-]NZ;[|contradiction].
exists snap,n;split;[exact S|auto].
Qed.
Lemma Yapt {F} (s u:state 64 F)v:mapped s ->eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->evaluate(journal_body,s)=(None,u) ->YB2 u<YB2 s.
Proof.
intros M Guard Nz Run;destruct(Yaps _ _ Guard Nz)as(snap&n&S&N&Less).
destruct(Ya2 _ _ _ _ Run)as(mid&Dec&Restore).
assert(Post:FLOOKUP(globals mid)journal_key=Some(ValWord(n-n2w 1)%w)).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;try discriminate Dec;injection Dec as<-.
unfold journal_key;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(globals_check_sound journal_key _(@YuO F journal_key 16)journal_tail(f_equal fst Yapq)mid u _(eq_trans(evaluate_code_invariant _ _ _ _ Dec)(proj1 M))Restore)as Keep.
pose proof(Ybf(strlit "snap")journal_body eq_refl s u None Run I)as L.
unfold YB2;unfold Ya in S;rewrite Keep,L,S,Post,N.
change(w2n(n-n2w 1)%w-w2n snap<w2n n-w2n snap).
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia).
change(w2n n-1-w2n snap<w2n n-w2n snap);lia.
Qed.
Definition YEG:prog 64:=While journal_guard journal_body.
Definition Yapu n:=7+(4+Yapp)*n.
Local Opaque access_leaf_table YaN Yapo Yapp Ydp.
End Qng.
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
Import Qbb QT Qao QaB QN QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa6 QuX QbZ.
Import QcG Qab QaZ.
Import FrameIterationWork QfR QaR.
Import Qa4.
Import Qbf.
Import ProtectedGlobal Qbt QQ.
Import Qng QfA.
Import SourceSemantics Parameters.
Definition Yapv:=strlit "journal".
Definition Yapw(base n:word 64):word 64:=(base+(n-n2w 1)*n2w 32)%w.
Lemma Yapx {F} (s t:state 64 F)n:mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(journal_body,s)=(None,t) ->exists base,FLOOKUP(globals s)Yapv=Some(ValWord base) /\ FLOOKUP(globals t)Yapv=Some(ValWord base) /\ FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w) /\ ordinaryDomain(Yapw base n).
Proof.
intros M N Run;destruct(Ya2 _ _ _ _ Run)as(mid&Dec&Tail).
assert(Mid:mid=set_global journal_key(ValWord(n-n2w 1)%w)s).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as<-;reflexivity|discriminate Dec]. }
subst mid;set(st:=set_global journal_key(ValWord(n-n2w 1)%w)s)in*.
assert(Cn:FLOOKUP(globals st)journal_key=Some(ValWord(n-n2w 1)%w))by(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:FLOOKUP(globals st)Yapv=FLOOKUP(globals s)Yapv)by(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdW _ _ _ _ _ _ Tail)as(v&u&Read&Body&Last).
assert(Addr:exists base,FLOOKUP(globals s)Yapv=Some(ValWord base) /\ v=ValWord(Yapw base n)).
{ cbn[eval extra.OPT_MMAP]in Read;unfold Yapv in Cb;unfold journal_key in Cn;rewrite Cb,Cn in Read.
destruct(FLOOKUP(globals s)(strlit "journal"))as[[[base]| | ]|]eqn:R;try discriminate Read.
change(Some(ValWord(base+((n-n2w 1)*n2w 32+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
exists base;split;[exact R|reflexivity]. }
destruct Addr as(base&Base& ->).
destruct(YdW _ _ _ _ _ _ Body)as(cell&z&V&_).
assert(D:memaddrs st(Yapw base n)).
{ cbn[eval]in V;rewrite(YaT st(strlit "r") (Yapw base n))in V.
cbn[ValWord mem_load mem_load_f]in V;destruct(classical_dec _)as[Ok|Bad];try discriminate V;exact Ok. }
assert(Check:globals_check Yapv(routine_keeps_global Yapv 16)journal_tail=true)by(vm_compute;reflexivity).
pose proof(globals_check_sound Yapv _(@YuO F Yapv 16)_ Check st t _(proj1 M)Tail)as B.
pose proof(globals_check_sound journal_key _(@YuO F journal_key 16)_(f_equal fst Yapq)st t _(proj1 M)Tail)as K.
exists base;split;[exact Base|split;[rewrite B,Cb;exact Base|split;[rewrite K;exact Cn|]]].
change(memaddrs s(Yapw base n))in D;rewrite(proj2 M)in D;exact D.
Qed.
Definition Yapy(p:word 64):=let x:=w2n p in if(sourceBase<=?x) && (x+8<=?heapEnd)then 2+(x-sourceBase)/32 else 1.
Definition Yapz {F} (s:state 64 F):=match FLOOKUP(globals s)Yapv,FLOOKUP(globals s)journal_key with|Some(Val(panSem.Word base)),Some(Val(panSem.Word n))=>Yapy(Yapw base n) |_,_=>1 end.
Lemma Yaq0 base n:ordinaryDomain(Yapw base n) ->Yapy(Yapw base(n-n2w 1)%w)<Yapy(Yapw base n).
Proof.
intro D;pose proof(YCD _ D)as(Lo&Hi).
assert(Next:Yapw base(n-n2w 1)%w=(Yapw base n-n2w 32)%w)by(unfold Yapw;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
assert(Above:32<=w2n(Yapw base n))by(change(2701131776<=w2n(Yapw base n))in Lo;lia).
unfold Yapy;rewrite Next,word_sub_w2n by(apply WORD_LS;exact Above).
change(w2n(n2w 32:word 64))with 32.
rewrite(proj2(N.leb_le _ _)Lo),(proj2(N.leb_le _ _)Hi).
destruct(N.leb_spec sourceBase(w2n(Yapw base n)-32)),(N.leb_spec(w2n(Yapw base n)-32+8)heapEnd);cbn[andb];try lia.
Qed.
Lemma Yaq1 {F} (s:state 64 F):Yapz s<=972029937.
Proof.
unfold Yapz;destruct(FLOOKUP(globals s)Yapv)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold Yapy;destruct(N.leb_spec sourceBase(w2n(Yapw base n))),(N.leb_spec(w2n(Yapw base n)+8)heapEnd);cbn[andb];try lia.
change(2701131776<=w2n(Yapw base n))in H;change(w2n(Yapw base n)+8<=33806089704)in H0;unfold sourceBase;lia.
Qed.
Lemma Yaq2 {F} (s t:state 64 F)v:mapped s ->eval s journal_guard=Some(ValWord v) ->v<>n2w 0 ->evaluate(journal_body,s)=(None,t) ->Yapz t<Yapz s.
Proof.
intros M Guard Nz Run;destruct(Yaps _ _ Guard Nz)as(_&n&_&N&_).
destruct(Yapx s t n M N Run)as(base&B&B' &N' &Cell).
unfold Yapz;rewrite B,B',N,N';apply Yaq0,Cell.
Qed.
Lemma Yaq3 {F} (s:state 64 F):0<Yapz s.
Proof.
unfold Yapz;destruct(FLOOKUP(globals s)Yapv)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold Yapy;destruct(_&&_)%bool;lia.
Qed.
Local Opaque Yapp Yapo Ydp.
Lemma Yaq4 {F} (s t:state 64 F)r k:mapped s ->evaluate(YEG,s)=(r,t) ->r<>Some TimeOut ->source_work YE YEG s=Some k ->k<=4+(4+Yapp)*Yapz s.
Proof.
intros M E Good W;refine(Yn7 YE journal_guard journal_body(fun st n=>mapped st/\ n=Yapz st)Yapp _(Yapz s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros j J;exact(Yeg _ Yapr _ _(f_equal snd Yapq) (dec_clock st)res u j Map Run Nt J).
- destruct res as[res|];[destruct res|];try exact(Yaq3 st).
+exfalso;exact(YiD journal_body eq_refl(dec_clock st)u _ Run).
+exists(Yapz u);split;[exact(Yaq2(dec_clock st)u v Map Guard Nz Run)|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
Qed.
Definition Yaq5:=Yapu 972029937.
Lemma Yaq6 {F}:@Yb7 F YE(Yh guestFn_state_restore)Yaq5.
Proof.
intros s r t k M E Good W;change(evaluate(Seq YEG(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YE(Seq YEG(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaR in W;cbn[work_layer]in W;destruct(evaluate(YEG,s))as[[res|]u]eqn:Loop in E,W.
all:pose proof(N.mul_le_mono_l _ _(4+Yapp) (Yaq1 s))as Cap.
- injection E as<- <-;rewrite<-YaR in W;destruct(YaB YE YEG s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Yaq4 _ _ _ _ M Loop Good J);change(1+j<=7+(4+Yapp)*972029937);lia.
- rewrite<-YaR in W;destruct(YaB YE YEG s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Yaq4 _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+Yapp)*972029937);lia.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 QuX QbZ.
Import Qab.
Import FrameIterationWork QfR QaR.
Import Qa4.
Import Qbf.
Import ProtectedGlobal QB0 QbQ.
Import Qa5C Qmg.
Definition Yaq7:=List.map strlit[
"refill_frame_state_gas";"frame_halt";"charge_state_gas";"jset";"acct_copy";
"set_account";"htab_item";"htab_del";"jdel";"destroy_storage";
"destroy_account";"modify_state_commit";"set_code";"create_finish";"incorporate_child_on_error";
"min";"credit_state_gas_refund";"set_retdata";"lst_push";"log_append";
"htab_union_into";"incorporate_child_on_success";"address_to_u256";"frame_mem_release";"frame_exception";
"frame_epilogue"].
Definition Yaq8:=access_leaf_table|+ (strlit "state_restore",Yaq5).
Definition Yaq9:=List.fold_left Yu6 Yaq7 Yaq8.
Definition YaqA repair:=Yaq9|+ (strlit "rollback_child_access",repair).
Definition YaqB repair:=Ydp(YaN(YaqA repair)) (Yh guestFn_finish_child).
Import Qex.
Local Opaque access_leaf_table YaN Yaq5 Yu6 Ydp.
Local Opaque Yaq9.
End Qa5D.
Module QrG.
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
Import Qa6 QuX QbZ.
Import Qab.
Import FrameIterationWork QfR QaR.
Import Qa4.
Import Qbf.
Import ProtectedGlobal QbQ.
Import Qa5D QJ Qex.
Local Opaque Yaq9 Ydp Yi Yh.
Lemma Y4w {F} root(start:state 64 F)m f ps p sh n:YhX root start(YaN m) ->FLOOKUP Yi f=Some(ps,(p,sh)) ->YbY root start p n ->YhX root start(YaN(m|+ (f,n))).
Proof.
intros Env Fn Budget name args body ret price D Q;unfold YaN in Q;rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[->|Dif];[rewrite Fn in D;injection D as _<- _;injection Q as<-;exact Budget|exact(Env _ _ _ _ _ D Q)].
Qed.
Local Opaque YaN.
End QrG.
Module QXa.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QT QN QbQ Qbf Qa5B QJ QrG Q7i.
Open Scope N_scope.
Import panLang.
Definition YaqC base first p second q n:=let m:=base|+ (first,n)in match Ydp(YaN m)p with|Some j=>Ydp(YaN(m|+ (second,j)))q|None=>None end.
Lemma YaqD {F} root(s:state 64 F)base pre_name params body ret name ps p rt q n cap:YhX root s(YaN base) ->FLOOKUP Yi pre_name=Some(params,(body,ret)) ->YbY root s body n ->FLOOKUP Yi name=Some(ps,(p,rt)) ->YaqC base pre_name p name q n=Some cap ->YbY root s q cap.
Proof.
intros Base D Paid L;unfold YaqC;set(m:=base|+ (pre_name,n)).
assert(M:YhX root s(YaN m))by exact(Y4w root s base pre_name params body ret n Base D Paid).
destruct(Ydp(YaN m)p)as[j|]eqn:P;[|discriminate].
intro Q;pose proof(YMX root s _ _ M p j(YSD p)P)as Pj.
pose proof(Y4w root s m name ps p rt j M L Pj)as Env.
exact(YMX root s _ _ Env q cap(YSD q)Q).
Qed.
Abbreviation entry_quote:= (YaqC YahY(strlit "run_precompile") (Yh guestFn_frame_prologue) (strlit "frame_prologue") (Yh guestFn_frame_start)).
Example startup_lookups:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yh guestFn_run_precompile,One)) /\ FLOOKUP Yi(strlit "frame_prologue")=Some([],(Yh guestFn_frame_prologue,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma YaqE {F} root(s:state 64 F):YhX root s(YaN YahY).
Proof. intros f ps p sh price Fn Price;apply Ydy;exact(@YahZ F _ _ _ _ _ Fn Price). Qed.
Definition YaqF {F} root(s:state 64 F)pre cap(paid:YbY root s(Yh guestFn_run_precompile)pre):entry_quote pre=Some cap ->YbY root s(Yh guestFn_frame_start)cap:=YaqD root s YahY(strlit "run_precompile") [(strlit "idx",One)] (Yh guestFn_run_precompile)One(strlit "frame_prologue") [] (Yh guestFn_frame_prologue)One(Yh guestFn_frame_start)pre cap(YaqE root s) (proj1 startup_lookups)paid(proj2 startup_lookups).
Local Opaque YaqC Yi YahY Yh.
End QXa.
Module Qxe.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QbR QU QcW Qdx Qa0t Qbt QQ Qbf Qap.
Open Scope N_scope.
Import QJ QfO.
Lemma YaqG {F} (valid:prog 64 ->state 64 F ->Prop)project key guard body limit price(step:forall s q u,mapped s ->valid(While guard body)s ->child_run(While guard body)s q u ->valid q u) (next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1) (taken:forall(s:state 64 F)v,mapped s ->valid(While guard body)s ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ project w<limit) (stride:nested_stride key body=Some 1) (cost:YCV valid body price) :let p:=While guard body in YCV valid p(YE p+(YE p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-Yva project st key).
eapply N.le_trans with(m:=YE p+(YE p+price)*rank s);[|unfold rank;nia].
eapply(Yn7 YE guard body(fun st j=>valid p st/\ mapped st/\ j=rank st)price); [|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w&word&lt).
pose proof(Yhx _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(Yxd _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YI _ _ _ _ run Map)|rewrite(Yxd _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma YaqH {F} (valid:prog 64 ->state 64 F ->Prop)g body b extra(step:forall s q u,mapped s ->valid(While g body)s ->child_run(While g body)s q u ->valid q u) :YaE7 YE g body b=Some extra ->YCV valid body b ->YCV valid(While g body) (YE(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[YaE7]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(YaqG valid w2n);[exact step| | |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1r _ _ _ U);lia].
- eapply(YaqG valid YeQ);[exact step| | |exact S|exact B].
+intros;apply(YO0 _ 1(Y83 g2));lia.
+intros;eapply Ya0S;eassumption.
Qed.
Lemma YQ3 {F} root(start:state 64 F)callee d:YhX root start callee ->forall p n,YmB callee d p=Some n ->YbY root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YMX;[exact env|apply YSD].
- intros p n;apply YVZ;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(YaqH(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Qxe.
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
Import QN Qbf QbR Qbt Qap QT.
Open Scope N_scope.
Import asm.
Import Qa1N Qa1P.
Definition YaqI:=normal_quote_using(division_loop_extra 2)YaIq(Yh guestFn_bn_divmnu).
Lemma YaqJ {F}:@loop_obligations(division_loop_extra 2)F(Yh guestFn_bn_divmnu).
Proof. cbv[Yh guestFn_bn_divmnu body];division_obligations. Qed.
Theorem YaqK {F} n:YaqI=Some n -> @Yb7 F YE(Yh guestFn_bn_divmnu)n.
Proof. apply YBK;[apply YaIr|apply YaqJ]. Qed.
Definition YaqL:=43556142965880123370332700395151978135777.
Example checked_bn_division:YaqI=Some YaqL.
Proof. vm_compute;reflexivity. Qed.
Import Qpn QbQ.
Definition YaqM(m:YoJ):=m|+ (strlit "bn_divmnu",YaqL).
Lemma YaqN {F} m:@Yds F(YaN m) -> @Yds F(YaN(YaqM m)).
Proof.
intro Env;assert(D:FLOOKUP Yi(strlit "bn_divmnu")=Some(List.map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n";"un";"vn"],(Yh guestFn_bn_divmnu,One)))by(vm_compute;reflexivity).
exact(@Ylu F m _ _ _ _ _ Env D(@YaqK F _ checked_bn_division)).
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
Import Qft QN Qa2p.
Local Opaque Yi evaluate.
Import Qj4 Qa2r Qa1y Qa1a Qa1z.
Definition YaqO {F} (s:state 64 F)k n:=exists a b c d e f,Yi0 s k[a;b;c;d;e;f] /\ limbs_value[a;b;c;d;e;f]=n.
Definition limb_args k j:=[Var Local k;Var Local j]:list(exp 64).
Definition YaqP {F} fn(pred:N->N->v 64->Prop):=forall(s:state 64 F)k j a b args p ls sh ret t,code s=Yi ->YaqO s k a ->YaqO s j b ->extra.OPT_MMAP(eval s)(limb_args k j)=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->pred a b ret.
Lemma YaqQ {F} fn p sh(pred:N->N->v 64->Prop):FLOOKUP Yi fn=Some([(strlit "a",YUU);(strlit "b",YUU)],(p,sh)) -> (forall(entry t:state 64 F)a b c d e f i j k l m n ret,Yi0 entry(strlit "a") [a;b;c;d;e;f] ->Yi0 entry(strlit "b") [i;j;k;l;m;n] ->evaluate(p,entry)=(Some(panSem.Return ret),t) ->pred(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;n])ret) -> @YaqP F fn pred.
Proof.
intros D spec s k j x y args q ls shape ret t Code(a&b&c&d&e&f&X& <-) (i&h&z&l&m&n&Y& <-)A L E.
unfold Yi0 in X,Y;cbn[limb_args extra.OPT_MMAP eval]in A;rewrite X,Y in A;injection A as<-.
change(lookup_code(code s)fn[six a b c d e f;six i h z l m n]=Some(q,(ls,shape)))in L.
rewrite Code,(YaWH _ _ _ a b c d e f i h z l m n D)in L;injection L as<- <- <-.
eapply spec;[| |exact E];unfold Yi0,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaqR {F}:@YaqP F(strlit "bls_fp_lt_raw") (fun a b v=>v=ValWord(YSy(a<?b))).
Proof.
eapply YaqQ with(p:=Yh guestFn_bls_fp_lt_raw)(sh:=One);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E;rewrite(YaOn _ _ _ _ _ _ _ _ _ _ _ _ _ X Y)in E;now injection E.
Qed.
Lemma YaqS xs ys c rs k:subtraction_chain xs ys c rs k ->List.length rs=List.length xs.
Proof. intro C;induction C;cbn;congruence. Qed.
Lemma YaqT {F}:@YaqP F(strlit "bls_fp_sub_raw") (fun x y v=>y<=x ->exists a b c d e f k,v=packed[a;b;c;d;e;f;k] /\ limbs_value[a;b;c;d;e;f]=x-y).
Proof.
eapply YaqQ with(p:=Yh guestFn_bls_fp_sub_raw)(sh:=YaWF);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E Order.
destruct(YaLj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y E)as(rs&carry&chain& ->).
destruct(YaLa _ _ _ _ chain Order)as[V _];pose proof(YaqS _ _ _ _ _ chain)as Len.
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
Import Qa21 Qa1y Qa26 Qa27 Qj4 Qft QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Definition r_key:=strlit "r".
Definition c_key:=strlit "c".
Definition YaqU:exp 64:=panLang.RStruct(List.map(fun w=>panLang.Const w)YaQG).
Definition YaqV:=[Var Local r_key;YaqU].
Lemma YaqW {F} (s:state 64 F)a b c d fn body shape args p ls sh:code s=Yi ->Yi0 s r_key[a;b;c;d] ->FLOOKUP Yi fn=Some(YaP4,(body,shape)) ->extra.OPT_MMAP(eval s)YaqV=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->let entry:=set_locals ls(dec_clock s)in p=body/\ Yi0 entry(strlit "a") [a;b;c;d] /\ Yi0 entry(strlit "b")YaQG.
Proof.
intros Code R D A L entry;unfold Yi0 in R;cbn[YaqV extra.OPT_MMAP eval]in A;rewrite R in A;injection A as<-.
rewrite Code in L;change(lookup_code Yi fn[quad a b c d;quad(n2w 18446744073709551615) (n2w 4294967295) (n2w 0) (n2w 18446744069414584321)]=Some(p,(ls,sh)))in L.
rewrite(YaM6 fn(strlit "a") (strlit "b")body shape _ _ _ _ _ _ _ _ ltac:(discriminate)D)in L.
injection L as<- <- <-;split;[reflexivity|];split;unfold entry,Yi0,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import asm.
Definition sa:=strlit "sa".
Definition YaqX:prog 64:=Seq(Assign Local r_key(panLang.RStruct[YSE sa 0;YSE sa 1;YSE sa 2;YSE sa 3])) (Assign Local c_key(Op Add[Var Local c_key;YSE sa 4])).
Definition YaqY:=DecCall sa(Comb[One;One;One;One;One]) (strlit "u256_add_carry")YaqV YaqX.
Lemma YaqZ {F} (s t:state 64 F)w a b c d k:Yi0 s sa[a;b;c;d;k] ->Ya s c_key w ->evaluate(YaqX,s)=(None,t) ->Yi0 t r_key[a;b;c;d] /\ Ya t c_key(w+k)%w.
Proof.
intros A W E;unfold Yi0 in A;unfold YaqX in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval extra.OPT_MMAP YSE]in E;rewrite A in E;cbn in E.
destruct(is_valid_value _ _ _ _)eqn:V;[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP YSE set_kvar set_var set_locals locals]in E;rewrite !FLOOKUP_UPDATE in E.
change(FLOOKUP(locals s)c_key=Some(ValWord w))in W.
rewrite W,A in E;cbn in E;match type of E with context[if ?z then _ else _]=>destruct z end;[|discriminate E].
injection E as<-;unfold Yi0,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|].
change(Some(ValWord(w+(k+n2w 0))%w)=Some(ValWord(w+k)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition debt(w:word 64):=if w2n w=?0 then 0 else radix-w2n w.
Lemma Yaqa w k:0<w2n w ->w2n k<=1 ->debt(w+k)%w=debt w-w2n k.
Proof.
intros NZ C;unfold debt,word_add;rewrite w2n_n2w;change(dimword 64)with radix.
pose proof(w2n_lt w)as B;change(w2n w<radix)in B.
assert(L:(w2n w=?0)=false)by(apply N.eqb_neq;lia);rewrite L.
destruct(N.eq_dec(w2n w+w2n k)radix)as[Eq|Ne].
- rewrite Eq,N.Div0.mod_same;change(0=radix-w2n w-w2n k);lia.
- rewrite N.mod_small by lia;assert(P:(w2n w+w2n k=?0)=false)by(apply N.eqb_neq;lia);rewrite P;lia.
Qed.
Lemma Yaqb {F} (s t:state 64 F)a b c d w:code s=Yi ->Yi0 s r_key[a;b;c;d] ->Ya s c_key w ->0<w2n w ->evaluate(YaqY,s)=(None,t) ->exists i j k l w',Yi0 t r_key[i;j;k;l] /\ Ya t c_key w' /\ 2*debt w'+YaQC YVY YaQH(limbs_value[i;j;k;l]) <2*debt w+YaQC YVY YaQH(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
assert(D:FLOOKUP Yi(strlit "u256_add_carry")=Some(YaP4,(Yh guestFn_u256_add_carry,Comb[One;One;One;One;One])))by(vm_compute;reflexivity).
destruct(YaqW _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> &X&Y).
destruct(YaQL _ a b c d _ _ _ _ X Y)as(i&j&k&l&carry&Result&Small&Balance).
rewrite Run in Result;injection Result as ->.
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in*.
assert(V:Yi0 entry sa[i;j;k;l;carry])by(unfold entry,Yi0;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(YaqZ entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold Yi0;rewrite End,FLOOKUP_pan_res_var_thm;exact R'|].
split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;exact C'|].
rewrite(Yaqa w carry NZ Small);destruct YaQI as(P&M&Half).
eapply YaQE;try eassumption.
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
Import Qa1d Qa1e Qa26.
Local Opaque evaluate.
Import lemmas.
Import Qa21 Qa1y Qa26 Qj4 Qft QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5G.
Import asm.
Definition ltp:=strlit "ltp".
Definition Yaqc:prog 64:=Seq(panLang.Call(Some(Some(Local,r_key),None)) (strlit "u256_sub")YaqV) (Assign Local c_key(Op Sub[Var Local c_key;Var Local ltp])).
Definition Yaqd:=DecCall ltp One(strlit "u256_lt")YaqV Yaqc.
Lemma Yaqe {F} (s t:state 64 F)a b c d w:code s=Yi ->Yi0 s r_key[a;b;c;d] ->Ya s c_key w ->0<w2n w ->evaluate(Yaqd,s)=(None,t) ->exists i j k l w',Yi0 t r_key[i;j;k;l] /\ Ya t c_key w' /\ 2*w2n w'+YaQD YaQH(limbs_value[i;j;k;l]) <2*w2n w+YaQD YaQH(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
assert(D:FLOOKUP Yi(strlit "u256_lt")=Some(YaP4,(Yh guestFn_u256_lt,One)))by(vm_compute;reflexivity).
destruct(YaqW _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> &X&Y).
rewrite(YaOm _ _ _ _ _ _ _ _ _ X Y)in Run;injection Run as<- <-.
set(flag:=YSy(limbs_value[a;b;c;d]<?YaQH)).
change(evaluate(Yaqc,set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))) )=(None,v))in Tail.
set(entry:=set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))))in*.
unfold Yaqc in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
destruct(YaMW _ _ _ _ _ Sub)as(args' &p' &ls' &sh' &res&last&A' &L' &Body&Loc).
assert(R':Yi0 entry r_key[a;b;c;d])by(unfold entry,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Ds:FLOOKUP Yi(strlit "u256_sub")=Some(YaP4,(Yh guestFn_u256_sub,Yht)))by(vm_compute;reflexivity).
destruct(YaqW entry _ _ _ _ _ _ _ _ _ _ _ Code R' Ds A' L')as(-> &X' &Y').
destruct(YaQJ _ _ _ _ _ _ _ _ X' Y' Body NZ)as(rs&Out&Lower).
destruct(YaMR _ _ _ Body)as(i&j&k&l& ->).
assert(rs=[i;j;k;l])as ->by(apply YaP6;symmetry;exact Out).
assert(W:Ya mid c_key w)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact C).
assert(B:Ya mid ltp flag)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail;unfold Ya in B,W;rewrite W,B in Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as<-;exists i,j,k,l,(w-flag)%w;split.
- unfold Yi0;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Bnd:w2n flag<=w2n w)by(unfold flag,YSy;destruct(_<? _);change(1<=w2n w) ||change(0<=w2n w);lia).
rewrite word_sub_w2n by(apply WORD_LS;exact Bnd).
unfold flag,YSy;destruct(limbs_value[a;b;c;d]<?YaQH)eqn:Test;cbn zeta in Lower;rewrite Test in Lower;exact Lower.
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
Import QT Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import lemmas.
Import Qa1y Qj4 Qft QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5G.
Import asm.
Import Qa5H.
Lemma Yaqf {F} (s t:state 64 F)w:evaluate(Yh guestFn_u256_add_carry,s)=(Some(panSem.Return w),t) ->exists a b c d k,w=packed[a;b;c;d;k].
Proof.
intro E;pose proof(YaLb(Yh guestFn_u256_add_carry)eq_refl s t w E)as Q.
cbn[Yh guestFn_u256_add_carry body]in Q;fold YaLc in Q.
do 4(let lo:=fresh "lo" in let hi:=fresh "hi" in apply YaMP in Q;destruct Q as(lo&hi&Q)).
cbn[row_result eval extra.OPT_MMAP YaLd set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;injection Q as<-;do 5 eexists;reflexivity.
Qed.
Definition ready {F} (s:state 64 F):=exists a b c d w,Yi0 s r_key[a;b;c;d] /\ Ya s c_key w.
Lemma Yaqg {F} (s t:state 64 F)w:code s=Yi ->Ya s c_key w ->evaluate(YaqY,s)=(None,t) ->ready t.
Proof.
intros Code C E;destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
unfold lookup_code in L;rewrite Code,YaMB in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
destruct(Yaqf _ _ _ Run)as(i&j&k&l&carry& ->).
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in*.
assert(V:Yi0 entry sa[i;j;k;l;carry])by(unfold entry,Yi0;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(YaqZ entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold Yi0|unfold Ya];rewrite End,FLOOKUP_pan_res_var_thm;assumption.
Qed.
Lemma Yaqh {F} (s t:state 64 F)w:code s=Yi ->Ya s c_key w ->evaluate(Yaqd,s)=(None,t) ->ready t.
Proof.
intros Code C E;destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&v&A&L&Run&Tail&End).
set(entry:=set_var ltp ret(set_locals(locals s)u))in*.
unfold Yaqc in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
assert(Cm:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code).
destruct(YaMX _ _ _ _ _ YaMV Cm Sub)as(i&j&k&l&R).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail.
destruct(FLOOKUP(locals mid)c_key)as[[[cw]| | ]|];try discriminate Tail;destruct(FLOOKUP(locals mid)ltp)as[[[fw]| | ]|];try discriminate Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as<-;exists i,j,k,l,(cw-fw)%w;split.
- unfold Yi0;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R.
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
Import Qa1d Qa1e Qa26.
Local Opaque evaluate.
Import lemmas.
Import Qa1y Qa26 Qj4 QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qa5G.
Import asm.
Import Qa5H Qa5I Qbt Qap QQ QkH.
Definition YZy(negative:bool) :exp 64:=let z:=panLang.Const(n2w 0)in let c:=Var Local c_key in if negative then Cmp Less c z else Cmp Less z c.
Lemma Yaqi {F} neg(s:state 64 F)v:eval s(YZy neg)=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s c_key w/\ 0<w2n w.
Proof.
destruct neg;cbn[YZy eval];destruct(FLOOKUP(locals s)c_key)as[[[w]| | ]|]eqn:W;try discriminate;intros[= <-]NZ;exists w;split;try exact W;destruct(N.eq_dec(w2n w)0)as[Z|];try lia.
all:assert(w=n2w 0)as ->by(apply word_eq_w2n;exact Z);contradiction NZ;reflexivity.
Qed.
Definition YHf(negative:bool):=if negative then YaqY else Yaqd.
Definition Y7A(negative:bool) (w:word 64)r:=if negative then 2*debt w+YaQC YVY YaQH r else 2*w2n w+YaQD YaQH r.
Definition Yaqj:=2*radix+3.
Lemma Yaqk neg w r:1+Y7A neg w r<Yaqj.
Proof.
unfold Yaqj,Y7A,debt,YaQC,YaQD;pose proof(w2n_lt w)as B;change(w2n w<radix)in B;destruct neg,(w2n w=?0),(r<?YVY-YaQH),(r<?YaQH);lia.
Qed.
Definition Yaql {F} neg(s:state 64 F)n:=mapped s/\ (n=Yaqj \/exists a b c d w,Yi0 s r_key[a;b;c;d] /\ Ya s c_key w/\ n=1+Y7A neg w(limbs_value[a;b;c;d])).
Theorem Yaqm {F} neg price: @Yb7 F YE(YHf neg)price ->let loop:=While(YZy neg) (YHf neg)in @Yb7 F YE loop(YE loop+(YE loop+price)*Yaqj).
Proof.
intros Paid loop s r t k Map Run Ok Work.
eapply(Yn7 YE _ _(Yaql neg)price);[|exact(conj Map(or_introl eq_refl))|exact Run|exact Ok|exact Work].
intros st n v out u[M I]G NZ Clock E good;split;[intro h;exact(Paid(dec_clock st)out u h M E good)|].
destruct(Yaqi _ _ _ G NZ)as(w&W&Pos).
assert(Npos:0<n)by(destruct I as[->|(a&b&c&d&cw&R&C& ->)];[unfold Yaqj|];lia).
destruct out as[out|];[destruct out|];try exact Npos.
- exfalso;apply(YE5(YHf neg)ltac:(destruct neg;reflexivity)_ _ E).
- assert(M':mapped u)by exact(YI _ _ _ _ E(M:mapped(dec_clock st))).
destruct I as[->|(a&b&c&d&cw&R&C& ->)].
+assert(V:ready u)by(destruct neg;[exact(Yaqg(dec_clock st)u _(proj1 M)W E)|exact(Yaqh(dec_clock st)u _(proj1 M)W E)]).
destruct V as(i&j&k' &l&w' &Rt&Wt).
exists(1+Y7A neg w' (limbs_value[i;j;k';l]));split;[apply Yaqk|split;[exact M'|right;do 5 eexists;eauto]].
+assert(cw=w)as ->by(unfold Ya in C,W;rewrite C in W;now injection W).
assert(D:exists i j k' l w',Yi0 u r_key[i;j;k';l] /\ Ya u c_key w' /\ Y7A neg w' (limbs_value[i;j;k';l])<Y7A neg w(limbs_value[a;b;c;d])).
{ destruct neg;[exact(Yaqb(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)|exact(Yaqe(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)]. }
destruct D as(i&j&k' &l&w' &Rt&Wt&Lt).
exists(1+Y7A neg w' (limbs_value[i;j;k';l]));split;[lia|split;[exact M'|right;do 5 eexists;eauto]].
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
Import QT Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d QN Qft Qj4 Qa1y Qa1a Qa21 Qa1z Qap Qbt Qa1c.
Local Opaque evaluate Yi.
Import Qa2j Qmg Qpn Qbf Qa2m Qa2s Qa5J QbQ Qbt Qap.
Definition Yaqn:=Yu6 YaW8(strlit "p256_fp_reduce").
Definition Yaqo c(g:exp 64)b:=option_map(fun cost=>(YE(While g b)+cost)*Yaqj) (Ydp c b).
Definition reduction_tail d:=let p:=Yh d in suffix_at(YaWd p)p.
Definition Yaqp c d:=let p:=Yh d in YnW(prefix_price c(YaWd p)p) (normal_quote_using(Yaqo c)c(reduction_tail d)).
Lemma Yaqq {F} c neg n: @Yds F c ->Yaqo c(YZy neg) (YHf neg)=Some n -> @Yb7 F YE(While(YZy neg) (YHf neg)) (YE(While(YZy neg) (YHf neg))+n).
Proof.
intros env;unfold Yaqo;destruct(Ydp c(YHf neg))as[price|]eqn:Q;[|discriminate].
intros[= <-];exact(Yaqm neg price(@Yeg F _ env _ _ Q)).
Qed.
Lemma Yaqr {F} c d n: @Yds F c -> (d=guestFn_p256_fp_mul \/d=guestFn_p256_fp_sqr) ->Yaqp c d=Some n -> @Yb7 F YE(Yh d)n.
Proof.
intros env choice;unfold Yaqp;destruct(prefix_price c _ _)as[a|]eqn:A,(normal_quote_using _ _ _)as[b|]eqn:B;try discriminate.
intros[= <-];apply(@prefix_price_sound F _ env _ _ _ A b).
refine(@YBK F _ _ env _ _ _ B).
destruct choice as[->| ->].
all:repeat split;first[exact(@Yaqq F c true _ env)|exact(@Yaqq F c false _ env)|intro q;first[exact(@Yaqq F c true q env)|exact(@Yaqq F c false q env)]].
Qed.
Definition Yaqs:=9112691572412518501134.
Definition Yaqt:=9112691572412518500836.
Example checked_reduction_prices: (Yaqp(YaN Yaqn)guestFn_p256_fp_mul,Yaqp(YaN Yaqn)guestFn_p256_fp_sqr)= (Some Yaqs,Some Yaqt).
Proof. vm_compute;reflexivity. Qed.
Import Qft Qa21.
Definition Yaqu:=Yaqn|+ (strlit "p256_fp_mul",Yaqs) |+ (strlit "p256_fp_sqr",Yaqt).
Local Opaque YaW8 Yaqp YaN.
Lemma Yaqv {F} : @Yds F(YaN Yaqu).
Proof.
assert(env:@Yds F(YaN Yaqn))by(apply YKD,YaW9).
assert(M:FLOOKUP Yi(strlit "p256_fp_mul")=Some(YaP4,(Yh guestFn_p256_fp_mul,Yht)))by(vm_compute;reflexivity).
assert(S:FLOOKUP Yi(strlit "p256_fp_sqr")=Some([(strlit "a",Yht)],(Yh guestFn_p256_fp_sqr,Yht)))by(vm_compute;reflexivity).
pose proof(@Ylu F Yaqn _ _ _ _ _ env M(@Yaqr F _ _ _ env(or_introl eq_refl) (f_equal fst checked_reduction_prices)))as mid.
exact(@Ylu F _ _ _ _ _ _ mid S(@Yaqr F _ _ _ env(or_intror eq_refl) (f_equal snd checked_reduction_prices))).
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
Import QT Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d QN Qj4 Qa1y Qa1a Qa1z Qa1c.
Local Opaque evaluate Yi.
Import Qa2j Qmg QbQ Qbr QJ1 Qbf Qa5K.
Definition Yaqw:=List.fold_left Yu6(List.map strlit["p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_set_infinity";"p256_set_affine";"p256_ec_double";"p256_ec_add_affine"])Yaqu.
Definition Yaqx:=List.fold_left Yu6(List.map strlit["p256_verify";"pre_p256verify"]) (YaKW Yaqw(strlit "p256_ec_mul2")).
Lemma Yaqy {F} : @Yds F(YaN Yaqx).
Proof.
apply(Ypn Yu6(fun t=>@Yds F(YaN t)) (@YKD F)).
apply YaKX,(Ypn Yu6(fun t=>@Yds F(YaN t)) (@YKD F)),Yaqv.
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
Import Qa1d Qa1e.
Local Opaque evaluate.
Import QN.
Local Opaque Yi evaluate.
Import QQ Qa2q Qbt Qbf Qaz Qap Qb4 Qa1y Qa1z.
Definition Yaqz key aux:=While(YaLo key) (YaWU key aux).
Definition Yar0:list(word 64):=[n2w 0;n2w 0;n2w 0;n2w 0;n2w 0;n2w 0].
Lemma Yar1 a b c d e f:limbs_value[a;b;c;d;e;f]=0 -> [a;b;c;d;e;f]=Yar0.
Proof. cbn[limbs_value];intro Z;unfold Yar0;repeat f_equal;apply word_eq_w2n;match goal with|- w2n ?w=_=>change(w2n w=0);lia end. Qed.
Lemma Yar2 {F} key aux(s:state 64 F) :key<>aux ->code s=Yi ->Yi0 s key Yar0 ->YaWR s aux ->fst(evaluate(Yaqz key aux,s))=Some TimeOut.
Proof.
intros D;remember(clock s)as n eqn:Eq;revert s Eq;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros st Eq Code A X.
assert(G:eval st(YaLo key)=Some(ValWord(n2w 1)))by(unfold Yi0 in A;cbn[YaLo YSE eval extra.OPT_MMAP];rewrite A;reflexivity).
unfold Yaqz;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
destruct(clock st=?0)eqn:T;[reflexivity|];apply N.eqb_neq in T;rewrite fix_clock_evaluate.
destruct(evaluate(YaWU key aux,dec_clock st))as[r u]eqn:Run.
destruct(classical_dec(r=Some TimeOut))as[->|Ok];[reflexivity|].
destruct(YaWV(dec_clock st)u _ _ _ _ _ _ _ _ _ D Code A X Run Ok)as(-> &Z&Y&_).
pose proof(evaluate_clock _ _ _ _ Run)as Bound;cbn[dec_clock set_clock clock]in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)Z Y).
Qed.
Lemma Yar3 {F} (s:state 64 F)key a b c d e f:Yi0 s key[a;b;c;d;e;f] ->eval s(YaLo key)=Some(ValWord(YSy(N.even(limbs_value[a;b;c;d;e;f])))).
Proof.
intro H;unfold Yi0 in H;cbn[YaLo YSE eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(if bool_decide(word_and a(n2w 1)=n2w 0)then n2w 1 else n2w 0))=Some(ValWord(YSy(N.even(limbs_value[a;b;c;d;e;f]))))).
change(limbs_value[a;b;c;d;e;f])with(w2n a+18446744073709551616*limbs_value[b;c;d;e;f]).
rewrite N.even_add,N.even_mul;change(N.even 18446744073709551616)with true;rewrite Bool.orb_true_l.
assert(Mask:word_and a(n2w 1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change(n2w(N.land(w2n a)1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64);destruct(w2n a)as[|[p|p|]];reflexivity. }
rewrite Mask;destruct(N.even(w2n a));reflexivity.
Qed.
Definition Yar4 {F} key aux(s:state 64 F)n:=mapped s/\ YaWR s aux/\ exists a b c d e f,Yi0 s key[a;b;c;d;e;f] /\ 0<limbs_value[a;b;c;d;e;f] /\ n=N.log2(limbs_value[a;b;c;d;e;f]).
Lemma Yar5 {F} key aux price:key<>aux -> @Yb7 F YE(YaWU key aux)price ->forall(s:state 64 F)r t k n,Yar4 key aux s n ->evaluate(Yaqz key aux,s)=(r,t) ->r<>Some TimeOut ->source_work YE(Yaqz key aux)s=Some k ->k<=YE(Yaqz key aux)+(YE(Yaqz key aux)+price)*n.
Proof.
intros D Paid s r t k n I E nt W;eapply(Yn7 YE _ _(Yar4 key aux)price);[|exact I|exact E|exact nt|exact W].
intros st z v o u(M&X&a&b&c&d&e&f&A&P& ->)G NZ Clock B ok.
split;[intro h;exact(Paid(dec_clock st)_ _ h M B ok)|].
destruct(YaWV(dec_clock st)u key aux _ _ _ _ _ _ _ D(proj1 M)A X B ok)as(-> &Post&Y&Keep).
rewrite(Yar3 _ _ _ _ _ _ _ _ A)in G.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:Ev;[|change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction].
assert(1<limbs_value[a;b;c;d;e;f])by(destruct(limbs_value[a;b;c;d;e;f])as[|[p|p|]];try discriminate Ev;lia).
destruct(YaLu _ H)as[Pos Less].
exists(N.log2(N.div2(limbs_value[a;b;c;d;e;f])));split;[exact Less|].
split;[exact(YI _ _ _ _ B M)|split;[exact Y|]].
exists(YUe a b),(YUe b c),(YUe c d),(YUe d e),(YUe e f),(word_lsr f 1).
split;[exact Post|];change(0<limbs_value(half_limbs[a;b;c;d;e;f]) /\ N.log2(N.div2(limbs_value[a;b;c;d;e;f]))=N.log2(limbs_value(half_limbs[a;b;c;d;e;f])));rewrite YaLP;auto.
Qed.
Definition Yar6 c key aux:=option_map(fun cost=>let g:=YE(Yaqz key aux)in g+(g+cost)*383) (Ydp c(YaWU key aux)).
Theorem Yar7 {F} c key aux price: @Yds F c ->key<>aux ->Yar6 c key aux=Some price ->forall(s:state 64 F),mapped s ->YaWR s key ->YaWR s aux ->Ybr s(Yaqz key aux)price.
Proof.
intros env D Q s M(a&b&h&d&e&f&A)X.
destruct(N.eq_dec(limbs_value[a;b;h;d;e;f])0)as[Z|P].
- rewrite(Yar1 _ _ _ _ _ _ Z)in A;pose proof(Yar2 _ _ _ D(proj1 M)A X)as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- unfold Yar6 in Q;destruct(Ydp _ _)as[cost|]eqn:B;[|discriminate Q];injection Q as<-.
intros r t k E nt W;set(n:=N.log2(limbs_value[a;b;h;d;e;f])).
assert(I:Yar4 key aux s n)by(split;[exact M|split;[exact X|exists a,b,h,d,e,f;split;[exact A|split;[lia|reflexivity]]]]).
pose proof(Yar5 key aux cost D(@Yeg F _ env _ _ B)s r t k n I E nt W)as Paid.
set(g:=YE(Yaqz key aux));change(k<=g+(g+cost)*383);eapply N.le_trans;[exact Paid|change(g+(g+cost)*n<=g+(g+cost)*383);apply N.add_le_mono_l,N.mul_le_mono_l].
pose proof(YaLY[a;b;h;d;e;f])as R;change(limbs_value[a;b;h;d;e;f]<2^384)in R.
assert(Pos:0<limbs_value[a;b;h;d;e;f])by lia;apply(proj1(N.log2_lt_pow2 _ _ Pos))in R;unfold n;lia.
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
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e.
Local Opaque evaluate.
Import QN.
Local Opaque Yi evaluate.
Import Qa2q Qa1y Qa1z Qa5M.
Theorem Yar8 {F} key aux(s t:state 64 F)a b c d e f:key<>aux ->code s=Yi ->Yi0 s key[a;b;c;d;e;f] ->YaWR s aux ->evaluate(Yaqz key aux,s)=(None,t) ->exists i j k l m o,Yi0 t key[i;j;k;l;m;o] /\ halves_to(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;o]) /\ YaWR t aux/\ other_locals key aux s t.
Proof.
intro D;remember(clock s)as n eqn:Eq;revert s t a b c d e f Eq.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t a b c d e f Eq Code H A E.
unfold Yaqz in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yar3 _ _ _ _ _ _ _ _ H)in E.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:G;cbn[YSy ValWord bool_decide negb]in E.
2:{ injection E as<-;exists a,b,c,d,e,f;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(YaWU key aux,dec_clock s))as[r u]eqn:B.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaWV(dec_clock s)u _ _ _ _ _ _ _ _ _ D Code H A B nt)as[-> [W[Au Keep]]].
pose proof(evaluate_clock _ _ _ _ B)as bound;cbn[dec_clock set_clock clock]in bound.
destruct(IH(clock u)ltac:(lia)u t(YUe a b) (YUe b c) (YUe c d) (YUe d e) (YUe e f) (word_lsr f 1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)Code)W Au E)as(i&j&k&l&m&o&Ht&Step&At&Tail).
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
Import QT Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qb4 Qa1z QQ QbQ Qbf QpF QmP Qa20 Qa2q Qa5M Qa5N Qa5L.
Definition Yar9:=outer_step guestFn_bls_fp_inv_raw.
Definition YarA:=seq_head Yar9.
Definition YarB:=seq_head(seq_tail 1 Yar9).
Definition YarC:=seq_tail 4 Yar9.
Lemma YarD:Yar9=Seq YarA(Seq YarB(Seq(Yaqz u_key x1_key) (Seq(Yaqz v_key x2_key)YarC))).
Proof. reflexivity. Qed.
Definition YarE:= (Ydp(YaN Yaqx)YarA,Ydp(YaN Yaqx)YarB,Yar6(YaN Yaqx)u_key x1_key,Yar6(YaN Yaqx)v_key x2_key,Ydp(YaN Yaqx)YarC).
Definition YarF:=match YarE with(Some a,Some b,Some c,Some d,Some e)=>Some(1+(a+(1+(b+(1+(c+(1+(d+e)))))))) |_=>None end.
Lemma YarG {F} key aux(s t:state 64 F)name:other_locals key aux s t ->name<>key ->name<>aux ->YaWR s name ->YaWR t name.
Proof. intros K D E(a&b&c&d&e&f&V);exists a,b,c,d,e,f;unfold Yi0;rewrite K by assumption;exact V. Qed.
Local Opaque Yaqx YaN Ydp Yar6.
Theorem YarH {F} price:YarF=Some price ->forall(s:state 64 F),mapped s ->YaWR s u_key ->YaWR s v_key ->YaWR s x1_key ->YaWR s x2_key ->Qb4.Ybr s Yar9 price.
Proof.
intros Q s M U V X Y;unfold YarF,YarE in Q.
destruct(Ydp _ YarA)as[a|]eqn:A;[|discriminate Q].
destruct(Ydp _ YarB)as[b|]eqn:B;[|discriminate Q].
destruct(Yar6(YaN Yaqx)u_key x1_key)as[c|]eqn:C;[|discriminate Q].
destruct(Yar6(YaN Yaqx)v_key x2_key)as[d|]eqn:D;[|discriminate Q].
destruct(Ydp _ YarC)as[e|]eqn:E;[|discriminate Q].
injection Q as<-;rewrite YarD;apply Yr7.
- intros r t k;exact(@Yeg F _ Yaqy _ _ A s r t k M).
- intros t T;rewrite(YaOx YarA eq_refl s t T);apply Yr7.
+intros r u k;exact(@Yeg F _ Yaqy _ _ B s r u k M).
+intros u T2;rewrite(YaOx YarB eq_refl s u T2);apply Yr7.
*exact(@Yar7 F _ u_key x1_key _ Yaqy ltac:(discriminate)C s M U X).
*intros mid Run;destruct U as(i&j&k&l&m&n&Us).
destruct(Yar8 u_key x1_key s mid i j k l m n ltac:(discriminate) (proj1 M)Us X Run)as(i' &j' &k' &l' &m' &n' &Ui&Half&X' &Keep).
pose proof(YI _ _ _ _ Run M)as Mmid.
apply Yr7.
-- apply(@Yar7 F _ v_key x2_key _ Yaqy ltac:(discriminate)D mid Mmid).
all:eapply YarG;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact(@Yeg F _ Yaqy _ _ E last r t' k0(YI _ _ _ _ R Mmid)).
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
Import QT Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import QN Qa2p.
Local Opaque Yi evaluate.
Import Qa2q Qj4 Qa2r Qa1y Qa1a Qa1z Qa5F.
Definition YarI key other aux aux2 tmp:=DecCall tmp YaWF(strlit "bls_fp_sub_raw") (limb_args key other) (Seq(Assign Local key(YaWX tmp)) (panLang.Call(Some(Some(Local,aux),None)) (strlit "bls_fp_sub") (limb_args aux aux2))).
Lemma YarJ {F} (s t:state 64 F)key other aux aux2 tmp a b:key<>tmp ->aux<>tmp ->key<>aux ->code s=Yi ->YaqO s key a ->YaqO s other b ->b<=a ->evaluate(YarI key other aux aux2 tmp,s)=(None,t) ->YaqO t key(a-b) /\ YaWR t aux/\ other_locals key aux s t.
Proof.
intros KT AT KA Code X Y Le E;unfold YarI in E.
destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&last&A&L&Sub&Tail&End).
destruct(@YaqT F s key other a b _ _ _ _ _ _ Code X Y A L Sub Le)as(i&j&k&l&m&n&carry& -> &Eq).
set(entry:=set_var tmp(packed[i;j;k;l;m;n;carry]) (set_locals(locals s)u))in*.
assert(V:Yi0 entry tmp[i;j;k;l;m;n;carry])by(unfold Yi0,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite(YaWY _ _ _ _ _ _ _ _ _ V)in Tail.
destruct(is_valid_value _ _ _ _);[|discriminate Tail].
set(mid:=set_var key(six i j k l m n)entry)in*.
destruct(YaMW mid last _ _ _ Tail)as(vs&pc&ls2&shape&value&z&Args&Lookup&Diff&Loc).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sub)Code).
rewrite Cm in Lookup;assert(D:FLOOKUP Yi(strlit "bls_fp_sub")=Some([(strlit "a",YUU);(strlit "b",YUU)],(Yh guestFn_bls_fp_sub,YUU)))by(vm_compute;reflexivity).
rewrite(YaWa _ _ _ _ _ _ _ _ _ D Lookup)in Diff.
destruct(YaWc(set_locals ls2(dec_clock mid))z value Cm Diff)as(p0&p1&p2&p3&p4&p5& ->).
split.
- exists i,j,k,l,m,n;split;[|exact Eq];unfold Yi0;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;reflexivity.
- split;[exists p0,p1,p2,p3,p4,p5;unfold Yi0;rewrite End,FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;repeat destruct(decide _);congruence||reflexivity|].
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
Import QT Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e.
Local Opaque evaluate.
Import QN.
Local Opaque Yi evaluate.
Import Qa2q Qj4 Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20 Qa5P.
Import asm.
Definition YarK {F} (s:state 64 F)a b:=YaqO s u_key a/\ YaqO s v_key b/\ YaWR s x1_key/\ YaWR s x2_key.
Lemma YarL {F} (s t:state 64 F)k n:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->YaqO s k n ->YaqO t k n.
Proof. intros Eq(a&b&c&d&e&f&H&V);exists a,b,c,d,e,f;split;[unfold Yi0;rewrite Eq;exact H|exact V]. Qed.
Lemma YarM {F} (s t:state 64 F)k:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->YaWR s k ->YaWR t k.
Proof. intros Eq(a&b&c&d&e&f&H);exists a,b,c,d,e,f;unfold Yi0;rewrite Eq;exact H. Qed.
Lemma YarN {F} (s t:state 64 F)a b: (forall k,k<>strlit "ult" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->YarK s a b ->YarK t a b.
Proof.
intros Loc(U&V&X&Y);repeat split;first[eapply YarL;[apply Loc;discriminate|eassumption]|eapply YarM;[apply Loc;discriminate|eassumption]].
Qed.
Definition YarO:prog 64:=If(Cmp asm.Equal(Var Local(strlit "ult"))(panLang.Const(n2w 0))) (YarI u_key v_key x1_key x2_key(strlit "d")) (YarI v_key u_key x2_key x1_key(strlit "e")).
Lemma YarP:YarC=DecCall(strlit "ult")One(strlit "bls_fp_lt_raw") [Var Local u_key;Var Local v_key]YarO.
Proof. reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem YarQ {F} (s t:state 64 F)a b:code s=Yi ->YarK s a b ->N.odd a=true ->N.odd b=true ->evaluate(YarC,s)=(None,t) ->exists i j,YarK t i j/\ YaLJ i j<YaLJ a b.
Proof.
intros Code I Oa Ob E;rewrite YarP in E.
destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&w&u&last&A&L&C&Branch&End).
destruct I as(U&V&X&Y).
pose proof(@YaqR F s u_key v_key a b args p ls sh w u Code U V A L C)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YSy(a<?b))) (set_locals(locals s)u))in*.
assert(Mid:YarK entry a b).
{ eapply(YarN s);[|repeat split;assumption].
intros k D;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Out:forall n m,YarK last n m ->YarK t n m).
{ intros n m;apply YarN;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence. }
assert(Code':code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ C)Code).
destruct Mid as(U' &V' &X' &Y').
unfold YarO in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YSy(a<?b))))by(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(a<?b)eqn:Ord;cbn[YSy ValWord asm.word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(YarJ entry last v_key u_key x2_key x1_key(strlit "e")b a ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' V' U' ltac:(lia)Branch)as[New[Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+eapply YarL;[apply Keep;discriminate|exact U'].
+exact New.
+eapply YarM;[apply Keep;discriminate|exact X'].
+exact Coeff.
+unfold YaLJ;apply N.add_lt_mono_l,YaLL;assumption||lia.
- apply N.ltb_ge in Ord.
destruct(YarJ entry last u_key v_key x1_key x2_key(strlit "d")a b ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' U' V' Ord Branch)as[New[Coeff Keep]].
exists(a-b),b;split;[apply Out;repeat split|].
+exact New.
+eapply YarL;[apply Keep;discriminate|exact V'].
+exact Coeff.
+eapply YarM;[apply Keep;discriminate|exact Y'].
+unfold YaLJ;apply N.add_lt_mono_r,YaLL;assumption.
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
Import Qa1d.
Local Opaque evaluate.
Import QN.
Local Opaque Yi evaluate.
Import Qa2q Qj4 Qa2r Qa1y Qa1a Qa1z Qa5F Qa5O Qa20.
Import asm.
Import QO8 Qa5Q Qa5M Qa5N QgB QkH Qbt Qap QQ Qb4.
Lemma YarR {F} key aux(s t:state 64 F)a:key<>aux ->code s=Yi ->YaqO s key a ->YaWR s aux ->evaluate(Yaqz key aux,s)=(None,t) ->exists n,YaqO t key n/\ N.odd n=true/\ YaLI n<=YaLI a/\ YaWR t aux/\ other_locals key aux s t.
Proof.
intros D Code(i&j&k&l&m&n&A& <-)X E.
destruct(Yar8 key aux s t i j k l m n D Code A X E)as(a&b&c&d&e&f&V&Step&Xt&Keep).
destruct(YaOq _ _ Step)as[P[Odd Bound]];exists(limbs_value[a;b;c;d;e;f]);split;[|auto].
exists a,b,c,d,e,f;auto.
Qed.
Theorem YarS {F} (s t:state 64 F)a b:code s=Yi ->YarK s a b ->evaluate(Yar9,s)=(None,t) ->exists i j,YarK t i j/\ YaLJ i j<YaLJ a b.
Proof.
intros Code(U&V&X&Y)E;rewrite YarD in E.
destruct(Yqr _ _ _ _ E)as(st&Fst&E1);rewrite(YaOx YarA eq_refl s st Fst)in E1.
destruct(Yqr _ _ _ _ E1)as(st2&Snd&E2);rewrite(YaOx YarB eq_refl s st2 Snd)in E2.
destruct(Yqr _ _ _ _ E2)as(mid&Uloop&E3).
destruct(Yqr _ _ _ _ E3)as(last&Vloop&Tail).
destruct(YarR u_key x1_key s mid a ltac:(discriminate)Code U X Uloop)as(i&Ui&Oi&Li&Xm&Keep).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Uloop)Code).
assert(Vm:YaqO mid v_key b)by(eapply YarL;[apply Keep;discriminate|exact V]).
assert(Ym:YaWR mid x2_key)by(eapply YarM;[apply Keep;discriminate|exact Y]).
destruct(YarR v_key x2_key mid last b ltac:(discriminate)Cm Vm Ym Vloop)as(j&Vj&Oj&Lj&Yt&Keep2).
assert(I:YarK last i j).
{ repeat split;try assumption;first[eapply YarL;[apply Keep2;discriminate|eassumption]|eapply YarM;[apply Keep2;discriminate|eassumption]]. }
destruct(YarQ last t i j(eq_trans(evaluate_code_invariant _ _ _ _ Vloop)Cm)I Oi Oj Tail)as(n&m&Out&Less);exists n,m;split;[exact Out|unfold YaLJ in*;lia].
Qed.
Definition YarT:=While(panLang.Const(n2w 1))Yar9.
Definition YarU {F} (s:state 64 F)n:=mapped s/\ exists a b,YarK s a b/\ n=1+YaLJ a b.
Lemma YarV {F} (s:state 64 F)key n:YaqO s key n ->YaWR s key.
Proof. intros(a&b&c&d&e&f&H&V);exists a,b,c,d,e,f;exact H. Qed.
Lemma YarW {F} (s:state 64 F)key n:YaqO s key n ->n<2^384.
Proof. intros(a&b&c&d&e&f&H& <-);exact(YaLY[a;b;c;d;e;f]). Qed.
Lemma YarX {F} :forall s t:state 64 F,evaluate(Yar9,s)<>(Some panSem.Continue,t).
Proof.
rewrite YarD;repeat apply YaPS;first[apply YaPT;reflexivity|apply YaIR|apply YE5;reflexivity].
Qed.
Local Opaque YarF.
Lemma YarY {F} price:YarF=Some price ->forall(s:state 64 F)n,YarU s n ->Ybr s YarT(YE YarT+(YE YarT+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply(Yn7 YE _ _(@YarU F)price); [|exact I|exact E|exact nt|exact W].
intros st m g z u(M&a&b&Inv& ->)G NZ Clock Run ok.
split.
- destruct Inv as(U&V&X&Y).
intro j;exact(@YarH F price Q(dec_clock st)M(YarV _ _ _ U) (YarV _ _ _ V)X Y z u _ Run ok).
- destruct z as[z|].
+destruct z;try lia;exfalso;exact(YarX _ _ Run).
+destruct(YarS(dec_clock st)u _ _(proj1 M)Inv Run)as(i&j&Next&Less).
exists(1+YaLJ i j);split;[lia|];split;[exact(YI _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition YarZ:=option_map(fun p=>let g:=YE YarT in g+(g+p)*1535)YarF.
Theorem Yara {F} n:YarZ=Some n ->forall(s:state 64 F)a b,mapped s ->YarK s a b ->Ybr s YarT n.
Proof.
intros Q s a b M I r t k E nt W;unfold YarZ in Q.
destruct YarF as[p|]eqn:P;[|discriminate Q];injection Q as<-.
assert(Inv:YarU s(1+YaLJ a b))by(split;[exact M|exists a,b;auto]).
pose proof(@YarY F p P s _ Inv r t k E nt W)as Bound.
destruct I as[U[V _]];pose proof(YaLM 384 a b ltac:(lia) (YarW _ _ _ U) (YarW _ _ _ V))as Cap.
set(g:=YE YarT)in*;change(YaLJ a b<=1534)in Cap.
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
Import Qa1d Qa1e.
Local Opaque evaluate.
Import QN Qa2p.
Local Opaque Yi evaluate.
Import Qa2q Qj4 Qa2r Qa1y Qa1a Qa1z Qa20.
Import asm.
Import Qa5Q Qap QQ Qb4 Qbf Qa5L Qa5R Qh0 Qa0Y QpF QbZ QbQ.
Definition Yarb:=Yh guestFn_bls_fp_inv_raw.
Definition Yarc:=match Yarb with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition Yard:=seq_head Yarc.
Definition Yare:=seq_tail 1 Yarc.
Definition Yarf:=seq_tail 1(drop_declarations Yare).
Definition Yarg:=Yh guestFn_bls_fp_is_zero.
Definition Yarh:=match Ydp(YaN Yaqx)Yarg,Ydp(YaN Yaqx)Yard,YarZ,Ydp(YaN Yaqx)Yarf with|Some a,Some b,Some c,Some d=>Some(YE Yarb+(a+(1+(b+declaration_work Yare(1+(c+d))))))|_,_,_,_=>None end.
Lemma Yari(v0:v 64):shape_of v0=YUU ->YaWQ v0.
Proof.
destruct v0 as[|vs|];try discriminate;intro H.
do 6(let x:=fresh "x" in destruct vs as[|x vs];[discriminate H|];destruct x as[[x]| | ];try discriminate H).
destruct vs;[do 6 eexists;reflexivity|discriminate H].
Qed.
Lemma Yarj {F} (s:state 64 F) (P:state 64 F->Prop) :mapped s -> (forall u a b,mapped u ->YarK u a b ->P u) ->checked_declarations s Yare P.
Proof.
intros M use;cbn[Yare seq_tail Yarc Yarb Yh guestFn_bls_fp_inv_raw body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct(Yari v Sv)as(a&b&c&d&e&f& ->).
destruct(Yari w Sw)as(h&k&l&m&n&o& ->).
injection Iv as<-;injection Jv as<-.
apply(use _(limbs_value[a;b;c;d;e;f]) (limbs_value[h;k;l;m;n;o]));[exact M|].
repeat split.
- exists a,b,c,d,e,f;split;[unfold Yi0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists h,k,l,m,n,o;split;[unfold Yi0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists(n2w 1),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yi0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yi0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Local Opaque Yaqx YaN Ydp YarZ.
Lemma Yark {F} price:Yarh=Some price ->forall(s:state 64 F),mapped s ->Qb4.Ybr s Yarb price.
Proof.
intros Q s M;unfold Yarh in Q.
destruct(Ydp _ Yarg)as[a|]eqn:Z;[|discriminate Q].
destruct(Ydp _ Yard)as[b|]eqn:T;[|discriminate Q].
destruct YarZ as[c|]eqn:Loop;[|discriminate Q].
destruct(Ydp _ Yarf)as[d|]eqn:D;[|discriminate Q].
injection Q as<-;apply(YaPY s(strlit "az")One(strlit "bls_fp_is_zero") [Var Local(strlit "a")]Yarc a(1+(b+declaration_work Yare(1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert(Decl:FLOOKUP Yi(strlit "bls_fp_is_zero")=Some([(strlit "a",YUU)],(Yarg,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split.
- intros r t k;exact(@Yeg F _ Yaqy _ _ Z entry r t k M).
- intros ret u E;set(st:=set_var(strlit "az")ret(set_locals(locals s)u)).
assert(Mu:mapped u)by exact(YI _ entry u _ E M).
change(Qb4.Ybr st(Seq Yard Yare) (1+(b+declaration_work Yare(1+(c+d))))).
apply Yr7;[intros r t k;exact(@Yeg F _ Yaqy _ _ T st r t k Mu)|].
intros v Test;rewrite(YaOx Yard eq_refl st v Test).
apply checked_prefix;apply Yarj;[exact Mu|].
intros mid n m Mm I;change(Qb4.Ybr mid(Seq YarT Yarf) (1+(c+d))).
apply Yr7;[exact(@Yara F _ Loop mid n m Mm I)|].
intros last R r t k;exact(@Yeg F _ Yaqy _ _ D last r t k(YI _ _ _ _ R Mm)).
Qed.
Definition Yarl:=325364813.
Example checked_bls_inverse:Yarh=Some Yarl.
Proof. vm_compute;reflexivity. Qed.
Import Qpn.
Definition Yarm:=Yaqx|+ (strlit "bls_fp_inv_raw",Yarl).
Lemma Yarn {F} : @Yds F(YaN Yarm).
Proof.
assert(D:FLOOKUP Yi(strlit "bls_fp_inv_raw")=Some([(strlit "a",YUU)],(Yarb,YUU)))by(vm_compute;reflexivity).
apply(@Ylu F Yaqx _ _ _ _ _ Yaqy D).
intros s r t k M;exact(@Yark F _ checked_bls_inverse s M r t k).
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
Import QT Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d QN Qj4 Qa1y Qa1a Qa1z Qa1c.
Local Opaque evaluate Yi.
Import Qa2j Qmg QbQ Qbr Qbf Qa5S.
Definition Yaro:=List.map strlit["bls_fp_inv";"g1_normalize";"g1_encode";"bls_g1_add_exec";"pre_bls_g1_add";"fp2_inv";"g2_normalize";"g2_encode";"bls_g2_add_exec";"pre_bls_g2_add";"swu_sqrt_division_fp";"swu_g1";"map_fp_to_g1";"bls_map_fp_to_g1_exec";"pre_bls_map_fp_to_g1";"swu_sqrt_division_fp2";"swu_g2";"map_fp2_to_g2";"bls_map_fp2_to_g2_exec";"pre_bls_map_fp2_to_g2";"bls_g1_msm_exec";"pre_bls_g1_msm";"bls_g2_msm_exec";"pre_bls_g2_msm";"pair_accumulate";"fp6_inv";"fp12_inv";"fp12_final_exp";"bls_pairing_exec";"pre_bls_pairing";"kzg_decompress_g1";"kzg_load_g1";"kzg_verify";"kzg_point_evaluation_exec";"pre_kzg_point_evaluation"].
Definition Yarp:=List.fold_left Yu6 Yaro Yarm.
Lemma Yarq {F}:@Yds F(YaN Yarp).
Proof. apply(Ypn Yu6(fun t=>@Yds F(YaN t)) (@YKD F)),Yarn. Qed.
End Qa5T.
Module Qa5U.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QU QcW Qbt QQ Qbf Qaz Qap.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import QBL Qmg QbQ QN QT.
Import Ast.
Open Scope N_scope.
Import QaO Qa5E QJ1 Qpn Qa5T Qa2j.
Definition Yarr key:=Cmp Less(panLang.Const(n2w 0)) (Var Local key):exp 64.
Lemma Yars {F} key(s:state 64 F)v:eval s(Yarr key)=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ 0<w2n w.
Proof.
cbn[Yarr eval];destruct(FLOOKUP(locals s)key)as[[[w]| | ]|]eqn:H;try discriminate.
intros A nz;exists w;split;[exact H|];destruct(N.eq_dec(w2n w)0)as[Z|];[|lia].
assert(w=n2w 0)as ->by(apply word_eq_w2n;exact Z);injection A as<-;contradiction nz;reflexivity.
Qed.
Lemma Yart {F} key rest b:framed key rest=true ->let body:=Seq(YxZ key)rest in @Yb7 F YE body b ->let p:=While(Yarr key)body in forall(s:state 64 F)r t k,mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k<=YE p+(YE p+b)*Yva w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply(Yn7 YE _ _(fun st j=>mapped st/\ j=Yva w2n st key)b); [|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz _ run ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map run ok H).
- destruct(Yars _ _ _ G nz)as(w&local&pos).
rewrite(Yxd _ _ _ _ local).
assert(pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as[exit|];[destruct exit|];try exact pos.
all:pose proof(YaKK key rest(dec_clock st)u w _ local keep run I)as step;exists(w2n w-1);split;[lia|split;[exact(YI _ _ _ _ run Map)|rewrite(Yxd _ _ _ _ step);lia]].
Qed.
Definition Yaru m:=Yu6(YaqM m) (strlit "bn_mod").
Lemma Yarv {F} m:@Yds F(YaN m) -> @Yds F(YaN(Yaru m)).
Proof. intro E;apply YKD,YaqN,E. Qed.
Definition Yarw c g b:=option_map(fun price=>(YE(While g b)+price)*(dimword 64-1)) (Ydp c b).
Definition Yarx c:=normal_quote_using(Yarw c)c(Yh guestFn_modexp).
Lemma Yary {F} c n: @Yds F c ->Yarx c=Some n -> @Yb7 F YE(Yh guestFn_modexp)n.
Proof.
intro env;apply YBK;[exact env|].
cbn[Yh guestFn_modexp body loop_obligations];repeat split.
match goal with|- forall j,Yarw c ?g(Seq ?head ?tail)=Some j ->_=>set(rest:=tail);change head with(YxZ(strlit "t"));change g with(Yarr(strlit "t"))end.
intros j;unfold Yarw;destruct(Ydp _ _)as[price|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E ok W.
pose proof(Yart(strlit "t")rest price ltac:(reflexivity) (@Yeg F _ env _ _ Q)s r t k M E ok W)as H.
eapply N.le_trans;[exact H|apply N.add_le_mono_l,N.mul_le_mono_l];unfold Yva.
destruct(FLOOKUP _ _)as[[[w]| | ]|];try apply N.le_0_l;pose proof(w2n_lt w)as Lt;change(w2n w<18446744073709551616)in Lt;change(w2n w<=18446744073709551615);lia.
Qed.
Definition Yarz:=2109106183089924738311444891210203504175570656824480969523461.
Definition Yas0:=Yaru Yarp|+ (strlit "modexp",Yarz).
Example checked_exp_cost:Yarx(YaN(Yaru Yarp))=Some Yarz.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yarp Yarx Yaru YaN.
Lemma Yas1 {F}:@Yds F(YaN Yas0).
Proof.
pose proof(@Yarv F Yarp Yarq)as Env.
assert(D:FLOOKUP Yi(strlit "modexp")=Some(List.map(fun k=>(strlit k,One)) ["bp";"blen";"ep";"elen";"mp";"mlen";"out"],(Yh guestFn_modexp,One)))by(vm_compute;reflexivity).
exact(@Ylu F _ _ _ _ _ _ Env D(@Yary F _ _ Env checked_exp_cost)).
Qed.
Definition YK1:=Yu6 Yas0(strlit "pre_modexp").
Lemma Yas2 {F}:@Yds F(YaN YK1).
Proof. apply YKD,Yas1. Qed.
End Qa5U.
Module QoB.
Import Base.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa2j QT QN QJ QbQ Qbf.
Open Scope N_scope.
Import QfO Qxe QrG Qa2u.
Definition YRm m name:=match FLOOKUP Yi name with|Some(_, (body,_))=>match YmB(YaN m)2 body with|Some n=>m|+ (name,n)|None=>m end|None=>m end.
Lemma Yas3 {F} root(s:state 64 F)m name:YhX root s(YaN m) ->YhX root s(YaN(YRm m name)).
Proof.
intro Env;unfold YRm;destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmB _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Y4w root s m name ps b sh j Env D(YQ3 root s _ 2 Env b j Q)).
Qed.
Definition inverse_table pre:=YyT|+ (strlit "fq12_inv",pre).
Definition check_table pre:=YRm(inverse_table pre)(strlit "bn254_pairing_check").
Definition Yas4 pre:=YRm(check_table pre)(strlit "pre_alt_bn128_pairing_check").
Import Qa5U.
Local Opaque YyT YK1 YaN Yi YmB.
Lemma Yas5 {F} root(s:state 64 F)inv:YbY root s(Yh guestFn_fq12_inv)inv ->YhX root s(YaN(inverse_table inv)).
Proof.
intro Inv;apply(Y4w root s YyT(strlit "fq12_inv") [(strlit "d",One);(strlit "a",One)] (Yh guestFn_fq12_inv)One inv).
- intros f ps p rt j D Q;apply Ydy;exact(@YY2 F f ps p rt j D Q).
- vm_compute;reflexivity.
- exact Inv.
Qed.
Lemma Yas6 {F} root(s:state 64 F)inv:YbY root s(Yh guestFn_fq12_inv)inv ->YhX root s(YaN(Yas4 inv)).
Proof. intro Inv;unfold Yas4,check_table;exact(Yas3 root s _(strlit "pre_alt_bn128_pairing_check") (Yas3 root s(inverse_table inv) (strlit "bn254_pairing_check") (Yas5 root s inv Inv))). Qed.
Definition Yas7 base imported name p:=match YaN imported name with|Some n=>Ydp(YaN(base|+ (name,n)))p|None=>None end.
Lemma Yas8 {F} root(s:state 64 F)base imported name args body rt p cap:YhX root s(YaN base) ->YhX root s(YaN imported) ->FLOOKUP Yi name=Some(args,(body,rt)) ->Yas7 base imported name p=Some cap ->YbY root s p cap.
Proof.
intros Bas Prices D;unfold Yas7;destruct(YaN imported name)as[j|]eqn:Q;[|discriminate].
intro Checked;pose proof(Y4w root s base name args body rt j Bas D(Prices name args body rt j D Q))as Env.
exact(YMX root s _ _ Env p cap(YSD p)Checked).
Qed.
Example pairing_declaration:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yas9 {F} root(s:state 64 F):YhX root s(YaN YK1).
Proof. intros f args p rt j D Q;apply Ydy;exact(@Yas2 F _ _ _ _ _ D Q). Qed.
Definition YasA {F} root(s:state 64 F)inv cap(Inv:YbY root s(Yh guestFn_fq12_inv)inv) :=Yas8 root s YK1(Yas4 inv) (strlit "pre_alt_bn128_pairing_check") [] (Yh guestFn_pre_alt_bn128_pairing_check)One YOR cap(Yas9 root s) (Yas6 root s inv Inv)pairing_declaration.
Abbreviation inverse_dispatch_quote inv:= (Yas7 YK1(Yas4 inv) (strlit "pre_alt_bn128_pairing_check")YOR).
Definition YasB:=24199884344845902238829632352856609983107506262228795842481192904.
Definition YasC:=124199884344845902238829632352856609983107506262228795842481192904.
Example reflected_inverse_quotes:(inverse_dispatch_quote 0,inverse_dispatch_quote(10^65))= (Some YasB,Some YasC).
Proof. vm_compute;reflexivity. Qed.
Definition YasD {F} root(s:state 64 F) (Inv:YbY root s(Yh guestFn_fq12_inv) (10^65)):=YasA root s _ _ Inv(f_equal snd reflected_inverse_quotes).
End QoB.
Module Qe5.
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
Import QAH.
Import list.
Import QJ QfO QuK Qqo QA7 QtV Qi2 Qe4 QoB.
Definition YasE:=List.map strlit["htab_item";"htab_del";"jdel";"jset";"set_account";"destroy_storage";"destroy_account";"u256_is_zero";"u256_add";"acct_is_empty";"modify_state_commit";"acct_copy";"create_ether";"mul64x64";"u256_mul"].
Definition YasF:=fold_left YRm YasE system_table.
Definition YasG:=YaN YasF.
Definition YasH:=counted_loop_extra YasG 1.
Definition YasI:=[strlit "incorporate_tx_into_block"].
Definition YasJ f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some(0,[f])else option_map Y2V(YasG f).
Definition YasK:=Yanb YasH YasJ(Yh guestFn_process_withdrawals).
Definition YasL:=91707334739996094044070975941090572139322628231525354636366121820823336204167638.
Example withdrawals_reflect:YasK=Some(YasL,YasI).
Proof. vm_compute;reflexivity. Qed.
Import Qpn.
Local Opaque system_table.
Lemma YasM {F}:@Yds F YasG.
Proof.
unfold YasG,YasF;refine(YaiS YRm(fun m=>@Yds F(YaN m))YasE _ YasE system_table(fun b H=>H)YaoP).
intros m f Env _;unfold YRm;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmB _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Ylu m f ps b sh j Env D(Y9M _ 2 Env b j Q)).
Qed.
Local Opaque YasG.
Definition YasN(inc:N)f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else YasG f.
Theorem YasO {F} root(start:state 64 F)inc:YbY root start(Yh guestFn_incorporate_tx_into_block)inc ->YbY root start(Yh guestFn_process_withdrawals) (YasL+inc).
Proof.
intro Merge.
assert(Env:YhX root start(YasN inc)).
{ intros f ps p sh n D;unfold YasN;destruct(bool_decide _)eqn:F0.
- apply bool_decide_spec in F0;subst;intros[= <-];YaoW D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block(@nil(mlstring*shape))One Merge.
- intros Q;apply Ydy;exact(YasM _ _ _ _ _ D Q). }
assert(Q:YUB(fun _:mlstring=>inc)YasK(normal_quote_using YasH(YasN inc) (Yh guestFn_process_withdrawals))).
{ apply Yanc;intro f;unfold YasJ,YasN;destruct(bool_decide _);[|apply Yamm].
intros c[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
specialize(Q _ withdrawals_reflect);change(normal_quote_using YasH(YasN inc) (Yh guestFn_process_withdrawals)=Some(YasL+(inc+0)))in Q;rewrite N.add_0_r in Q.
refine(YMX root start YasH(YasN inc)Env _ _ _ Q).
unfold Yh;cbn[guestFn_process_withdrawals body loop_obligations];repeat apply conj;try exact I.
intros v P;unfold YasH in P;cbn[counted_loop_extra]in P.
match type of P with context[normal_quote_using ?e ?env ?p]=>destruct(normal_quote_using e env p)eqn:Row;[|discriminate]end.
exact(YaIZ _ _ _ _ P(Y9M _ 0 YasM _ _ Row)).
Qed.
End Qe5.
Module QsP.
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
Import QT Qbf Qap QN QbQ Qbt QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QAH Qmg.
Import list.
Import QJ Qmd QfO QuK Qqo Qi2 QKD Qpn.
Definition access_leaf_table:=Yamx|+ (strlit "htab_find_leaf",167189148973).
Definition access_helpers:=List.map strlit["htab_item";"htab_has"].
Definition YasP:=fold_left Yu6 access_helpers access_leaf_table.
Definition access_check:=Yh guestFn_validate_block_access_list_gas_limit.
Definition YasQ:=YmB(YaN YasP)2 access_check.
Definition YasR:=1792744387588633399111040715717100026696692364388999.
Lemma YasS:YasQ=Some YasR.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yamx.
Lemma YasT {F}:@Yds F(YaN YasP).
Proof.
apply(YaiS Yu6(fun m=>@Yds F(YaN m))access_helpers(fun a b H _=>YKD a b H)access_helpers access_leaf_table(fun b H=>H)).
apply(Ylu Yamx(strlit "htab_find_leaf") [(strlit "t",One);(strlit "key",One)] (Yh guestFn_htab_find_leaf)One 167189148973);[apply Yamy|vm_compute;reflexivity|].
apply(@YaJw F _(2+YCz));[vm_compute;reflexivity|exact YaYK].
Qed.
Theorem YasU {F}:@Yb7 F YE access_check YasR.
Proof. exact(Y9M _ 2 YasT _ _ YasS). Qed.
End QsP.
Module Qi6.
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
Import Qi2 QbY Qe4 Qe5 QsP.
Definition YasV message merge access_list state_root(f:mlstring):=if bool_decide(f=strlit "process_unchecked_system_transaction")then YaoT message merge else if bool_decide(f=strlit "process_withdrawals")then YasL+merge else if bool_decide(f=strlit "process_general_purpose_requests")then YaoV message merge else if bool_decide(f=strlit "build_block_access_list_rlp")then access_list else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then YasR else state_root.
End Qi6.
Module QmX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU Q7n QdL.
Open Scope N_scope.
Import Qdx QaO.
Lemma YasW {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Zero;[discriminate E|].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Fixpoint framed_stride key(p:prog 64) :option N:=match p with|Seq a b=>match framed_stride key a,framed_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end|If _ a b=>match framed_stride key a,framed_stride key b with|Some x,Some y=>if x=?y then Some x else None|_,_=>None end|Dec name _ _ q|DecCall name _ _ _ q=>if decide(key=name)then None else framed_stride key q|Call(Some(Some(Local,name),None))_ _=>if decide(key=name)then None else Some 0|Call(Some(None,None))_ _=>Some 0|Call _ _ _=>None|While _ b=>if QaO.framed key b then Some 0 else None|_=>counter_effect key p end.
Lemma YasX {F} key p d:framed_stride key p=Some d -> @acts F key p(fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve[apply Ya5C;exact C].
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5E;auto.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|]eqn:A, (framed_stride key p2)as[k|]eqn:B;try discriminate C;injection C as<-.
set(f:=fun w:word 64=>(w+n2w n)%w);set(g:=fun w:word 64=>(w+n2w k)%w).
replace(fun w:word 64=>(w+n2w(n+k))%w)with(fun w=>g(f w))by(apply functional_extensionality;intro w;unfold f,g;rewrite<- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply Ya5F;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|],(framed_stride key p2)as[k|];try discriminate C.
destruct(N.eqb_spec n k)as[<-|];[|discriminate C];injection C as<-;apply Ya5G;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(QaO.framed key p)eqn:B;[|discriminate];injection C as<-.
intros s w W;rewrite(proj1 WORD_ADD_0);destruct(evaluate(While e p,s))as[[r|]t]eqn:E;[destruct r|];try exact I.
+exact(YasW _ _ s t E).
+change(Ya t key w);unfold Ya;rewrite(Ya7T _ e _(Ybf key p B)s t None E I);exact W.
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+cbn[framed_stride]in C;destruct(decide(key=name));[discriminate C|].
injection C as<-. intros st w W;rewrite(proj1 WORD_ADD_0);exact(Ya5V _ _ _ _ n st w W).
+apply Ya5C;exact C.
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Ya5W;auto.
Qed.
End QmX.
Module QUO.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QbR QU QcW Qbt QQ Qbf Qap QkR.
Open Scope N_scope.
Import QJ QmX.
Definition YasY(g:exp 64)body b:=let price key limit:=if limit<? dimword 64 then match framed_stride key body with|Some 1=>Some((YE(While g body)+b)*limit) |_=>None end else None in match g with Cmp Lower(Var Local key)rhs=>price key(Ya1q rhs) |Cmp Less(Var Local key)rhs=>price key(Y83 rhs) |_=>None end.
Fixpoint framed_extra callee depth g b:option N:=match depth with O=>YaEC YE g b|S d=>match normal_quote_using(framed_extra callee d)callee b with|Some n=>YasY g b n|None=>None end end.
Definition YasZ callee depth:=normal_quote_using(framed_extra callee depth)callee.
Lemma Yasa {F} (valid:prog 64 ->state 64 F ->Prop)project key guard body limit price(step:forall s q u,mapped s ->valid(While guard body)s ->child_run(While guard body)s q u ->valid q u) (next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1) (taken:forall(s:state 64 F)v,mapped s ->valid(While guard body)s ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ project w<limit) (stride:framed_stride key body=Some 1) (cost:YCV valid body price) :let p:=While guard body in YCV valid p(YE p+(YE p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-Yva project st key).
eapply N.le_trans with(m:=YE p+(YE p+price)*rank s);[|unfold rank;nia].
eapply(Yn7 YE guard body(fun st j=>valid p st/\ mapped st/\ j=rank st)price); [|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w&word&lt).
pose proof(YasX _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(Yxd _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YI _ _ _ _ run Map)|rewrite(Yxd _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma Yasb {F} (valid:prog 64 ->state 64 F ->Prop)g body b extra(step:forall s q u,mapped s ->valid(While g body)s ->child_run(While g body)s q u ->valid q u) :YasY g body b=Some extra ->YCV valid body b ->YCV valid(While g body) (YE(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[YasY]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];destruct(framed_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(Yasa valid w2n);[exact step| | |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1r _ _ _ U);lia].
- eapply(Yasa valid YeQ);[exact step| | |exact S|exact B].
+intros;apply(YO0 _ 1(Y83 g2));lia.
+intros;eapply Ya0S;eassumption.
Qed.
Lemma Yasc {F} root(start:state 64 F)callee d:YhX root start callee ->forall p n,YasZ callee d p=Some n ->YbY root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YMX;[exact env|apply YSD].
- intros p n;apply YVZ;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[framed_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yasb(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QUO.
Module Qa5V.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QU QQ Qbf Qap.
Open Scope N_scope.
Import QJ QmX.
Import mlstring.
Definition Yasd:=mlstring->exp 64->option N.
Definition Yase(limits:Yasd) (g:exp 64) (body:prog 64)b:=match g with Cmp Less(Var Local key)upper=>match limits key upper,framed_stride key body with|Some cap,Some 1=>if cap<? dimword 64 then Some((YE(While g body)+b)*cap)else None|_,_=>None end|_=>None end.
Fixpoint capped_extra limits callee depth g b:option N:=match depth with O=>None|S d=>match normal_quote_using(capped_extra limits callee d)callee b with|Some n=>Yase limits g b n|None=>None end end.
Definition Yasf {F} root(start:state 64 F) (limits:Yasd) (g:exp 64) (body:prog 64):=forall key upper cap,g=Cmp Less(Var Local key)upper ->limits key upper=Some cap ->forall s v,mapped s ->reached root start(While g body)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ w2n w<cap.
Fixpoint counter_ranges {F} root(start:state 64 F)limits(p:prog 64):Prop:=match p with|While g b=>Yasf root start limits g b/\counter_ranges root start limits b|Seq a b|If _ a b=>counter_ranges root start limits a/\counter_ranges root start limits b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>counter_ranges root start limits b|_=>True end.
End Qa5V.
Module QCo.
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
Import QT Qbf Qap QN QbQ Qbt QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QAH.
Import list.
Import QJ Qmd QfO QuK Qqo Qi2 Qe4 QoB Qe5.
Definition root_helpers:=List.map strlit["htab_copy";"ws_storage_root_of";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"encode_account";"cache_get_root"].
Definition Yasg:=fold_left YRm root_helpers YasF.
Definition Yash f:=match YaN Yasg f with Some n=>Some n|None=>YaN Yamx f end.
Definition account_quote:=Ydp Yash(Yh guestFn_encode_account).
Definition root_lookup f:=if bool_decide(f=strlit "encode_account")then account_quote else Yash f.
Definition Yasi(u d w:N)f:=if bool_decide(f=strlit "mpt_set")then Some u else if bool_decide(f=strlit "mpt_root")then Some d else if bool_decide(f=strlit "mpt_from_witness")then Some w else root_lookup f.
Import Qpn.
Local Opaque YasF Yamx.
Lemma Yasj {F}:@Yds F(YaN Yasg).
Proof.
unfold Yasg;refine(YaiS YRm(fun m=>@Yds F(YaN m))root_helpers _ root_helpers YasF(fun b H=>H)YasM).
intros m f Env _;unfold YRm;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(YmB _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Ylu m f ps b sh j Env D(Y9M _ 2 Env b j Q)).
Qed.
Lemma Yask {F}:@Yds F Yash.
Proof.
intros f ps p sh n D;unfold Yash;destruct(YaN Yasg f)eqn:H;[intros[= <-];exact(Yasj _ _ _ _ _ D H)|exact(Yamy _ _ _ _ _ D)].
Qed.
Local Opaque Yash.
Lemma Yasl {F}:@Yds F root_lookup.
Proof.
intros f ps p sh n D;unfold root_lookup;destruct(bool_decide _)eqn:E;[|exact(Yask _ _ _ _ _ D)].
apply bool_decide_spec in E;subst;intro Q;assert(Work:@Yb7 F YE(Yh guestFn_encode_account)n)by(exact(Yeg Yash Yask _ n Q)).
YaoW D "encode_account" guestFn_encode_account[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);(strlit "code_hash",One);(strlit "out",One)]One Work.
Qed.
Local Opaque root_lookup.
End QCo.
