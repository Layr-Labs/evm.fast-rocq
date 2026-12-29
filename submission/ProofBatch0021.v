From Candidate Require Import ProofBatch0003 ProofBatch0009 ProofBatch0020 ProofBatch0012 ProofBatch0014 ProofBatch0013 ProofBatch0006 ProofBatch0007 ProofBatch0000 ProofBatch0002 ProofBatch0018 ProofBatch0004 ProofBatch0019 ProofBatch0010 ProofBatch0005 ProofBatch0001 ProofBatch0011 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src Require list.

Module QcX.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast GasLimit.
Import Qay QcK QbV Qa7 QQ7 Qb0 QaN Qam QY QJ QU QT Q5L Qak QN Qaw Qhu Qe5 Qaa QoV.
Open Scope N_scope.
Local Opaque Yi evaluate.



Lemma Yaui {F} (s:state 64 F)off v:
eval s(Yba(strlit "bo")off)=Some(ValWord v) ->
exists bo,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yj s bo off=panSem.Word v.
Proof.
intro L;pose proof L as E;unfold Yba in E;cbn[eval]in E.
destruct(eval s(Yfn(strlit "bo")off))as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(YAX _ _ _ _ A)as(bo&k&B&K&_).
exists bo;split;[exact B|eapply Ymk;[apply Ydx;exact B|exact L]].
Qed.
Lemma Yg0 {F} (s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[p]| |]|];try discriminate.
cbn[ValWord mem_load mem_load_f];destruct(is_wf_shape _ _);try discriminate;
destruct(classical_dec _);try discriminate;destruct(memory s p)as[w];intros[= <-];exists w;reflexivity.
Qed.








Lemma Yauj {F} k f es(s t:state 64 F):
evaluate(Call(Some(Some(Global,k),None))f es,s)=(None,t) ->locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _);try discriminate;
destruct(lookup_code _ _ _)as[[pc[ls sh]]|];try discriminate;
destruct(clock s=?0);try discriminate;rewrite fix_clock_evaluate;
destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate;
destruct(negb _);try discriminate;destruct(is_valid_value _ _ _ _);[intros[= <-];reflexivity|discriminate].
Qed.
End QcX.

Module QaB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaa Qc5 QcX QQ7 Qb0 Qam QaN QJ Qa7 QN QU QcK Qay QT.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition Ykz name(p:prog 64):=match p with
|Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=strlit name)|_=>false end.
Definition Yauk name p:=match prefix_target(Ykz name) []p with Some q=>q|_=>panLang.Skip end.
Definition Ym4:=Yauk "validate_header" attempt_body.
Definition Yoo:=match Ym4 with Seq _ q=>q|_=>panLang.Skip end.
Definition YJK:prog 64:=panLang.Call(Some(None,None))(strlit "validate_header")[loc "parent";loc "hdr"].
Example attempt_validation:prefix_target(Ykz "validate_header") []attempt_body=Some(Seq YJK Yoo).
Proof. reflexivity. Qed.
Definition Yaul:=match Yoo with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Definition Yaum:prog 64:=panLang.Call(Some(Some(Global,strlit "be"),None))(strlit "alloc")[Const(n2w 120)].
Example Yaun:Yoo=Seq panLang.Skip(Seq Yaum Yaul).
Proof. reflexivity. Qed.
Definition Yn5:prog 64:=panLang.Call(Some(None,None))(strlit "execute_block")[loc "si";loc "hdr"].
Definition Yauo:=match Yauk "execute_block" Yaul with Seq _ q=>q|_=>panLang.Skip end.



Import asm.
Import QoV Qak QY.


Definition Yxh:=Yh guestFn_validate_header.








Lemma YaD {F} p q(s t:state 64 F)ret:
falls_through p=true ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Fall E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[out|]u]eqn:B;[injection E as ->_;exact(False_rect _(Yio p Fall _ _ _ B))|eauto].
Qed.




Import Q5L QY.









Import GasLimit.
End QaB.

Module Qa5p.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qa55 Qep QaX Qb4 QaJ Qc4 Qbe QQ Qat QaE QT Qak Qbm Qsg QU Qac Qbr QaN.
Open Scope N_scope.

Import Qa58 QC2 Qgw QN QJ Qhu Qx7 Qk5 QqM Qq7 Qbr QbS QQi Qqt QcV Qc7 QFn Ql5 Qa5A Qaa Qa7 Qbi Qa5B QUJ.
Definition Yaup op f:=(op=244/\ f=guestFn_op_delegatecall \/op=250/\ f=guestFn_op_staticcall).
Definition Yauq cap:=Yap4+Yap7+cap.
Local Opaque Yapd Yh.







 
Definition Yaur {F} pre(s:state 64 F)e:=match e with
|opcode_returned b _=>forall pc f,eval s(Yba(strlit "ev")0)=Some pc ->
let at_call:=Ybm(Ya5 s)pc in eval at_call Yaq=Some(ValWord(w2w b)) ->
Yaup(w2n b)f ->
Yb2(Yh f)(set_locals FEMPTY(dec_clock(Ya0 at_call(w2w b))))(Yh guestFn_run_precompile)pre
|_=>True end.
Inductive funded_sites {F} pre:state 64 F->state 64 F->list frame_event->Prop:=
|funded_end s:funded_sites pre s s[]
|funded_next s u t e es:Yaur pre(dec_clock s)e ->YsU(dec_clock s)u e ->
evaluate(YV,dec_clock s)=(None,u) ->funded_sites pre u t es ->funded_sites pre s t(e::es).
End Qa5p.

Module Qa5q.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qa55 Qep QaX Qb4 QaJ Qc4 Qbe QQ Qat QaE QT Qak Qbm Qsg QU Qac Qbr QaN.
Open Scope N_scope.

Import Qa58 QC2 Qgw QN QJ Qhu Qx7 Qk5 QqM Qq7 Qbr QbS QQi Qqt QcV Qc7 QFn Ql5 Qa5A Qaa Qa7 Qbi Qa5B QUJ Qa5p.
Record frame_cost_row:= { row_work:N;YanF:N;row_uncounted:N;row_calls:N }.


Local Opaque Yapd Yauq.
End Qa5q.

Module QaL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QcX QaN QJ Qa7 QT QN Qc5 Qat QaE Qc7 Qbr Qbi QQ Qa5q Qbe Qa5p Qaa Qay Qam.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition Ych:=Yh guestFn_process_message.
Definition Yaus(p:prog 64):=match p with Seq(If _(DecCall k _ _ _ _)_)_=>bool_decide(k=strlit "prep_snapshot")|_=>false end.
Definition Yaut:=match prefix_target Yaus[]Ych with Some p=>p|_=>Skip end.
Definition preparation:=match Yaut with Seq p _=>p|_=>Skip end.
Definition prepared:=match Yaut with Seq _ q=>q|_=>Skip end.


Definition drive:prog 64:=Call(Some(None,None))(strlit "run_frames")[].
Definition Yu8:=Seq drive(panLang.Return(loc "child")).


Definition driver:=Yh guestFn_run_frames.
Theorem Yauu {F} (s t:state 64 F)ret k:
mapped s ->evaluate(Yu8,s)=(Some(panSem.Return ret),t) ->source_work YI Yu8 s=Some k ->
exists entry mid rv j,reached Yu8 s driver entry/\mapped entry/\evaluate(driver,entry)=(Some(panSem.Return rv),mid) /\
source_work YI driver entry=Some j/\k=4+j/\memory mid=memory t/\
FLOOKUP(locals s)(strlit "child")=Some ret/\memory entry=memory s/\globals entry=globals s.
Proof.
intros M E W;destruct(YaD drive _ _ _ _ eq_refl E)as(u&Call&End).
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
injection A as<-;assert(D:FLOOKUP Yi(strlit "run_frames")=Some([], (driver,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
assert(Clock:clock s<>0)by(intro Z;pose proof Call as X;unfold drive in X;rewrite evaluate_eqn in X;cbn[evaluate_body extra.OPT_MMAP option.OPTION_BIND]in X;rewrite L,Z in X;discriminate X).
assert(Ent:entry_call s(strlit "run_frames") []driver ls sh)by(exists[];auto).
set(entry:=set_locals ls(dec_clock s))in*.
assert(R:reached Yu8 s driver entry)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
destruct(YaN YI driver entry)as(j&J).
unfold Yu8 in W;rewrite Ybb in W;cbn[work_layer]in W;rewrite Call in W;unfold drive in W;cbn[work_layer]in W.
unfold Yih in W;change(extra.OPT_MMAP(eval s) [])with(@Some(list(panSem.v 64)) [])in W;cbn[option.OPTION_BIND]in W;rewrite L in W.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|];fold entry in W;rewrite Run,J in W.
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc set_locals locals]in End.
destruct(FLOOKUP(locals s)(strlit "child"))as[child|]eqn:Child;[|discriminate End].
destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
exists entry,mid,rv,j;split;[exact R|];split;[exact M|];split;[exact Run|];split;[exact J|split;[injection W as<-;change(1+((1+(j+0))+2)=4+j);lia|auto]].
Qed.




Definition Yauv:=before_mark Yaus Ych.
Definition driver_prefix:=before_mark(Ykz "run_frames")prepared.
Inductive process_driver_split {F} (s:state 64 F) (k:N):option(state 64 F*N)->N->Prop:=
|prepared_return pre prep paid x last ret:
source_work YI Yauv s=Some pre ->reached Ych s preparation x ->
evaluate(preparation,x)=(Some(panSem.Return ret),last) ->source_work YI preparation x=Some prep ->
paid=pre+prep ->k=paid ->process_driver_split s k None paid
|executed_driver pre prep setup x y entry mid out j paid:
source_work YI Yauv s=Some pre ->reached Ych s preparation x ->
evaluate(preparation,x)=(None,y) ->source_work YI preparation x=Some prep ->
source_work YI driver_prefix y=Some setup ->reached Ych s driver entry ->mapped entry ->
evaluate(driver,entry)=(Some(panSem.Return out),mid) ->source_work YI driver entry=Some j ->
paid=pre+prep+setup+3 ->k=paid+j ->process_driver_split s k(Some(entry,j))paid.
End QaL.

Module Q4h.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5k Qa5m Qa5C Qa5D QT QN Qat QaE QbW QcV QbS Qqt Qc2 QbK QoW QaL.
Open Scope N_scope.
Definition Yauw:=YauM|+ (strlit "set_delegation",YauR) |+ (strlit "prepare_dispatch",YauC) |+ (strlit "state_restore",YapW).
Definition Yaux:=List.map strlit["frame_state_gas_used";"depth0_prepare";"state_snapshot";"scratch_release";"frame_mem_release";"refill_frame_state_gas";"frame_halt"].
Definition Yauy:=List.fold_left Yua Yaux Yauw.
Definition prep_quote:=YdJ(YaX Yauy)preparation.





Local Opaque YaX YauM ready_table Yua.
Lemma Yauz {F}:@Yds F(YaX Yauy).
Proof.
assert(D:FLOOKUP Yi(strlit "set_delegation")=Some([],(Yh guestFn_set_delegation,One)))by(vm_compute;reflexivity).
assert(P:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(Yh guestFn_prepare_dispatch,One)))by(vm_compute;reflexivity).
assert(R:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(@YmM F _ _ _ _ _ _ YauN D YauS)as Sd.
pose proof(@YmM F _ _ _ _ _ _ Sd P YauE)as Sp.
pose proof(@YmM F _ _ _ _ _ _ Sp R YapX)as Sr.
exact(Yoz Yua(fun t=>@Yds F(YaX t)) (@YI6 F)Yaux Yauw Sr).
Qed.
End Q4h.

Module Qa3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU Qim.
Open Scope N_scope.
Import Qag QcD QT.
Import Ast.
Import Qac.
Import ProtectedGlobal.
Section CallGlobals.
Variable key:mlstring.
Context {F:Type}.
Fixpoint call_global_check(key:mlstring) (allow:mlstring->bool) (p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>call_global_check key allow a&&call_global_check key allow b
|Dec _ _ _ b|While _ b=>call_global_check key allow b
|DecCall _ _ f _ b=>allow f&&call_global_check key allow b
|Call(Some(Some(Global,_),_))_ _=>false
|Call(Some(_,Some(_,(_,b))))f _=>allow f&&call_global_check key allow b
|Call _ f _=>allow f
|Primitive _ _ _=>true|_=>elementary_global_frame key p end.
Local Opaque evaluate Yi.

Lemma Yav0 kind name args allow:@global_env key F allow ->
(match kind with Some(Some(Global,_),_)=>false|Some(_,Some(_,(_,b)))=>allow name&&call_global_check key allow b|_=>allow name end)=true ->
(forall dst tag k b,kind=Some(dst,Some(tag,(k,b))) ->call_global_check key allow b=true ->@global_frame key F b) ->
@global_frame key F(Call kind name args).
Proof.
intros Env Check Handler s t r C E.
assert(A:allow name=true)by(destruct kind as[[[ [k nm]|] [ [tag[x body]]|]]|];try destruct k;try discriminate Check;try apply Bool.andb_true_iff in Check;tauto).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:Look;[|injection E as<- <-;reflexivity].
destruct(clock s=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[o u]eqn:Run;pose proof(Env _ A _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Run)as G.
destruct o as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;exact G].
- destruct(negb _)in E;[injection E as<- <-;exact G|].
destruct kind as[[[ [k nm]|]handler]|];try solve[injection E as<- <-;exact G].
destruct k;[destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;exact G|discriminate Check].
- destruct kind as[[dst[[label[k body]]|]]|];try solve[injection E as<- <-;exact G].
destruct(bool_decide(tag=label));[|injection E as<- <-;exact G].
destruct(FLOOKUP(eshapes s)tag);[|injection E as<- <-;exact G].
destruct(_&&_)%bool in E;[|injection E as<- <-;exact G].
assert(B:call_global_check key allow body=true)by(destruct dst as[[vk nm]|];try destruct vk;try discriminate Check;apply Bool.andb_true_iff in Check;tauto).
lazymatch type of E with evaluate(_,?entry)=_=>exact(eq_trans(Handler _ _ _ _ eq_refl B entry t r(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)E)G)end.
Qed.
Lemma YbG allow:@global_env key F allow ->forall p,call_global_check key allow p=true ->@global_frame key F p.
Proof.
intro Env;fix IH 1;intro p;destruct p;try solve[apply elementary_globals|intros Q;apply YapA,IH,Q].
all:try lazymatch goal with|- _ ->global_frame _(Call ?kind ?name ?args)=>
intros Q;refine(Yav0 kind name args allow Env _ _);[exact Q|];
destruct kind as[[dst[[tag[k body]]|]]|];intros d tag' k' b Eq B;
[injection Eq as _ _ _<-;exact(IH body B)|discriminate Eq|discriminate Eq]end.
all:cbn[call_global_check];intros Check st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;reflexivity];destruct(bool_decide _);[|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?x)=_=>exact(IH p Check x _ _ C B)end.
- destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in Check as[L R];destruct(evaluate(p1,st))as[[res|]u]eqn:B;
[injection E as<- <-;exact(IH p1 L _ _ _ C B)|].
rewrite(IH p2 R _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact(IH p1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as[L R];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[exact(IH p1 L _ _ _ C E)|exact(IH p2 R _ _ _ C E)].
- apply Bool.andb_true_iff in Check as[Cf Cp];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;reflexivity];rewrite C in E;
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];pose proof(Env _ Cf _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as G;
try solve[injection E as<- <-;exact G].
destruct(_&&_)%bool;[|injection E as<- <-;exact G];destruct(evaluate(p,_))as[o z]eqn:T;injection E as<- <-.
match type of T with evaluate(_,?x)=_=>exact(eq_trans(IH p Cp x _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)T)G)end.
Qed.
End CallGlobals.
Fixpoint preserves_key(key:mlstring) (depth:nat)f:=match depth with O=>false|S d=>match FLOOKUP Yi f with
|Some(_,(p,_))=>call_global_check key(preserves_key key d)p|None=>false end end.
Local Opaque Yi evaluate.
Lemma Ybx {F} key d:@global_env key F(preserves_key key d).
Proof.
induction d as[|d IH];intros f Q;[discriminate Q|].
cbn[preserves_key]in Q;destruct(FLOOKUP Yi f)as[[params[b sh]]|]eqn:D;[|discriminate Q].
intros vs p ls rt L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YbG key _ IH _ Q).
Qed.
Example checked_open_helpers:forallb(preserves_key(strlit "cur_cont")12)
(List.map strlit["frame_new";"scratch_alloc";"memzero"])=true.
Proof. vm_compute;reflexivity. Qed.

Import Qa0 QcZ Qap QaZ QaK QY.
Lemma Yav1 {F} f:List.In f(List.map strlit["frame_new";"scratch_alloc";"memzero"]) ->
@global_call(strlit "cur_cont")F f.
Proof. intro H;apply(Ybx _ 12);pose proof checked_open_helpers as Q;apply forallb_forall with(x:=f)in Q;auto. Qed.
Lemma Yav2 {F} (s t:state 64 F)key f args tail ret prev:
code s=Yi ->@global_call(strlit "cur_cont")F f ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists w(entry last:state 64 F),locals entry=locals s|+ (key,ValWord w) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord prev) /\code entry=Yi/\
evaluate(tail,entry)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals t=globals last.
Proof.
intros Code Global Cont E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];try discriminate E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:Look;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u]eqn:Call;try discriminate E;destruct r;try discriminate E.
destruct(_&&_)%bool eqn:Shapes;try discriminate E;apply Bool.andb_true_iff in Shapes as[OneVal _];apply bool_decide_spec in OneVal.
destruct v as[[w]|fs|name fs];try discriminate OneVal.
destruct(evaluate(tail,_))as[o last]eqn:Tail;injection E as -> <-.
exists w,(set_var key(ValWord w) (set_locals(locals s)u)),last.
split;[reflexivity|];rewrite Code in Look;pose proof(Global _ _ _ _ Look(set_locals ls(dec_clock s))_ _ Code Call)as G.
split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev));rewrite G;exact Cont|].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)Code)|auto].
Qed.
Theorem Y2U {F} (s t:state 64 F)parent prev kind msg ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\YiQ t rec parent prev kind msg.
Proof.
intros Code Ev Cont K M E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&Parent&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Parent;rewrite Ev in Parent;injection Parent as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Yav2 start z _(strlit "frame_new")_ _ _ prev Code(Yav1(strlit "frame_new")ltac:(cbn;auto))Cont Body)as(child&u&v&Lu&Cu&CodeU&Call&Mv&Gv).
destruct(Yav2 _ _ _(strlit "scratch_alloc")_ _ _ prev CodeU(Yav1(strlit "scratch_alloc")ltac:(cbn;auto))Cu Call)as(rec&a&b&La&Ca&CodeA&Clear&Mb&Gb).
rewrite evaluate_eqn in Clear;cbn[evaluate_body]in Clear;rewrite fix_clock_evaluate in Clear.
lazymatch type of Clear with context[evaluate(?p,a)]=>destruct(evaluate(p,a))as[[r|]d]eqn:Zero end.
{ injection Clear as -> ->;exfalso;lazymatch type of Zero with evaluate(?p,_)=_=>exact(Ymh p eq_refl _ _ _ Zero)end. }
destruct(YxT _ _ _ _ Zero)as(Ld&_).
assert(Current:FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord prev)).
{ lazymatch type of Zero with evaluate(?p,_)=_=>assert(Check:ProtectedGlobal.globals_check(strlit "cur_cont") (preserves_key(strlit "cur_cont")12)p=true)by(vm_compute;reflexivity);
pose proof(ProtectedGlobal.globals_check_sound(strlit "cur_cont") (preserves_key(strlit "cur_cont")12)
(Ybx _ _)p Check a d None CodeA Zero)as G end.
rewrite G;exact Ca. }
assert(D:forall key,FLOOKUP(locals d)key=FLOOKUP(((locals start|+ (strlit "child",ValWord child)) |+ (strlit "rec",ValWord rec)))key)
by(intro key;rewrite Ld,La,Lu;reflexivity).
destruct(YaXa d b rec parent prev child kind msg ret)as(-> &EvB&RecB&Link);
try exact Current;try exact Clear;
try solve[unfold Ya;rewrite D;unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[reflexivity|exact K|exact M]].
exists child,rec;split;[reflexivity|];cbn[set_locals globals];rewrite Gv,Gb.
split;[exact EvB|split;[exact RecB|]];unfold YiQ,Yj in*;cbn[set_locals memory];rewrite Mv,Mb;exact Link.
Qed.
End Qa3.

Module Qnu.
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
Import QN QU QaZ Qim Qaw Qgs QaG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition scratch_key:=strlit "scratch_ptr".
Definition YAf:=strlit "frame_mem_ptr".
Definition Yav3 {F} (s:state 64 F)orig fp sp:=
globals s=orig|+ (scratch_key,ValWord sp) /\ FLOOKUP orig YAf=Some(ValWord fp) /\ w2n fp<=w2n sp.
Definition Yav4(e:exp 64):=match e with panLang.Const _|Op _ _|Panop _ _=>true|_=>false end.
Lemma Yav5 {F} e(s:state 64 F)v:Yav4 e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;try discriminate;cbn[Yav4];intros _ E.
- injection E as<-;eauto.
- exact(Yw9 _ _ _ _ E).
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _)in E;try discriminate E;destruct(list.EVERY _ _)in E;try discriminate E.
lazymatch type of E with context[option_map _ ?o]=>destruct o in E end;try discriminate E;injection E as<-;eauto.
Qed.
Lemma Yav6 {F} name expr tail(s t:state 64 F)fp sp ret:
code s=Yi ->FLOOKUP(globals s)YAf=Some(ValWord fp) ->
FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->Yav4 expr=true ->
evaluate(DecCall name One(strlit "scratch_alloc") [expr]tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)ptr bytes,eval s expr=Some(ValWord bytes) /\
locals u=locals s|+ (name,ValWord ptr) /\ memory u=memory s/\ code u=Yi/\
globals u=globals s|+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr/\ w2n ptr+w2n bytes<=w2n sp/\
memory t=memory last/\ globals t=globals last/\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Alloc&Run& ->).
cbn[extra.OPT_MMAP]in A;destruct(eval s expr)as[v|]eqn:V in A;try discriminate A;injection A as<-.
destruct(Yav5 _ _ _ Arg V)as[bytes ->];unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyT bytes _ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S0&F0&Low&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)scratch_key=Some(ValWord p))in S0;rewrite Sp in S0;injection S0 as<-.
change(FLOOKUP(globals s)YAf=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(Yp4 bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact(eq_trans Cz C)|apply Room,Order].
Qed.
Definition scratch_field key size names(a rhs:exp 64):=match a with
|Op Add[Var Local k;panLang.Const off]=>bool_decide(k=key) && (w2n off+8<=?size) &&scalar_field names rhs
|_=>false end.
Fixpoint scratch_fields key size names(p:prog 64):bool:=
match p with
|Seq(Store a e)q=>scratch_field key size names a e&&scratch_fields key size names q
|DecCall k One f[e]q=>bool_decide(k<>key) &&bool_decide(f=strlit "scratch_alloc") &&Yav4 e&&scratch_fields key size(k::names)q
|panLang.Return(Var Local k)=>bool_decide(k=key)
|_=>false end.
Lemma Yav7 {F} key size names a rhs tail(s t:state 64 F)base ret:
scratch_field key size names a rhs=true ->Ya s key base ->YCa names s ->w2n base+size<=dimword 64 ->
evaluate(Seq(Store a rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s/\ globals u=globals s/\ code u=code s/\
(forall x,Yxa base size x ->memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
destruct a;try discriminate;destruct b;try discriminate;destruct l as[|ea[|eb[|ec rest]]];try discriminate;destruct ea;try discriminate;destruct v;try discriminate;destruct eb;try discriminate.
cbn[scratch_field];intros Check W S Room E;repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[K Off]Scalar];apply bool_decide_spec in K;subst;apply N.leb_le in Off.
destruct(YaAK _ _ _ Scalar S)as(val&V).
destruct(YaAL _ _ _ _ _ _ _ _(Ybd s key base w W)V E)as(u&Lu&Gu&Other&Run).
exists u;repeat split;try assumption.
- pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(evaluate_code_invariant _ _ _ _ Run)as Cu;congruence.
- intros x Outside;apply Other;intro Eq;subst x;unfold Yxa in Outside;unfold word_add in Outside;rewrite w2n_n2w,N.mod_small in Outside by lia;lia.
Qed.
Definition Yav8 {F} (s t:state 64 F)orig(fp sp base:word 64)size ret:=
ret=ValWord base/\ (exists low,Yav3 t orig fp low/\ w2n low<=w2n sp) /\
forall a,Yxa base size a ->memory t a=memory s a.
Theorem Yav9 {F} key size:forall p names,scratch_fields key size names p=true ->
forall(s t:state 64 F)orig fp sp base ret,code s=Yi ->Yav3 s orig fp sp ->
Ya s key base ->YCa names s ->w2n base+size<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Yav8 s t orig fp sp base size ret.
Proof.
fix IH 1;intros p names Check s t orig fp sp base ret C Arena W Scalars Room E.
destruct p;cbn[scratch_fields]in Check;try discriminate Check.
- destruct p1;try discriminate Check;apply Bool.andb_true_iff in Check as[Field Rest].
destruct(Yav7 _ _ _ _ _ _ _ _ _ _ Field W Scalars Room E)as(u&L&G&Cu&Mem&Run).
assert(A:Yav3 u orig fp sp)by(unfold Yav3;rewrite G;exact Arena).
assert(K:Ya u key base)by(unfold Ya;rewrite L;exact W).
assert(S:YCa names u)by(intros k In;rewrite L;apply Scalars,In).
destruct(IH _ _ Rest u t orig fp sp base ret(eq_trans Cu C)A K S Room Run)as(-> &Low&Out).
split;[reflexivity|split;[exact Low|intros a O;rewrite Out,Mem by exact O;reflexivity]].
- destruct s0;try discriminate Check;destruct l as[|e[|b rest]];try discriminate Check.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[[Diff Fn]Arg]Q];apply bool_decide_spec in Diff,Fn;subst m0.
destruct Arena as(Gs&F0&Order).
assert(Ptrs:FLOOKUP(globals s)YAf=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp))
by(rewrite Gs,!FLOOKUP_UPDATE;split;[exact F0|reflexivity]).
destruct Ptrs as[Fp Sp];destruct(Yav6 _ _ _ _ _ _ _ _ C Fp Sp Order Arg E)as(u&last&ptr&bytes&V&L&M&Cu&Gu&Low&Space&Mt&Gt&Run).
assert(Au:Yav3 u orig fp ptr)by(unfold Yav3;rewrite Gu,Gs,FUPDATE_EQ;auto).
assert(K:Ya u key base)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence||exact W).
assert(S:YCa(m::names)u).
{ intros k In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply Scalars,I]. }
destruct(IH _ _ Q u last orig fp ptr base ret Cu Au K S Room Run)as(-> & (low&Al&Le) &Out).
split;[reflexivity|split;[exists low;split;[unfold Yav3;rewrite Gt;exact Al|lia]|intros a O;rewrite Mt,Out,M by exact O;reflexivity]].
- destruct e;try discriminate Check;destruct v;try discriminate Check;apply bool_decide_spec in Check;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite W in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate E].
split;[reflexivity|split;[exists sp;split;[exact Arena|lia]|intros;reflexivity]].
Qed.
End Qnu.

Module QFo.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll.
Definition YavA n:=QU.increment(strlit "e") (n2w n).
Definition source_slot n:=QU.increment(strlit "msg") (n2w n).
Fixpoint copy_message_fields(fields:list(N*N)) (tail:prog 64) :=
match fields with[]=>tail|(dst,src)::rest=>
Seq(Store(YavA dst) (panLang.Load One(source_slot src))) (copy_message_fields rest tail)end.
Definition YavB(e msg:word 64) (fields:list(N*N)) :=
fun(mem:word 64->word_lab 64) =>
List.fold_left(fun m f=>fun a=>if decide(a=(e+n2w(fst f))%w)then m(msg+n2w(snd f))%w else m a)fields mem.
Lemma YavC {F} (s t:state 64 F)e msg dst src:
Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(Store(YavA dst) (panLang.Load One(source_slot src)),s)=(None,t) ->
memory t=YavB e msg[(dst,src)] (memory s).
Proof.
intros De Sr E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YavA,source_slot in E;rewrite(Ybd _ _ _ _ De)in E.
cbn[eval]in E;rewrite(Ybd _ _ _ _ Sr)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
cbn[flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;try discriminate E.
injection E as<-;apply functional_extensionality;intro a.
cbn[set_memory memory YavB List.fold_left fst snd];rewrite combin.APPLY_UPDATE_THM;repeat destruct(decide _);congruence.
Qed.
Lemma YavD {F} fields tail(s t:state 64 F)e msg ret:
Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(copy_message_fields fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s/\ globals u=globals s/\ memory u=YavB e msg fields(memory s) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as[|[dst src]rest IH];intros s De Sr E.
- exists s;auto.
- destruct(YcO _ _ _ _ _ _ E)as(v&W&T).
destruct(Ybj _ _ _ _ W)as(L&G).
pose proof(YavC _ _ _ _ _ _ De Sr W)as M.
assert(V:Ya v(strlit "e")e/\ Ya v(strlit "msg")msg)by(unfold Ya;rewrite L;auto).
destruct V as[V1 V2];destruct(IH _ V1 V2 T)as(u&Lu&Gu&Mu&Finish).
exists u;rewrite Lu,Gu,Mu,L,G,M;auto.
Qed.

Fixpoint after_memory_allocation(p:prog 64):prog 64:=
match p with DecCall k _ _ _ q=>if bool_decide(k=strlit "mem")then q else after_memory_allocation q
|Seq _ q|Dec _ _ _ q=>after_memory_allocation q|_=>Skip end.
Definition YavE:=after_stores 3(after_memory_allocation(Yh guestFn_frame_new)).
Definition Y0u:=after_stores 4 YavE.
Definition YavF:list(N*N):=[(48,112);(56,120);(64,40);(72,48)].
Lemma YavG:YavE=copy_message_fields YavF Y0u.
Proof. reflexivity. Qed.
Theorem YavH {F} (s t:state 64 F)e msg gas bank ret:
Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
w2n e+280<=dimword 64 ->
(w2n msg+176<=w2n e \/w2n e+280<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(YavE,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s/\ globals u=globals s/\
Yj u e 64=panSem.Word gas/\ Yj u e 72=panSem.Word bank/\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
evaluate(Y0u,u)=(Some(panSem.Return ret),t).
Proof.
intros E M Bounds Sep Room G B;rewrite YavG;intro Run.
destruct(YavD YavF Y0u s t e msg ret E M Run)as(u&L&Gl&Mem&Tail).
exists u;split;[exact L|split;[exact Gl|]].
assert(Eoff:forall i,i<=72 ->w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(Moff:forall i,i<=120 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;apply Yq;lia).
unfold Yj in*;rewrite Mem.
cbn[YavB YavF List.fold_left fst snd].
Ltac slot_decide Eoff Moff:=repeat match goal with
| |- context[decide(?a= ?b)] =>let Eq:=fresh in let Ne:=fresh in destruct(decide(a=b))as[Eq|Ne];
[try solve[pose proof(f_equal w2n Eq)as Bad;repeat rewrite Eoff in Bad by lia;repeat rewrite Moff in Bad by lia;lia]|try contradiction]
end.
split;[slot_decide Eoff Moff;exact G|split;[slot_decide Eoff Moff;exact B|]].
split;[intros addr Above;slot_decide Eoff Moff;reflexivity|exact Tail].
Qed.



Import Qat QaE Qc7 QbW QxH.
Fixpoint YiE(fields:list(N*N)) :N:=
match fields with[]=>0|(dst,src)::rest=>
1+YI(Store(YavA dst) (panLang.Load One(source_slot src)))+YiE rest end.
End QFo.

Module QvU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qim Qi0.
Open Scope N_scope.













Lemma YavI {F} (s t:state 64 F)key mark value:
Ya s(strlit "m")mark ->
evaluate(Seq(Assign Global key(Var Local(strlit "m"))) (panLang.Return(Const(n2w 0))),s)=
(Some(panSem.Return value),t) ->
globals t=globals s|+ (key,ValWord mark).
Proof.
intros arg E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite arg in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.







Import Qae QlH QZ QoV QaZ.
Import alignment.
Import lemmas.
Lemma YavJ {F} field(s t:state 64 F)p q value:
Ya s(strlit "p")p ->Ya s(strlit "q")q ->
evaluate(Seq(Assign Global(field) (Var Local(strlit "q")))
(panLang.Return(Var Local(strlit "p"))),s)=(Some(panSem.Return value),t) ->
value=ValWord p/\ memory t=memory s/\ globals t=globals s|+ (field,ValWord q).
Proof.
intros P Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Q in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_kvar set_global globals locals set_globals]in E.
rewrite P in E;destruct(_<=?_)in E;[injection E as<- <-;auto|discriminate E].
Qed.
End QvU.

Module Qa5r.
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

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QdU Qay.
Local Opaque evaluate.
Import QbL QaD Qhm Qa6 Qa2P Qa3R QjK Qi0 Qa3S QQi.
Lemma YavK {F} (s t:state 64 F)idx:Ya s(strlit "pc")idx ->
evaluate(YQy,s)=(None,t) ->
exists d,1<=w2n d<=33/\ Ya t(strlit "pc") (idx+d)%w.
Proof.
intros Idx E;destruct(YdU _ _ _ _ _ _ E)as(byte&u&Read&Inner& ->).
change(eval s(LoadByte Yagi)=Some byte)in Read;cbn[eval]in Read;destruct(eval s Yagi)as[[[addr]| | ]|]in Read;try discriminate Read;
destruct(mem_load_byte _ _ _ _)in Read;try discriminate Read;injection Read as<-.
match type of Inner with evaluate(_,?u0)=_=>set(opst:=u0)in*end.
destruct(YdU _ _ _ _ _ _ Inner)as(init&final& [= <-] &Run& ->).
match type of Run with evaluate(_,?u0)=_=>set(entry:=u0)in*end.
destruct(Ya4 _ _ _ _ Run)as(mid&Choice&Inc).
change(evaluate(YagU,entry)=(None,mid))in Choice.
assert(O:exists op,Ya entry(strlit "op")op)by(unfold entry,opst,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;eexists;reflexivity).
destruct O as[op O].
assert(A:adv_ok entry)by(exists(n2w 1);split;[unfold entry,opst,YagX;msg_locals|change(1<=1<=33);lia]).
destruct(Yagh entry mid op O A Choice)as(d&D&Small).
assert(I:Ya entry(strlit "pc")idx)by(unfold entry,opst;msg_locals).
pose proof(YoX(strlit "pc")YagU 0 eq_refl entry idx I)as Same;rewrite Choice,(proj1 WORD_ADD_0)in Same.
destruct(YcX _ _ _ _ Inc)as(next&Val& ->).
pose proof(YaL7 mid(Var Local(strlit "pc")) (Var Local YagX)idx d Same D)as Sum.
unfold YagX in Sum;rewrite Sum in Val;injection Val as<-.
set(endst:=set_var(strlit "pc") (ValWord(idx+d)%w)mid).
assert(Pc:Ya(YcQ s(YcQ opst endst(strlit "adv")) (strlit "op")) (strlit "pc") (idx+d)%w).
{ apply YcJ;[discriminate|apply YcJ;[discriminate|unfold endst;msg_locals]]. }
exists d;auto.
Qed.
Definition YavL {F} (n:word 64) (st:state 64 F)remaining:=
mapped st/\ Ya st(strlit "n")n/\ exists pc,Ya st(strlit "pc")pc/\ remaining=w2n n-w2n pc.
Lemma YavM {F} (s:state 64 F)pc n flag:
Ya s(strlit "pc")pc ->Ya s(strlit "n")n ->
eval s Yagn=Some(ValWord flag) ->flag<>n2w 0 ->w2n pc<w2n n.
Proof.
intros P N G NZ;cbn[Yagn eval]in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc n then n2w 1 else n2w 0))=Some(ValWord flag))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc) (w2n n));[assumption|injection G as<-;contradiction].
Qed.
Definition YavN len:=YI YagT+
(YI YagT+match YdJ(fun _=>None)YQy with Some price=>price|None=>0 end)*len.
Theorem YavO {F} (s t:state 64 F)n pc r k:
mapped s ->Ya s(strlit "n")n ->Ya s(strlit "pc")pc ->
w2n n+32<dimword 64 ->evaluate(YagT,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YagT s=Some k ->k<=YavN(w2n n-w2n pc).
Proof.
intros Map Len Pc Fit E Good W;unfold YavN.
lazymatch goal with|- context[match ?quote with Some _=>_|None=>_ end] =>
let norm:=eval vm_compute in quote in change quote with norm end.
eapply(Ynt YI Yagn YQy(YavL n));
[|split;[exact Map|split;[exact Len|exists pc;auto]]|exact E|exact Good|exact W].
intros st j flag res u[M[N[p[P ->]]]]G NZ Pos Run Ok.
pose proof(YavM st p n flag P N G NZ)as Active.
split.
- intros h J;let price:=eval vm_compute in(YdJ(fun _=>None)YQy)in
lazymatch price with Some ?cost=>
refine(@Ye6 F(fun _=>None)_ YQy cost _(dec_clock st)res u h M Run Ok J);
[intros f args b sh z _ Q;discriminate Q|vm_compute;reflexivity]end.
- destruct res as[exit|];[destruct exit|];try lia.
+exfalso;exact(YEd YQy eq_refl _ _ Run).
+destruct(YavK(dec_clock st)u p P Run)as(d&Width&Next).
pose proof(YoX(strlit "n")YQy 0 eq_refl(dec_clock st)n N)as Same.
rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(w2n n-w2n(p+d)%w);split.
*unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
*split;[exact(YQ _ _ _ _ Run M)|split;[exact Same|exists(p+d)%w;auto]].
Qed.
Lemma YavP len:YavN len=4+105*len.
Proof. reflexivity. Qed.
End Qa5r.

Module Qa5s.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU QQ.
Lemma YavQ {F} (s t:state 64 F)ret:
code s=Yi ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return ret),t) ->
exists p q,ret=ValWord p/\ FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord p) /\
memory t=memory s/\ globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q) /\
exists sp,FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n q<=w2n sp.
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
apply Y2m in First;[|exact C];destruct First as(Test&Next).
destruct(YOa _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8X _ _ _ _ Diff)as(lim&p&High&Plocal&_).
cbn[eval set_var set_locals locals]in Plocal;rewrite FLOOKUP_UPDATE in Plocal;injection Plocal as ->.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
apply Y2m in Second;[|exact C];destruct Second as(Test2&End).
destruct(YOa _ _ _ Test2)as(sp&q&High2&Qlocal&Order).
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as ->.
apply(YavJ _ _ _ p q _)in End;try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
exists p,q;destruct End as(-> &M&G);repeat split;try assumption;try reflexivity;exists sp;auto.
Qed.


Definition YavR:=after_memory_allocation(Yh guestFn_frame_new).
Definition YavS:=DecCall(strlit "mem")One(strlit "frame_mem_alloc") [panLang.Const(n2w 1024)]YavR.


Lemma YavT {F} dst rhs tail(s t:state 64 F)e val ret:
Ya s(strlit "e")e ->eval s rhs=Some(ValWord val) ->
evaluate(Seq(Store(YavA dst)rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s/\ globals u=globals s/\
(forall a,a<>(e+n2w dst)%w ->memory u a=memory s a) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros De R E;destruct(YcO _ _ _ _ _ _ E)as(u&Put&End).
destruct(Ybj _ _ _ _ Put)as[L G].
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ De)R Put)as(_&_&Other).
exists u;auto.
Qed.
Definition YavU {F} (s u:state 64 F):=exists q sp,globals u=globals s|+ (strlit "frame_mem_ptr",ValWord q) /\ FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n q<=w2n sp.
Theorem YavV {F} (s t:state 64 F)e msg mark gas bank ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "mem_mark")mark ->w2n e+280<=dimword 64 -> (w2n msg+176<=w2n e \/w2n e+280<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(YavS,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),Yj u e 64=panSem.Word gas/\ Yj u e 72=panSem.Word bank/\
Ya u(strlit "msg")msg/\ Ya u(strlit "e")e/\
(forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a) /\ t=YcQ s last(strlit "mem") /\ YavU s u/\ (mapped s ->mapped u) /\ evaluate(Y0u,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Bounds Sep Room G B E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Call&Body&Finish).
injection A as<-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
apply YavQ in Call;[|exact C];destruct Call as(p&q& -> &Prev&M&Gl&sp&High&Order).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")mark/\ Ya entry(strlit "mem")p)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0&Sr0&Mk&Mp).
destruct(YavT 224(local_arg "mem_mark")_ _ _ e mark ret De0 Mk Body)as(v&Lv&Gv&Ov&T1).
assert(Dev:Ya v(strlit "e")e/\ Ya v(strlit "mem")p)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev&Pv).
destruct(YavT 24(local_arg "mem")_ _ _ e p ret Dev Pv T1)as(w&Lw&Gw&Ow&T2).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;rewrite Lw;exact Dev).
destruct(YavT 40(panLang.Const(n2w 1024))_ _ _ e(n2w 1024)ret Dew eq_refl T2)as(y&Ly&Gy&Oy&T3).
assert(Keys:Ya y(strlit "e")e/\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory y a=memory s a).
{ intros a Above;rewrite Oy,Ow,Ov;[exact(f_equal(fun f=>f a)M)|..];intro Eq;subst a;rewrite !Yq in Above by lia;lia. }
assert(Offset:forall i,i<=48 -> (w2n(msg+n2w i)%w<w2n e \/w2n e+280<=w2n(msg+n2w i)%w))by(intros;rewrite Yq by lia;lia).
destruct(YavH y last e msg gas bank ret DeY SrY Bounds Sep Room)as(u&Lu&Gu&Reg&Bank&Outside&End);
[unfold Yj;rewrite Far by(apply Offset;lia);exact G|unfold Yj;rewrite Far by(apply Offset;lia);exact B|exact T3|].
assert(Change:YavU s u)by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Map:mapped s ->mapped u).
{ intros[Code Dom];rewrite Finish in Ct,Dt;change(code last=code s)in Ct;change(memaddrs last=memaddrs s)in Dt.
pose proof(evaluate_code_invariant _ _ _ _ End)as Cl;pose proof(proj1(evaluate_invariants _ _ _ _ End))as Dl;split;congruence. }
exists u,last;repeat first[assumption|reflexivity|split];try solve[unfold Ya;rewrite Lu;assumption].
intros a Above;rewrite Outside,Far by exact Above;reflexivity.
Qed.
End Qa5s.

Module Qa5t.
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

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QdU Qay.
Local Opaque evaluate.
Import QbL QaD Qhm Qa6 Qa2P Qa3R QjK Qi0 Qa3S QQi Qa5r QxH QtP Qc9 QpD Qc7 QoV.
Lemma YavW {F} key sh f args tail a b(s:state 64 F) (post:state 64 F ->Prop) :
mapped s ->
(forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->
let entry:=set_locals ls(dec_clock s)in YbL entry body a/\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) ->post u) ->
(forall(u:state 64 F)v,mapped u ->post u ->YbL(set_var key v(set_locals(locals s)u))tail b) ->
YbL s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection W as<-;lia].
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


Definition YavX:=match Yh guestFn_compute_jumpdests with DecCall _ _ _[a]_=>a|_=>panLang.Const(n2w 0)end.
Definition YavY:=panLang.Call(Some(None,None)) (strlit "memzero") [Var Local(strlit "bm");YavX].
Definition YavZ:=panLang.Return(Var Local(strlit "bm")):prog 64.
Definition Yava:=Seq YavY(Dec(strlit "pc")One(panLang.Const(n2w 0)) (Seq YagT YavZ)).
Lemma Yavb:Yh guestFn_compute_jumpdests=
DecCall(strlit "bm")One(strlit "scratch_alloc") [YavX]Yava.
Proof. reflexivity. Qed.
Definition Yavc:=(YaX YZb(strlit "scratch_alloc"),YdJ(YaX YZb)YavY).
Lemma Yavd:Yavc=(Some 83,Some 2590459777797).
Proof. vm_compute;reflexivity. Qed.
Definition Yave bytes clear:=10+(83+(1+(clear+(2+(1+(YavN bytes+2)))))).


Local Opaque YZb YaX.
Theorem Yavf {F} (s:state 64 F)n clear:mapped s ->Ya s(strlit "n")n ->
w2n n+32<dimword 64 -> (forall u:state 64 F,mapped u ->Ya u(strlit "n")n ->YbL u YavY clear) ->YbL s(Yh guestFn_compute_jumpdests) (Yave(w2n n)clear).
Proof.
intros M N Fit ClearPrice;rewrite Yavb;unfold Yave.
refine(YavW _ _ _ _ _ 83 _ s(fun _=>True)M _ _).
- intros ps p sh ls L;split;[|auto];intros r t k;exact(YaOX _ _ _ _ _ L(f_equal fst Yavd) (set_locals ls(dec_clock s))r t k M).
- intros u v Mu _;set(entry:=set_var(strlit "bm")v(set_locals(locals s)u)).
assert(Ne:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
apply(YsB entry _ _ clear).
+exact(ClearPrice entry Mu Ne).
+intros z Clear;destruct(YxT _ _ _ _ Clear)as(Lz&_).
assert(Nz:Ya z(strlit "n")n)by(unfold Ya;rewrite Lz;exact Ne).
pose proof(YQ _ _ _ _ Clear Mu)as Mz.
intros r t k E Ok W;refine(YqP _ _ _ _ _ _ _ _ _ _ E Ok W).
intros init[= <-]t' r' k';set(st:=set_var(strlit "pc") (ValWord(n2w 0))z).
apply(YGU YagT YavZ(YavN(w2n n))2 st Mz).
*assert(Keys:Ya st(strlit "n")n/\ Ya st(strlit "pc") (n2w 0))by
(unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Keys as[Ln Pc];intros o y h Run Good Cost.
pose proof(YavO st y n(n2w 0)o h Mz Ln Pc Fit Run Good Cost)as Price.
change(w2n(n2w 0:word 64))with 0 in Price;rewrite N.sub_0_r in Price;exact Price.
*apply(Ye6 _(@YaOX F));reflexivity.
Qed.
End Qa5t.

Module Qa5u.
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

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QdU Qay.
Local Opaque evaluate.
Import QbL QaD Qhm Qa6 Qa2P Qa3R QjK Qi0 Qa3S QQi QZ QaG Qak QaK Qaw Qa5r Qag QcD.
Definition Yavg(pc:word 64):=8*(w2n pc/64).
Definition YM6(len:word 64):=8*((w2n len+63)/64)+8.
Definition Yavh:=match YagU with If _(Store a _)_=>a|_=>panLang.Const(n2w 0)end.
Lemma Yavi {F} (s:state 64 F)bm pc:
Ya s(strlit "bm")bm ->Ya s(strlit "pc")pc ->
eval s Yavh=Some(ValWord(bm+n2w(Yavg pc))%w).
Proof.
intros B P;cbn[Yavh YagU YQy YagT Yh guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite B,P.
change(Some(ValWord(bm+((word_lsr pc 6*n2w 8)+n2w 0))%w)=Some(ValWord(bm+n2w(Yavg pc))%w)).
rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n(word_lsr pc 6))at 1.
rewrite word_mul_n2w,w2n_lsr;unfold Yavg;rewrite N.mul_comm;reflexivity.
Qed.
Lemma Yavj pc len:w2n pc<w2n len ->Yavg pc+8<=YM6 len.
Proof.
intros Less;unfold YM6,Yavg.
assert(w2n pc/64<=(w2n len+63)/64)by(apply N.Div0.div_le_mono;lia);lia.
Qed.
Import Qgs QcK Qa5s QFo.
Definition Yavk:=match YagU with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition Yavl:=match YagU with If _ p _=>p|_=>panLang.Skip end.
Definition Yavm:=match YagU with If _ _ p=>p|_=>panLang.Skip end.
Definition Yavn {F} (s t:state 64 F)bm len:=
globals t=globals s/\ forall a,Yxa bm(YM6 len)a ->memory t a=memory s a.
Lemma Yavo {F} (s t:state 64 F)bm pc len:
code s=Yi ->Ya s(strlit "bm")bm ->Ya s(strlit "pc")pc ->
w2n pc<w2n len ->w2n bm+YM6 len<=dimword 64 ->
evaluate(YagU,s)=(None,t) ->Yavn s t bm len.
Proof.
intros C B P Active Room E.
change(evaluate(If Yavk Yavl Yavm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s Yavk)as[[[flag]| | ]|]in E;try discriminate E.
destruct(negb _)in E.
- destruct(YtD _ _ _ _ E)as(v&V);destruct(Yw9 _ _ _ _ V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Yavi s bm pc B P)V E)as(_&Put&Other).
destruct(Ybj _ _ _ _ E)as(_&G);split;[exact G|].
intros a Out;apply Other;intro Eq;subst a;pose proof(Yavj _ _ Active)as Offset.
unfold Yxa in Out;rewrite Yq in Out by lia;lia.
- pose proof(Yf5 no_reads(@Yg5 F)Yavm eq_refl s t None C E)as Equal.
split;[exact(f_equal snd Equal)|intros a _;exact(f_equal(fun pair=>fst pair a)Equal)].
Qed.
Lemma Yavp {F} (s t:state 64 F)bm pc len:
code s=Yi ->Ya s(strlit "bm")bm ->Ya s(strlit "pc")pc ->
w2n pc<w2n len ->w2n bm+YM6 len<=dimword 64 ->
evaluate(YQy,s)=(None,t) ->Yavn s t bm len.
Proof.
intros C B P Active Room E.
destruct(YdU _ _ _ _ _ _ E)as(byte&u&Read&Inner& ->).
destruct(YdU _ _ _ _ _ _ Inner)as(init&v&_&Body& ->).
destruct(Ya4 _ _ _ _ Body)as(mid&Choice&Inc).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st)in Choice end.
assert(Ke:Ya entry(strlit "bm")bm/\ Ya entry(strlit "pc")pc)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ke as[Be Pe];destruct(Yavo entry mid _ _ _ C Be Pe Active Room Choice)as[G Mem].
destruct(YcX _ _ _ _ Inc)as(next&Val& ->);split;[exact G|exact Mem].
Qed.
Lemma Yavq {F} (s t:state 64 F)bm len pc r:
code s=Yi ->Ya s(strlit "pc")pc ->Ya s(strlit "bm")bm ->
Ya s(strlit "n")len ->w2n bm+YM6 len<=dimword 64 ->
evaluate(YagT,s)=(r,t) ->
(r=None ->Yavn s t bm len/\ Ya t(strlit "bm")bm) /\
(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc r t;remember(clock s)as k eqn:K;revert s K.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->pc r t C P B N Room Run.
change(evaluate(While Yagn YQy,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Yagn)as[[[flag]| | ]|]eqn:G;try solve[injection Run as<- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ injection Run as<- <-;split;[intros _;split;[split;auto|exact B]|discriminate]. }
destruct(clock s=?0)eqn:Zero;[injection Run as<- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(YQy,dec_clock s))as[[exit|]u]eqn:Step.
{ pose proof(Yio YQy eq_refl _ _ _ Step)as Fall.
destruct exit;try contradiction;injection Run as<- <-;split;discriminate. }
assert(Active:w2n pc<w2n len)by(eapply YavM;[exact P|exact N|exact G|intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence]).
destruct(Yavp(dec_clock s)u bm pc len C B P Active Room Step)as(Gl&Mem).
assert(Next:Ya u(strlit "n")len/\ Ya u(strlit "bm")bm).
{ split;[pose proof(YoX(strlit "n")YQy 0 eq_refl(dec_clock s)len N)as V|
pose proof(YoX(strlit "bm")YQy 0 eq_refl(dec_clock s)bm B)as V];rewrite Step,(proj1 WORD_ADD_0)in V;exact V. }
destruct Next as[Nu Bu];destruct(YavK(dec_clock s)u pc P Step)as(d&Width&Pu).
assert(Sm:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Step)as H;cbn[clock dec_clock set_clock]in H;lia).
destruct(IH _ Sm u eq_refl _ r t(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Pu Bu Nu Room Run)as[Done NoRet].
split;[|exact NoRet];intros ->;destruct(Done eq_refl)as([Gt Mt] &Bt);split;[split;[exact(eq_trans Gt Gl)|intros a Out;rewrite Mt by exact Out;apply Mem,Out]|exact Bt].
Qed.
Import Qa5t QiS QQt Qim Qdt.
Import alignment.
Lemma Yavr {F} (s:state 64 F)len:
Ya s(strlit "n")len ->w2n len+63<dimword 64 ->
eval s YavX=Some(ValWord(n2w(YM6 len))).
Proof.
intros N Fit;cbn[YavX Yh guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite N.
change(Some(ValWord((word_lsr(len+(n2w 63+n2w 0))%w 6*n2w 8)+(n2w 8+n2w 0))%w)=Some(ValWord(n2w(YM6 len)))).
rewrite !(proj1 WORD_ADD_0);rewrite<-(n2w_w2n(word_lsr(len+n2w 63)%w 6))at 1.
rewrite word_mul_n2w,word_add_n2w,w2n_lsr,Yq by exact Fit.
unfold YM6;change(2^6)with 64;rewrite N.mul_comm;reflexivity.
Qed.
Lemma Yavs len:w2n len+63<dimword 64 ->YM6 len+32<dimword 64.
Proof. intro H;unfold YM6;change(dimword 64)with 18446744073709551616 in*;lia. Qed.
Lemma Yavt len:YAE(YAE 0(YM6 len)32) (YM6 len)8=YM6 len.
Proof.
unfold YM6,YAE,chunk_count;set(k:=(w2n len+63)/64);lia.
Qed.
Theorem Y2z {F} (s t:state 64 F)len fp sp ret:
code s=Yi ->Ya s(strlit "n")len ->w2n len+63<dimword 64 ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->
evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
exists bm,ret=ValWord bm/\ w2n fp<=w2n bm/\ w2n bm+YM6 len<=w2n sp/\
globals t=globals s|+ (strlit "scratch_ptr",ValWord bm) /\
forall a,Yxa bm(YM6 len)a ->memory t a=memory s a.
Proof.
intros C N Fit Fp Sp Order Run;rewrite Yavb in Run.
pose proof(Yavs len Fit)as Small.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&u&last&A&L&Alloc&Body& ->).
cbn[extra.OPT_MMAP]in A;rewrite(Yavr s len N Fit)in A;injection A as<-.
unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyT(n2w(YM6 len))_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S0&F0&Low&Room& -> &Mem&Gl).
change(globals(set_locals _(dec_clock s)))with(globals s)in S0,F0.
rewrite Fp in F0;injection F0 as<-;rewrite Sp in S0;injection S0 as<-.
set(bm:=Yp4(n2w(YM6 len))sp)in*;specialize(Room Order);rewrite w2n_n2w,N.mod_small in Room by lia.
assert(Al:aligned 3 bm=true)by(unfold bm,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Keys:Ya entry(strlit "bm")bm/\ Ya entry(strlit "n")len)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Keys as[Bm Ne];destruct(Yql _ _ _ _ _ _ Body)as(vs&b&lc&sh&res&z&Args&L&Clear&Scan).
change(extra.OPT_MMAP(eval entry) [Var Local(strlit "bm");YavX]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval entry(Var Local(strlit "bm")))with(FLOOKUP(locals entry)(strlit "bm"))in Args;rewrite Bm,(Yavr entry len Ne Fit)in Args;injection Args as<-.
destruct(Y4L entry z(YM6 len)bm _ _ _ _ Small(Yavt len) (eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Clear)as(Gz&Outside).
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init&v& [= <-] &Loop& ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in Loop end.
assert(K:Ya start(strlit "pc") (n2w 0) /\ Ya start(strlit "n")len/\ Ya start(strlit "bm")bm)
by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct K as(P0&Ns&Bs).
change(evaluate(Seq YagT YavZ,start)=(Some(panSem.Return ret),v))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(YagT,start))as[r mid]eqn:ScanLoop.
destruct(Yavq start mid bm len(n2w 0)r(eq_trans(evaluate_code_invariant _ _ _ _ Clear) (eq_trans Cu C))P0 Bs Ns ltac:(pose proof(w2n_lt sp);lia)ScanLoop)as[Frame NoRet].
destruct r as[exit|];[injection Loop as -> ->;contradiction(NoRet ret eq_refl)|].
destruct(Frame eq_refl)as([Gmid High] &Ptr).
pose proof(YtR _ _ _ _ Loop)as V;change(FLOOKUP(locals mid) (strlit "bm")=Some ret)in V;rewrite Ptr in V;injection V as<-.
apply YK1 in Loop;subst v.
exists bm;repeat split;try assumption;try reflexivity.
- change(globals mid=globals s|+ (strlit "scratch_ptr",ValWord bm));rewrite Gmid;change(globals z=globals s|+ (strlit "scratch_ptr",ValWord bm));rewrite Gz;exact Gl.
- intros a Out;change(memory mid a=memory s a);rewrite High by exact Out;change(memory z a=memory s a);rewrite Outside by exact Out;exact(f_equal(fun m=>m a)Mem).
Qed.
End Qa5u.

Module Q0P.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU Qa5u Qa5r Qa5t.
Definition after_bitmap:=match Y0u with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Theorem Yavu {F} (s t:state 64 F)e msg fp sp len gas bank ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s e 64=panSem.Word gas ->Yj s e 72=panSem.Word bank ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)bm,(forall a,w2n e+280<=w2n a ->memory u a=memory s a) /\Yj u e 64=panSem.Word gas/\ Yj u e 72=panSem.Word bank/\
Yj u e 80=panSem.Word bm/\ Ya u(strlit "e")e/\ Ya u(strlit "msg")msg/\
w2n fp<=w2n bm/\ w2n bm+YM6 len<=w2n sp/\
globals u=globals s|+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s ->mapped u) /\ memory t=memory last/\ globals t=globals last/\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybd s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Y2z entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbH next u _(local_arg "jd")_ bm(Ybd next _ _(n2w 80)En)Jd Put)as(_&New&Other).
destruct(Ybj _ _ _ _ Put)as(Lu&Gu).
assert(Transfer:forall i,i<80 ->Yj u e i=Yj s e i).
{ intros i Small;unfold Yj;rewrite Other;[change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(MapU:mapped s ->mapped u)by(intro Map;apply(YQ _ _ _ _ Put);exact(YQ _ _ _ _ Call Map)).
assert(Far:forall a,w2n e+280<=w2n a ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;right;lia|intro Eq;subst a;rewrite Yq in Above by lia;lia]. }
exists u,last,bm;repeat first[assumption|reflexivity|split];try solve[unfold Ya;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
Theorem Yavv {F} (s t:state 64 F)e msg fp sp len gas bank ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s e 64=panSem.Word gas ->Yj s e 72=panSem.Word bank ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)bm,Yj u e 64=panSem.Word gas/\ Yj u e 72=panSem.Word bank/\
Yj u e 80=panSem.Word bm/\ Ya u(strlit "e")e/\ Ya u(strlit "msg")msg/\
w2n fp<=w2n bm/\ w2n bm+YM6 len<=w2n sp/\
globals u=globals s|+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s ->mapped u) /\ memory t=memory last/\ globals t=globals last/\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof. intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(Yavu s t e msg fp sp len gas bank ret C De Sr Fp Sp Order Below Room Len Fit G B E)
as(u&last&bm&_&Rest);exists u,last,bm;exact Rest. Qed.
End Q0P.

Module QOF.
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
Import QT QN QU QaZ Qaw Qnu Qgs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yavw {F} (s t:state 64 F) (fp sp:word 64)bytes(ret:panSem.v 64):=
exists base low,ret=ValWord base/\ w2n fp<=w2n low/\ w2n low<=w2n base/\ w2n base+bytes<=w2n sp/\
globals t=globals s|+ (scratch_key,ValWord low) /\
forall a,Yxa base bytes a ->memory t a=memory s a.
Lemma header_allocation {F} key bytes tail(s t:state 64 F)fp sp ret:
code s=Yi ->FLOOKUP(globals s)YAf=Some(ValWord fp) ->
FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->bytes<dimword 64 ->
(forall(entry last:state 64 F)base,code entry=Yi ->locals entry=locals s|+ (key,ValWord base) ->
Yav3 entry(globals s)fp base ->w2n base+bytes<=dimword 64 ->
evaluate(tail,entry)=(Some(panSem.Return ret),last) ->
Yav8 entry last(globals s)fp base base bytes ret) ->
evaluate(DecCall key One(strlit "scratch_alloc") [panLang.Const(n2w bytes)]tail,s)=(Some(panSem.Return ret),t) ->
Yavw s t fp sp bytes ret.
Proof.
intros C Fp Sp Ord Fit Finish E.
destruct(Yav6 key(panLang.Const(n2w bytes))tail s t fp sp ret C Fp Sp Ord eq_refl E)as(u&last&base&b&V&L&M&Cu&Gu&Low&Room&Mt&Gt&Tail).
injection V as<-;rewrite w2n_n2w,N.mod_small in Room by exact Fit.
destruct(Finish u last base Cu L(conj Gu(conj Fp Low))ltac:(pose proof(w2n_lt sp);lia)Tail)as(-> & (low& (G&F0&Order) &Le) &Out).
exists base,low;repeat split;try assumption;try congruence;try reflexivity.
intros a O;rewrite Mt,Out,M by exact O;reflexivity.
Qed.
Definition Yavx:=match Yh guestFn_lst_new_scratch with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem Yavy {F} (s t:state 64 F)fp sp cap ret:
code s=Yi ->Ya s(strlit "cap")cap ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->evaluate(Yh guestFn_lst_new_scratch,s)=(Some(panSem.Return ret),t) ->
Yavw s t fp sp 24 ret.
Proof.
intros C Cap Fp Sp Ord E;refine(header_allocation(strlit "l")24 Yavx s t fp sp ret C Fp Sp Ord ltac:(vm_compute;reflexivity)_ E).
intros entry last base Cu L A Room Tail.
apply(Yav9(strlit "l")24 Yavx[strlit "cap"]eq_refl entry last _ _ _ _ _ Cu A);[| |exact Room|exact Tail].
- unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- intros k[<-|[]];rewrite L,FLOOKUP_UPDATE;exists(panSem.Word cap);exact Cap.
Qed.
Definition Yavz:=match Yh guestFn_htab_new_scratch with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition table_fields:=match Yavz with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition table_names:=List.map strlit["key_len";"stride";"cap";"ncap"].
Lemma Yaw0:scratch_fields(strlit "t")88 table_names table_fields=true.
Proof. reflexivity. Qed.
Theorem Yaw1 {F} (s t:state 64 F)fp sp keylen cap ret:
code s=Yi ->Ya s(strlit "key_len")keylen ->Ya s(strlit "cap")cap ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
Yavw s t fp sp 88 ret.
Proof.
intros C Key Cap Fp Sp Ord E;refine(header_allocation(strlit "t")88 Yavz s t fp sp ret C Fp Sp Ord ltac:(vm_compute;reflexivity)_ E).
intros entry last base Cu L A Room Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
destruct(Yw9 _ _ _ _ V)as(stride& ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")cap)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord]in Guard.
assert(Fields:exists(st:state 64 F),code st=code entry/\ globals st=globals entry/\ memory st=memory entry/\
Ya st(strlit "t")base/\ YCa table_names st/\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context[if negb ?b then _ else _]=>destruct(negb b)in Guard end.
- rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;
unfold before;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first[reflexivity|exact Key|exact Cap].
- rewrite(evaluate_eqn panLang.Skip)in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;
unfold before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first[reflexivity|exact Key|exact Cap]. }
destruct Fields as(st&Cst&Gst&Mst&Base&Scalars&Done).
assert(Ast:Yav3 st(globals s)fp base)by(unfold Yav3;rewrite Gst;exact A).
destruct(Yav9 _ _ _ _ Yaw0 st z _ _ _ _ _(eq_trans Cst Cu)Ast Base Scalars Room Done)
as(-> &Low&Outside);split;[reflexivity|split;[exact Low|intros a O;change(memory z a=memory entry a);rewrite Outside,Mst by exact O;reflexivity]].
Qed.
End QOF.

Module QTe.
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
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition scratch_below {F} (s:state 64 F)fp(e:word 64):=
exists sp,FLOOKUP(globals s)YAf=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Definition Yaw2 {F} (limit:N) (p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->w2n e+280<=dimword 64 ->
w2n e<=w2n a<w2n e+limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->scratch_below t fp e/\ memory t a=memory s a.
Lemma Yaw3 {F limit} off rhs p:limit<=w2n off<280 -> @Yaw2 F limit p ->
@Yaw2 F limit(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Safe s t fp e a ret M A E Room Band Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(Ybj _ _ _ _ Put)as(L&G).
assert(Au:scratch_below u fp e)by(unfold scratch_below;rewrite G;exact A).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite L;exact E).
destruct(Safe u t fp e a ret(YQ _ _ _ _ Put M)Au Eu Room Band Tail)as(At&Eq).
split;[exact At|rewrite Eq].
apply(YrW s u(QU.increment(strlit "e")off)rhs(e+off)%w(w2n e+limit)M(Ybd _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma Yaw4 {F limit} : @Yaw2 F limit(panLang.Return(Var Local(strlit "e"))).
Proof. intros s t fp e a ret M A E Room Band Run;apply YK1 in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma Yaw5 {F} (s t:state 64 F)fp sp e sz a ret:
w2n sp<=w2n e ->w2n e<=w2n a ->Yavw s t fp sp sz ret ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->scratch_below t fp e/\ memory t a=memory s a.
Proof.
intros Bound Hi(base&low&_&Order&Below&Size&G&Mem)Fp;split.
- exists low;rewrite G,!FLOOKUP_UPDATE;repeat split;auto;lia.
- apply Mem;right;lia.
Qed.
Definition Yaw6 {F} f args:=forall(s t:state 64 F)vs p ls sh fp e a ret,
mapped s ->scratch_below s fp e ->w2n e<=w2n a ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->scratch_below t fp e/\ memory t a=memory s a.
Lemma Yaw7 {F limit} k f args tail:k<>strlit "e" -> @Yaw6 F f args -> @Yaw2 F limit tail ->
@Yaw2 F limit(DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp e a ret M A E Room Band Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
destruct(Call s u vs pc ls sh fp e a v M A(proj1 Band)V L B)as(Au&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Eu:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact E).
destruct(Safe entry last fp e a ret(YQ _ _ _ _ B M)Au Eu Room Band Tail)as(At&Eq).
split;[exact At|exact(eq_trans Eq Mem)].
Qed.
Lemma Yaw8 {F} : @Yaw6 F(strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp&Fp&Sp&Order&Below)Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Yaw5 entry t fp sp e 24 a ret Below Hi
(Yavy entry t fp sp(n2w 4)ret(proj1 M)eq_refl Fp Sp Order B)Fp).
Qed.
Lemma Yaw9 {F} : @Yaw6 F(strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp&Fp&Sp&Order&Below)Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Yaw5 entry t fp sp e 88 a ret Below Hi
(Yaw1 entry t fp sp(n2w 20) (n2w 4)ret(proj1 M)eq_refl eq_refl Fp Sp Order B)Fp).
Qed.
Definition count_reads:=YaEw no_reads(strlit "htab_count").
Lemma YawA:count_reads(strlit "htab_count")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YawB {F} args:@Yaw6 F(strlit "htab_count")args.
Proof.
intros s t vs p ls sh fp e a ret M A Hi V L B;rewrite(proj1 M)in L.
pose proof(YaEx _ _(@Yg5 F)_ YawA _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yi)B)as Eq.
pose proof(f_equal snd Eq)as G;change(globals t=globals s)in G;split;[unfold scratch_below;rewrite G;exact A|exact(f_equal(fun d=>fst d a)Eq)].
Qed.
Lemma YawC {F limit} k args tail:k<>strlit "e" -> @Yaw2 F limit tail ->
@Yaw2 F limit(Seq(Call(Some(Some(Local,k),None)) (strlit "htab_count")args)tail).
Proof.
intros Diff Safe s t fp e a ret M A E Room Band Run.
set(p:=Call(Some(Some(Local,k),None)) (strlit "htab_count")args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[ex|]u]eqn:Call.
{ injection Run as -> ->;exfalso;exact(Ymh p eq_refl _ _ _ Call). }
assert(Eq:Yy u=Yy s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[vs|]in Call;try discriminate Call;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L in Call;try discriminate Call.
destruct(clock s=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct(evaluate(b,_))as[[res|]z]eqn:Body in Call;[destruct res|];try discriminate Call.
destruct(negb _)in Call;try discriminate Call;destruct(is_valid_value _ _ _ _)in Call;try discriminate Call;injection Call as<-.
rewrite(proj1 M)in L;exact(YaEx _ _(@Yg5 F)_ YawA _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yi)Body). }
pose proof(f_equal snd Eq)as G;change(globals u=globals s)in G.
assert(Au:scratch_below u fp e)by(unfold scratch_below;rewrite G;exact A).
pose proof(Ya5S(strlit "e")k(strlit "htab_count")args ltac:(congruence)s e E)as Keep;unfold Q2U.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct(Safe u t fp e a ret(YQ _ _ _ _ Call M)Au Keep Room Band Run)as(At&Last).
split;[exact At|exact(eq_trans Last(f_equal(fun d=>fst d a)Eq))].
Qed.
Definition YawD {F}:=@Yaw2 F 88.
Definition YawE {F}:=@Yaw3 F 88.
Definition YawF {F}:=@Yaw7 F 88.
Definition YawG {F}:=@YawC F 88.
Definition YawH {F}:=@Yaw4 F 88.

Theorem YawI {F}:@YawD F after_bitmap.
Proof.
apply(YawF(strlit "logs") (strlit "lst_new_scratch")_ _ ltac:(discriminate) (@Yaw8 F)).
do 3(apply YawE;[split;vm_compute;congruence|]).
apply(YawF(strlit "del") (strlit "htab_new_scratch")_ _ ltac:(discriminate) (@Yaw9 F)).
do 3(apply YawE;[split;vm_compute;congruence|]).
apply(YawF(strlit "acc_n") (strlit "htab_count")_ _ ltac:(discriminate) (@YawB F _)).
apply YawE;[split;vm_compute;congruence|].
apply YawG;[discriminate|].
do 4(apply YawE;[split;vm_compute;congruence|]).
apply YawH.
Qed.

Definition YawJ:=match after_bitmap with DecCall _ _ _ _(Seq _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Theorem YawK {F}:@Yaw2 F 120 YawJ.
Proof.
apply(Yaw7(strlit "del") (strlit "htab_new_scratch")_ _ ltac:(discriminate) (@Yaw9 F)).
do 3(apply Yaw3;[split;vm_compute;congruence|]).
apply(Yaw7(strlit "acc_n") (strlit "htab_count")_ _ ltac:(discriminate) (@YawB F _)).
apply Yaw3;[split;vm_compute;congruence|].
apply YawC;[discriminate|].
do 4(apply Yaw3;[split;vm_compute;congruence|]).
apply Yaw4.
Qed.
End QTe.

Module Qk4.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU Qa5s QQt QQ.
Definition child_arena {F} (s:state 64 F) (e:word 64):=exists fp sp,
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Lemma YawL {F} p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->mapped t ->mapped s.
Proof.
intros Run[C D];split;[rewrite<-(evaluate_code_invariant _ _ _ _ Run);exact C|
rewrite<-(proj1(evaluate_invariants _ _ _ _ Run));exact D].
Qed.
Theorem YawM {F} (s t:state 64 F)e msg sm fm gas bank ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 -> (w2n msg+176<=w2n e \/w2n e+280<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(YaMc,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty") /\Yj u e 64=panSem.Word gas/\ Yj u e 72=panSem.Word bank/\
Ya u(strlit "msg")msg/\ Ya u(strlit "e")e/\
(forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a) /\
memory t=memory last/\ globals t=globals last/\ (mapped s ->mapped u) /\ (child_arena s e ->child_arena u e) /\ evaluate(Y0u,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Sm Fm Align Bounds Sep Room G B E.
destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
destruct(Y4L s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YzF in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(YyT(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yp4(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\
Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(YavT 208(local_arg "stack_mark")_ _ _ e sm ret De0 Sm0 Stores)as(x&Lx&Gx&Ox&T1).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YavT 8(local_arg "stk")_ _ _ e stack ret Ex Sx T1)as(y&Ly&Gy&Oy&T2).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YavT 232(panLang.Const(n2w 32))_ _ _ e(n2w 32)ret Ey eq_refl T2)as(w&Lw&Gw&Ow&Tail).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)
by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory w a=memory s a).
{ intros a Above;rewrite Ow,Oy,Ox;[|..];try solve[intro Eq;subst a;rewrite !Yq in Above by lia;lia].
change(memory v a=memory s a);rewrite Mem;apply Clean;exact Above. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Offset:forall i,i<=48 -> (w2n(msg+n2w i)%w<w2n e \/w2n e+280<=w2n(msg+n2w i)%w))by(intros;rewrite Yq by lia;lia).
assert(Mw:mapped s ->mapped w)by(intro Map;apply(YawL _ _ _ _ Tail);exact(YQ _ _ _ _ E Map)).
destruct(YavV w endstate e msg fm gas bank ret Cw Ew Sw Fw Bounds Sep Room)as(u&last&Gas&Bank&Msg&Frame&Out& -> & (q&sp&Gu&Spw&Order) &MapU&End);
[unfold Yj;rewrite Far by(apply Offset;lia);exact G|unfold Yj;rewrite Far by(apply Offset;lia);exact B|exact Tail|].
assert(Map:mapped s ->mapped u)by auto.
assert(Arena:child_arena s e ->child_arena u e).
{ intros(oldfp&oldsp&Gfp&Gsp&Ordered&Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as<-;rewrite Gz,Gfp in Low;injection Low as<-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as<-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(Key:FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty")).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;reflexivity. }
exists u,last;repeat first[assumption|reflexivity|split].
intros a Above;rewrite Out,Far by exact Above;reflexivity.
Qed.







Lemma YawN {F} (s t:state 64 F)name key pc ls sh ret:
FLOOKUP(code s)name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code(code s)name[]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
memory t=memory s.
Proof.
intros Fn L E;unfold lookup_code in L;rewrite Fn in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;try discriminate E;destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem YawO {F} (s t:state 64 F)msg fp sp gas bank ret:
code s=Yi ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)child,FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty") /\ret=ValWord child/\ w2n fp<=w2n child/\ w2n child+280<=w2n sp/\
Ya u(strlit "e")child/\ Ya u(strlit "msg")msg/\
Yj u child 64=panSem.Word gas/\ Yj u child 72=panSem.Word bank/\
memory t=memory last/\ globals t=globals last/\ (mapped s ->mapped u) /\ child_arena u child/\ (forall a,(w2n a<w2n child \/w2n child+280<=w2n a) ->memory u a=memory s a) /\ evaluate(Y0u,u)=(Some(panSem.Return ret),last).
Proof.
intros C Msg Fp Sp Order Sep Bound G B E.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;pose proof(YawN s _ _ _ _ _ _ _ SM Look M)as Mu.
destruct(YaMe _ _ _ _ _ _ _ _ _ SM Sp Look M)as(Gu&Cu& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc' &ls' &sh' &m&v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
pose proof(YawN mid _ _ _ _ _ _ _ FM Look' M')as Mv.
assert(FpM:FLOOKUP(globals mid) (strlit "frame_mem_ptr")=Some(ValWord fp))by(change(globals mid)with(globals u);rewrite Gu;exact Fp).
destruct(YaMe _ _ _ _ _ mid _ _ _ FM FpM Look' M')as(Gv&Cv& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail')as(vs&pc'' &ls'' &sh'' &ptr&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YzF in Look''.
destruct(_&&_)%bool in Look'';[injection Look'' as<- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyT(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(p&low&S0&F0&Above&Room& -> &Mz&Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu,Sp in S0;rewrite Gv,Gu,Fp in F0;injection S0 as<-;injection F0 as<-.
specialize(Room Order);set(e:=Yp4(n2w 280)sp)in*;change(w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "stack_mark")sp/\ Ya entry(strlit "mem_mark")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De&Sr&Stack&Mark).
assert(Al:aligned 3 e=true)by(unfold e,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
change(memory z=memory v)in Mz;change(memory v=memory u)in Mv.
assert(Memory:memory entry=memory s)by(change(memory z=memory s);rewrite Mz,Mv,Mu;reflexivity).
assert(Ret:ret=ValWord e)by(eapply(YYc _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
destruct(YawM entry last'' e msg sp fp gas bank ret(eq_trans Cz(eq_trans Cv(eq_trans Cu C)))De Sr Stack Mark Al ltac:(pose proof(w2n_lt sp);lia)ltac:(change(w2n fp<=w2n e)in Above;lia)Bound)
as(a&endstate&Key&Reg&Reserve&MsgA&Ea&Far&Mlast&Glast&Map&Arena&End);
[unfold Yj;rewrite Memory;exact G|unfold Yj;rewrite Memory;exact B|exact Rest|].
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption||lia. }
specialize(Arena A0);assert(Ma:mapped s ->mapped a)by(intro Ms;apply Map;apply(YawL _ _ _ _ Rest);exact(YQ _ _ _ _ E Ms)).
assert(Empty:FLOOKUP(globals a)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty")).
{ rewrite Key;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;reflexivity. }
exists a,endstate,e;repeat first[assumption|reflexivity|split].
intros addr H;rewrite Far,Memory by exact H;reflexivity.
Qed.
End Qk4.

Module Qa5v.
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
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QTe QaG QY.
Lemma YawP {F} (s t:state 64 F)p rhs fp e:
scratch_below s fp e ->evaluate(Store p rhs,s)=(None,t) ->scratch_below t fp e.
Proof. intros A E;unfold scratch_below;rewrite(proj2(Ybj _ _ _ _ E));exact A. Qed.

Theorem YawQ {F} (s t:state 64 F)fp e msg ret:
mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return ret),t) ->
Yj t e 112=panSem.Word msg.
Proof.
intros M Arena E Msg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Stores& ->).
destruct(@Yaw8 F s u vs pc ls sh fp e e v M Arena ltac:(lia)V L B)as(Au&_).
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(P:Ya entry(strlit "e")e/\Ya entry(strlit "msg")msg).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YcO _ _ _ _ _ _ Stores)as(a&Logs&More).
destruct(YcO _ _ _ _ _ _ More)as(b&Flag&More').
destruct(YcO _ _ _ _ _ _ More')as(c&Ptr&Tail).
pose proof(proj1(Ybj _ _ _ _ Logs))as L1;pose proof(proj1(Ybj _ _ _ _ Flag))as L2.
assert(Eb:Ya b(strlit "e")e)by(unfold Ya;rewrite L2,L1;exact(proj1 P)).
assert(Mb:Ya b(strlit "msg")msg)by(unfold Ya;rewrite L2,L1;exact(proj2 P)).
destruct(YbH b c _(Var Local(strlit "msg"))_ msg(Ybd b _ _(n2w 112)Eb)Mb Ptr)as(_&Cell&_).
assert(Ac:scratch_below c fp e)by(exact(YawP _ _ _ _ _ _(YawP _ _ _ _ _ _(YawP _ _ _ _ _ _(Au:scratch_below entry fp e)Logs)Flag)Ptr)).
assert(Mc:mapped c)by(exact(YQ _ _ _ _ Ptr(YQ _ _ _ _ Flag(YQ _ _ _ _ Logs(YQ _ _ _ _ B M:mapped entry))))).
assert(Ec:Ya c(strlit "e")e)by(unfold Ya;rewrite(proj1(Ybj _ _ _ _ Ptr));exact Eb).
destruct(@YawK F c last fp e(e+n2w 112)%w ret Mc Ac Ec Room
ltac:(rewrite Yq by lia;lia)Tail)as(_&Keep).
change(memory last(e+n2w 112)%w=panSem.Word msg);rewrite Keep;exact Cell.
Qed.
End Qa5v.

Module QbF.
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
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QTe QaG QY QiG QbD QdU.
Definition Ybh {F} (s:state 64 F):=exists w,FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w).
Definition word_locals {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Definition YawR {F} f args:=forall(s t:state 64 F)vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->Ybh s ->w2n e<=w2n a ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e/\Ybh t/\memory t a=memory s a/\exists w,v=ValWord w.
Lemma YawS {F} (s t:state 64 F)fp sp e bytes a v:
w2n sp<=w2n e ->w2n e<=w2n a ->Yavw s t fp sp bytes v ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->Ybh s ->
scratch_below t fp e/\Ybh t/\memory t a=memory s a/\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp(w&Empty);destruct(Yaw5 _ _ _ _ _ _ _ _ Below Above Post Fp)as(Ar&Mem).
destruct Post as(base&low&R&_&_&_&G&_).
split;[exact Ar|split;[exists w;rewrite G,FLOOKUP_UPDATE;exact Empty|split;[exact Mem|exists base;exact R]]].
Qed.
Lemma YawT {F} : @YawR F(strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp&Fp&Sp&Order&Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(YawS entry t fp sp e 24 a ret Below Hi
(Yavy entry t fp sp(n2w 4)ret(proj1 M)eq_refl Fp Sp Order B)Fp Empty).
Qed.
Lemma YawU {F} : @YawR F(strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp&Fp&Sp&Order&Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(YawS entry t fp sp e 88 a ret Below Hi
(Yaw1 entry t fp sp(n2w 20) (n2w 4)ret(proj1 M)eq_refl eq_refl Fp Sp Order B)Fp Empty).
Qed.

Lemma YawV {F} args:@YawR F(strlit "htab_count")args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP Yi(strlit "htab_count")=Some([(strlit "t",One)],(Yh guestFn_htab_count,One)))by(vm_compute;reflexivity).
pose proof(Lookup)as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(YtR _ _ _ _ Run)as R;destruct(YQU _ _ _ R)as([w] & ->).
rewrite evaluate_eqn in Run;cbn[Yh guestFn_htab_count body evaluate_body]in Run;cbv[Yh guestFn_htab_count body]in R;rewrite R in Run.
destruct(_<=?_)in Run;[injection Run as<-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition scalar_field keys(rhs:exp 64):Prop:=match rhs with
|panLang.Const _|panLang.Load One _=>True|Var Local k=>List.In k keys|Var Global k=>k=strlit "evm_empty"|_=>False end.
Lemma YawW {F} keys(s:state 64 F)rhs v:
word_locals keys s ->Ybh s ->scalar_field keys rhs ->eval s rhs=Some v ->exists w,v=ValWord w.
Proof.
intros Keys(zero&G)Good R;destruct rhs;cbn[scalar_field]in Good;try contradiction.
- injection R as<-;eauto.
- destruct v0;[destruct(Keys _ Good)as(w&V);change(FLOOKUP(locals s)m=Some v)in R;rewrite V in R|subst;change(FLOOKUP(globals s)(strlit "evm_empty")=Some v)in R;rewrite G in R];injection R as<-;eauto.
- destruct s0;try contradiction;destruct(YQU _ _ _ R)as([w] & ->);exists w;reflexivity.
Qed.
Definition YawX {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->w2n e+280<=w2n a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma YawY {F} keys off rhs p:w2n off<280 ->scalar_field keys rhs ->@YawX F keys p ->
@YawX F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(YtD _ _ _ _ Store)as(v&V).
destruct(YawW _ _ _ _ K Empty Field V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd s _ _ off Ptr)V Store)as(_&_&Other).
destruct(Ybj _ _ _ _ Store)as(L&G).
rewrite(Next u t fp e a ret(YQ _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybh;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;intro Eq;subst a;unfold word_add in Sep;rewrite w2n_n2w in Sep;pose proof(N.Div0.mod_le(w2n e+w2n off) (dimword 64));lia.
Qed.

Lemma YawZ {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v:
k<>strlit "e" ->@YawR F f args ->@YawX F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->w2n e+280<=w2n a ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia)V L B)as(Au&Eu&Mem&w& ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in*.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YQ _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma Yawa {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@YawX F(k::keys)p ->@YawX F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
exact(YawZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma Yawb {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@YawX F(k::keys)p ->@YawX F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(Ymh c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
exact(YawZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem Yawc {F}:@YawX F[strlit "msg"]after_bitmap.
Proof.
apply(Yawa _(strlit "logs")_ _ _ ltac:(discriminate) (@YawT F)).
do 3(apply YawY;[vm_compute;reflexivity|cbn;auto 10|]).
apply(Yawa _(strlit "del")_ _ _ ltac:(discriminate) (@YawU F)).
do 3(apply YawY;[vm_compute;reflexivity|cbn;auto 10|]).
apply(Yawa _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
apply YawY;[vm_compute;reflexivity|cbn;auto|].
apply(Yawb _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
do 4(apply YawY;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YK1 in Run;subst;reflexivity.
Qed.
End QbF.

Module QX0.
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
Import QT QN QU QY QTe Q0P Qnu QQ QZ Qap Qk4 QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5v.
Theorem Yawd {F} (s t:state 64 F)e msg fp sp len gas bank ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s e 64=panSem.Word gas ->Yj s e 72=panSem.Word bank ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->
Yj t e 112=panSem.Word msg/\ ret=ValWord e/\ Yj t e 64=panSem.Word gas/\ Yj t e 72=panSem.Word bank/\ scratch_below t fp e.
Proof.
intros Map De Sr Fp Sp Ord Below Room Len Fit Reg Bank Run.
destruct(Yavv s t e msg fp sp len gas bank ret(proj1 Map)De Sr Fp Sp Ord Below Room Len Fit Reg Bank Run)
as(u&last&bm&G&B&Jd&Eu&Mu&Low&Size&Gu&MapU&Mt&Gt&Tail).
assert(Au:scratch_below u fp e).
{ exists bm;rewrite Gu,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Fp;lia. }
assert(Ret:ret=ValWord e)by(eapply(YYc(strlit "e")after_bitmap);[reflexivity|exact Eu|exact Tail]).
assert(Post:forall i,i<88 ->scratch_below last fp e/\ Yj t e i=Yj u e i).
{ intros i Off;unfold Yj;rewrite Mt;apply(YawI u last fp e _ ret(MapU Map)Au Eu Room);[rewrite Yq by lia;lia|exact Tail]. }
destruct(Post 64 ltac:(lia))as(Bounds&Reg').
destruct(Post 72 ltac:(lia))as(_&Bank').
split;[unfold Yj;rewrite Mt;exact(YawQ u last fp e msg ret(MapU Map)Au Eu Mu Room Tail)|].
rewrite Reg',Bank';repeat split;try assumption;unfold scratch_below in*;rewrite Gt;exact Bounds.
Qed.



Theorem Yawe {F} (s t:state 64 F)msg fp sp len gas bank ret:
mapped s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\ w2n child+280<=w2n sp/\Yj t child 112=panSem.Word msg/\
Yj t child 64=panSem.Word gas/\ Yj t child 72=panSem.Word bank/\ child_arena t child.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len Fit G B E.
destruct(YawO s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)
as(u&last&e&_&R&LowFrame&Gap&Eu&Mu&Gas&Bank&Mt&Gt&MapU& (lo&hi&Low&High&Order&Below) &Far&Run).
assert(Lu:Yj u msg 120=panSem.Word len).
{ unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len. }
destruct(Yawd u last e msg lo hi len gas bank ret(MapU Map)Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)as(Pointer&Ret&Paid&Reserve&hi' &Lo&Hi&Bounds).
exists e;split;[exact R|split;[exact Gap|split;[unfold Yj;rewrite Mt;exact Pointer|]]].
split;[unfold Yj;rewrite Mt;exact Paid|split;[unfold Yj;rewrite Mt;exact Reserve|exists lo,hi';rewrite Gt;tauto]].
Qed.





Import QbF.
Theorem Yawf {F} (s t:state 64 F)msg fp sp len gas bank ret:
mapped s ->Ybh s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros Map Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
destruct(YawO s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)
as(u&last&e&Key&R&LowFrame&Gap&Eu&Mu&Gas&Bank&Mt&Gt&MapU& (lo&hi&Low&High&Order&Below) &Far&Run).
assert(Lu:Yj u msg 120=panSem.Word len)by(unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len).
destruct(Yavu u last e msg lo hi len gas bank ret(proj1(MapU Map))Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)
as(v&endstate&bm&Far' &_&_&_&Ev&Mv&Base&Size&Globals&MapV&Mt' &_&Tail).
assert(Ar:scratch_below v lo e)by(exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:Ybh v)by(unfold Ybh;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals[strlit "msg"]v)by(intros k[<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(Yawc v endstate lo e a ret(MapV(MapU Map))Ar EmptyV Ev K ltac:(lia)Tail),Far',Far by lia;reflexivity.
Qed.
Theorem Yawg {F} (s t:state 64 F)msg fp sp len gas bank ret:
mapped s ->Ybh s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Empty S Fp Sp O Sep Room L Fit G B E;exact(Yawf _ _ _ _ _ _ _ _ _ M Empty S Fp Sp O(or_intror Sep)Room L Fit G B E).
Qed.
End QX0.

Module Qgp.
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
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 Qk4 QQ Qnu QQt QFo.
Theorem Yawh {F} (s t:state 64 F)rec parent previous child kind msg ret:
Ya s(strlit "rec")rec ->Ya s(strlit "parent")parent ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord previous) ->
Ya s(strlit "child")child ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(YaXX,s)=(Some(panSem.Return ret),t) ->
ret=ValWord child/\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ YiQ t rec parent previous kind msg/\
(forall a,(forall off,List.In off[0;8;16;40] ->a<>(rec+n2w off)%w) ->memory t a=memory s a).
Proof.
intros Rec P Prev Child K M E.
destruct(YaXY 0(Var Local(strlit "parent"))_ s t ret rec parent Rec P E)
as(u&L0&G0&W0&O0&E1).
assert(Ru:Ya u(strlit "rec")rec)by(unfold Ya;rewrite L0;exact Rec).
assert(PrevU:eval u(Var Global(strlit "cur_cont"))=Some(ValWord previous))by
(change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous));rewrite G0;exact Prev).
destruct(YaXY 8 _ _ u t ret rec previous Ru PrevU E1)as(v&L1&G1&W1&O1&E2).
assert(Rv:Ya v(strlit "rec")rec)by(unfold Ya;rewrite L1;exact Ru).
assert(Kv:eval v(Var Local(strlit "kind"))=Some(ValWord kind))by
(unfold Ya in K;cbn[eval];rewrite L1,L0;exact K).
destruct(YaXY 16 _ _ v t ret rec kind Rv Kv E2)as(z&L2&G2&W2&O2&E3).
assert(Rz:Ya z(strlit "rec")rec)by(unfold Ya;rewrite L2;exact Rv).
assert(Mz:eval z(Var Local(strlit "msg"))=Some(ValWord msg))by
(cbn[eval];rewrite L2,L1,L0;exact M).
destruct(YaXY 40 _ _ z t ret rec msg Rz Mz E3)as(a&L3&G3&W3&O3&E4).
assert(Ca:Ya a(strlit "child")child)by(unfold Ya;rewrite L3,L2,L1,L0;exact Child).
assert(Ra:Ya a(strlit "rec")rec)by(unfold Ya;rewrite L3;exact Rz).
apply(YaXZ _ _ _ _ _ _ _ Ca)in E4;apply(YaXZ _ _ _(set_global(strlit "ev") (ValWord child)a)_ _ _ Ra)in E4.
rewrite evaluate_eqn in E4;cbn[evaluate_body eval set_global set_globals locals]in E4;rewrite Ca in E4.
destruct(_<=?_)in E4;[injection E4 as<- <-|discriminate E4].
split;[reflexivity|];cbn[empty_locals set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|]].
split;[|intros addr D;change(memory a addr=memory s addr);rewrite O3,O2,O1,O0 by(apply D;cbn;auto);reflexivity].
change(YiQ a rec parent previous kind msg);unfold YiQ,Yj in*.
rewrite<-(proj1 WORD_ADD_0 rec)at 1.
split;[rewrite O3,O2,O1 by frame_offsets;exact W0|].
split;[rewrite O3,O2 by frame_offsets;exact W1|split;[rewrite O3 by frame_offsets;exact W2|exact W3]].
Qed.

Import Qdt.
Theorem Yawi {F} (s t:state 64 F)child parent kind msg ret:
code s=Yi ->child_arena s child ->Yqb s ->
Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(YaMh,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child) /\
(forall a,w2n child<=w2n a ->memory t a=memory s a).
Proof.
intros C(fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyT(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&_&Room& -> &Mem&Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as<-.
specialize(Room Order);set(rec:=Yp4(n2w 104)sp)in*.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&rv&w&Args&L&Zero&Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
destruct(Y4L v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw&Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev&Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(Yawh entry z rec parent prev child kind msg ret)as(_&_&Cur&_&Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity].
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(right;lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.

Import QbF.
Theorem YS1 {F} (s t:state 64 F)parent kind msg fp sp len gas bank ret:
mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,(Ybh s ->forall a,w2n sp<=w2n a ->memory t a=memory s a) /\ ret=ValWord child/\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\
w2n child+280<=w2n sp/\Yj t child 112=panSem.Word msg/\ Yj t child 64=panSem.Word gas/\ Yj t child 72=panSem.Word bank/\
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child).
Proof.
intros Map Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank E.
destruct(YaXd s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yawe entry u msg fp sp len gas bank val Map eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New)as(child& -> &Gap&Ptr&Reg&Reserve&Arena).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(Yawi v z child parent kind msg ret Cv Arena(YaXb _ _ _ _(Cont:Yqb entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
assert(Far:Ybh s ->forall a,w2n sp<=w2n a ->memory z a=memory s a).
{ intros Empty a Above;rewrite Keep by lia;exact(Yawf entry u msg fp sp len gas bank(ValWord child)Map Empty eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New a Above). }
exists child;split;[exact Far|];split;[exact Result|split;[exact Global|split;[exact Gap|]]].
split;[change(memory z(child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Ptr|rewrite Yq by(pose proof(w2n_lt sp);lia);lia]|].
split;[|split;[|exact Position]];[change(memory z(child+n2w 64)%w=panSem.Word gas)|change(memory z(child+n2w 72)%w=panSem.Word bank)];rewrite !Keep;try(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);auto.
Qed.
Theorem Yawj {F} (s t:state 64 F)parent kind msg fp sp len gas bank ret:
mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,(Ybh s ->forall a,w2n sp<=w2n a ->memory t a=memory s a) /\ ret=ValWord child/\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\
w2n child+280<=w2n sp/\Yj t child 112=panSem.Word msg/\ Yj t child 64=panSem.Word gas/\ Yj t child 72=panSem.Word bank/\
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child).
Proof. intros M Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank Run.
exact(YS1 _ _ _ _ _ _ _ _ _ _ _ M Ev Cont K Msg Fp Sp Order(or_intror Sep)Room Len Fit Gas Bank Run).
Qed.
End Qgp.

Module Qta.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qa3 QcZ Qgp QY QZ QT QU Qim Qav Qnu QbF Qap QQ.
Open Scope N_scope.

Inductive saved_gas {F} (s:state 64 F) (lower:N):word 64->N->Prop:=
|saved_root rec:lower<=w2n rec ->w2n rec+104<=dimword 64 ->
Yj s rec 16=panSem.Word(n2w 0) ->saved_gas s lower rec 0
|saved_parent rec parent prev kind msg pr pb ancestors:
lower<=w2n rec ->w2n rec+104<=dimword 64 ->lower<=w2n parent ->w2n parent+280<=dimword 64 ->
kind<>n2w 0 ->YiQ s rec parent prev kind msg ->
Yj s parent 64=panSem.Word pr ->Yj s parent 72=panSem.Word pb ->
saved_gas s lower prev ancestors ->saved_gas s lower rec(w2n pr+w2n pb+ancestors).
Definition Yawk {F} (s:state 64 F)total:=exists ev rec reg bank ancestors,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
Yj s ev 64=panSem.Word reg/\Yj s ev 72=panSem.Word bank/\
saved_gas s 0 rec ancestors/\total=w2n reg+w2n bank+ancestors.
End Qta.

Module Qa5w.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qaa Qa7 Qak QN QT QU QY Qa54 QNd Qa53 Qa55 Qag Qac.
Open Scope N_scope.

Definition Yawl {F} (s:state 64 F)ev v:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 64=panSem.Word v.






Fixpoint straight_gas(allow:mlstring->bool) (p:prog 64):bool:=
match p with
|panLang.Skip=>true
|Seq a b|If _ a b=>straight_gas allow a&&straight_gas allow b
|Call(Some(None,None))f _=>allow f
|_=>false end.


Local Opaque evaluate Yi.



Fixpoint prefix_gas(mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):bool:=
if mark p then true else match p with
|Dec _ _ _ q=>prefix_gas mark allow q
|Seq a b=>straight_gas allow a&&prefix_gas mark allow b
|DecCall _ _ f _ q=>allow f&&prefix_gas mark allow q
|_=>false end.



Import QfI Qa52 Qgw QaP Qa56 QbD Qaw QaK Qa54 Qdt Qc5.






Definition middle_calls(f:mlstring):bool:=existsb(fun x=>bool_decide(x=f))
(List.map strlit["warm_address";"calculate_delegation_cost";"charge_gas";"ext_code_of"]).













Definition Yawm {F} f(next:state 64 F)out(before after fee:word 64):=
exists(site rest final:state 64 F)ev request child saved,
Yawl next ev after/\ Ya site(strlit "gw")request/\
Yj rest ev 64=panSem.Word saved/\
FLOOKUP(locals rest)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\
evaluate(YL0(Yh f),rest)=(Some(panSem.Return out),final) /\
w2n fee+w2n saved+w2n child<=w2n before.
End Qa5w.

Module QbX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaf ProtectedGlobal Qa5w QN QT QlH Qrg QJ Qa7 Qak QU.
Open Scope N_scope.

Fixpoint misses_words(protected dst:word 64) (ws:list(word_lab 64)):Prop:=
match ws with[]=>True|_::rest=>protected<>dst/\ misses_words protected(dst+byte.bytes_in_word)%w rest end.
Lemma YB3 protected dst ws dm m m':
misses_words protected dst ws ->mem_stores dst ws dm m=Some m' ->m' protected=m protected.
Proof.
revert dst m;induction ws as[|w ws IH];intros dst m Sep E;cbn[mem_stores]in E.
- injection E as<-;reflexivity.
- destruct Sep as[Here Tail];unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate].
rewrite(IH _ _ Tail E),combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Definition YeW {F} root(start:state 64 F)addr:=
(forall e value s dst v,reached root start(Store e value)s ->eval s e=Some(ValWord dst) ->
eval s value=Some v ->misses_words addr dst(flatten v)) /\
(forall e value s dst,reached root start(StoreByte e value)s ->eval s e=Some(ValWord dst) ->addr<>byte_align dst).
Definition Yawn(p:prog 64):=match p with StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Definition Yawo(_ _:exp 64):=true.
Local Opaque evaluate Yi.
Lemma Yawp {F} root(start:state 64 F)addr:YeW root start addr ->
(forall p,Yawn p=true ->Yady root start addr p) /\
(forall a e,Yawo a e=true ->Yady root start addr(Store a e)).
Proof.
intros[Words Bytes];split.
- intros p Check;destruct p;cbn[Yawn]in Check;try discriminate Check;
intros s t r R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[[[dst]| | ]|]eqn:A;try solve[injection E as<- <-;reflexivity].
destruct(eval s e0)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
pose proof(Bytes _ _ _ _ R A)as Sep.
unfold mem_store_byte in E;destruct(memory s _)as[old];destruct(classical_dec _)in E;injection E as<- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
- intros a e _ s t r R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:P;injection E as<- <-;[|reflexivity].
exact(YB3 _ _ _ _ _ _(Words _ _ _ _ _ R A V)P).
Qed.
Fixpoint table_routine(depth:nat) (f:mlstring):bool:=
if bool_decide(f=strlit "trap_with")then true else match depth with O=>false|S d=>
match FLOOKUP Yi f with Some(_,(p,_))=>effect_body Yawn Yawo(table_routine d)p|None=>false end end.
Lemma Yawq {F} root(start:state 64 F)addr d:
code start=Yi ->YeW root start addr ->cell_calls root start addr(table_routine d).
Proof.
intros Code Layout;destruct(Yawp _ _ _ Layout)as[Leaf Words].
induction d as[|d IH];intros f vs p ls rt Safe L;cbn[table_routine]in Safe;
destruct(bool_decide(f=strlit "trap_with"))eqn:Trap.
1,3:apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite YMR in L;
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate];intros s t r R Run;rewrite(Yae4 _ _ _ Run);reflexivity.
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exact(Yadz _ _ _ Code _ _ _ IH Leaf Words _ Safe).
Qed.
End QbX.

Module Qbu.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qrg.
Open Scope N_scope.

Fixpoint Ypk(p:prog 64):bool:=match p with
|Store32 _ _=>false
|ExtCall _ _ _ _(Const n)=>bool_decide(n=n2w 0)
|ExtCall _ _ _ _ _=>false
|Seq a b|If _ a b=>Ypk a&&Ypk b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>Ypk b
|_=>true end.
Definition Yawr(item:funname*(list(varname*shape)*(prog 64*shape))):=Ypk(fst(snd(snd item))).
Example checked_guest_writes:List.forallb Yawr(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yaws name args p rt:FLOOKUP Yi name=Some(args,(p,rt)) ->Ypk p=true.
Proof.
unfold Yi at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
pose proof checked_guest_writes as H;rewrite List.forallb_forall in H;exact(H _ L).
Qed.
Local Opaque Yi evaluate.
Lemma checked_callee {F} (s:state 64 F)f args p ls sh:code s=Yi ->entry_call s f args p ls sh ->Ypk p=true.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[xs[b rt]]|]eqn:B;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(Yaws _ _ _ _ B).
Qed.

Lemma YL9 {F} p(s:state 64 F)q u:child_run p s q u ->eval_lt(q,u) (p,s).
Proof.
intro H;destruct H;unfold eval_lt;cbn[fst snd psize].
all:try match goal with E:entry_call _ _ _ _ _ _|- _=>destruct E as(? &_&_& ?)end.
all:try match goal with E:evaluate(_,_) = (_,_) |- _=>pose proof(evaluate_clock _ _ _ _ E)end.
all:cbn[set_var set_locals locals set_clock dec_clock clock]in*;try lia.
destruct(negb _);cbn[psize];lia.
Qed.

Lemma checked_child {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->Ypk p=true ->Ypk q=true.
Proof.
intros Step C Q;destruct Step;try exact Q;try solve[eapply checked_callee;eassumption].
all:cbn[Ypk]in Q;apply Bool.andb_true_iff in Q as[A B];try assumption.
destruct(negb _);assumption.
Qed.

Lemma Yawt {F} op vk k a:@Yae0 F(ShMemLoad op vk k a).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(lookup_kvar vk k s)as[[[old]| | ]|];try solve[injection E as<- <-;reflexivity].
unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as<- <-;destruct vk;reflexivity.
Qed.

Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Layout:YeW root start addr.
Lemma YgR(x:prog 64*state 64 F):
reached root start(fst x)(snd x) ->Ypk(fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x)addr.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Reach Q r t E.
pose proof(YP _ _ Code _ _ Reach)as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH(q,u) (YL9 _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
clear IH.
destruct p;try solve[exact(f_equal(fun m=>m addr) (Yae2 _ _ _ _ _ _ E))|
exact(f_equal(fun m=>m addr) (Yawt _ _ _ _ _ _ _ E))|
lazymatch type of Reach with reached _ _ ?cmd _=>exact(proj1(Yawp _ _ _ Layout)cmd eq_refl _ _ _ Reach E)end|
exact(proj2(Yawp _ _ _ Layout)_ _ eq_refl _ _ _ Reach E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal(fun m=>m addr) (Yae3 _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x in E end];
injection E as<- <-;destruct v;reflexivity].
- destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B).
- destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ L)as D.
destruct o;[injection E as<- <-;exact D|rewrite(Desc _ _(seq_right_run _ _ _ _ L)_ _ E);exact D].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(eq_trans(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)_ _ E)D);auto.
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;exact D].
+destruct(negb _)in E;[injection E as<- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;exact D].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;destruct k;exact D.
+destruct o as[[dst[[label[key body]]|]]|];try solve[injection E as<- <-;exact D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ _ E)D).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(eq_trans(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail)D).
Qed.
End Footprint.

Lemma Y1G {F} root(start:state 64 F)p s:
code start=Yi ->Ypk root=true ->reached root start p s ->Ypk p=true.
Proof.
intros C Q Path;induction Path;[exact Q|exact(checked_child _ _ _ _ H(YP _ _ C _ _ Path)IHPath)].
Qed.

Theorem Yawu {F} root(start:state 64 F)addr p s:
code start=Yi ->Ypk root=true ->YeW root start addr ->
reached root start p s ->memory s addr=memory start addr.
Proof.
intros C Q L Path;induction Path;[reflexivity|].
rewrite<-IHPath;pose proof(Y1G _ _ _ _ C Q Path)as Safe.
destruct H;try reflexivity.
- exact(YgR _ _ _ C L(p,s) (reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _)) (proj1(proj1(Bool.andb_true_iff _ _)Safe))_ _ H).
- exact(YgR _ _ _ C L(p,dec_clock s) (reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ H H0 H1))Safe _ _ H2).
- pose proof(reached_child _ _ _ _ _ _ Path(called_run _ _ _ _ _ _ _ H))as Call.
exact(YgR _ _ _ C L(_,_)Call(checked_callee _ _ _ _ _ _(YP _ _ C _ _ Path)H)_ _ H0).
- pose proof(reached_child _ _ _ _ _ _ Path(bound_run _ _ _ _ _ _ _ _ _ H))as Call.
exact(YgR _ _ _ C L(_,_)Call(checked_callee _ _ _ _ _ _(YP _ _ C _ _ Path)H)_ _ H0).
Qed.
End Qbu.

Module Qgu.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu.
Definition YIJ:list(N*mlstring):=[
(24,strlit "snapshot");(96,strlit "csnap");(48,strlit "child_mark");(56,strlit "child_mem_mark");
(64,strlit "new_account_charged");(72,strlit "out_start");(80,strlit "out_size");(88,strlit "contract_address")].
Definition YWI:prog 64:=Seq(Call(Some(None,None)) (strlit "frame_start") [])
(panLang.Return(panLang.Const(n2w 0))).
Fixpoint fill_resume(fields:list(N*mlstring)) :prog 64:=match fields with
| []=>YWI
| (off,key)::rest=>Seq(Store(Yfn(strlit "cur_cont")off) (Var Local key)) (fill_resume rest)
end.












Definition Yawv:=DecCall(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YIJ).
Definition YmC:prog 64:=Seq panLang.Skip(Seq panLang.Skip Yawv).
Definition YfD:=List.map strlit["child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Definition YiP {F} (s:state 64 F)keys:=forall k,List.In k keys ->exists w,Ya s k w.




Import QbF.
End Qgu.

Module Qa5x.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qgp Qnu.

Import Qgu Qag QbF QQ.
Fixpoint saved_key(fields:list(N*mlstring)) (slot:N):option mlstring:=
match fields with[]=>None| (offset,key)::rest=>
match saved_key rest slot with Some k=>Some k|None=>if offset=?slot then Some key else None end end.

Definition Yaww {F} (fields:list(N*mlstring)) (s entry:state 64 F)rec:=
forall slot,slot<104 ->match saved_key fields slot with
|Some key=>forall w,Ya s key w ->Yj entry rec slot=panSem.Word w
|None=>Yj entry rec slot=Yj s rec slot end.











Import Qa3.
End Qa5x.

Module Qwr.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem.
Import Ast.
Import Qbu QbX QJ QN QT QY QcZ Qa5x Qag.
Open Scope N_scope.

Definition Yawx(flag:word 64):N:=if bool_decide(flag=n2w 0)then 0 else 183600.

Inductive pending_refunds {F} (s:state 64 F) (root:word 64):word 64->list(word 64*word 64)->Prop:=
|refunds_root:Yj s root 16=panSem.Word(n2w 0) ->pending_refunds s root root[]
|refunds_child rec prev kind flag tail:
kind<>n2w 0 ->Yj s rec 16=panSem.Word kind ->Yj s rec 8=panSem.Word prev ->
Yj s rec 64=panSem.Word flag ->pending_refunds s root prev tail ->
pending_refunds s root rec((rec,flag)::tail).

Definition Yawy(stack:list(word 64*word 64)):=fold_right(fun p n=>Yawx(snd p)+n)0 stack.
End Qwr.

Module Qm0.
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
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qc0.
Definition completed(r:option(result 64)):=r=None \/exists v,r=Some(panSem.Return v).


Lemma Yawz {F} (g:exp 64)yes no(s t:state 64 F)r:
eval s g=Some(ValWord(n2w 0)) ->evaluate(If g yes no,s)=(r,t) ->evaluate(no,s)=(r,t).
Proof. intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;exact E. Qed.

Definition Ydd:prog 64:=Call(Some(None,None)) (strlit "incorporate_child_on_success") [Var Local(strlit "child")].
Definition Yax0 {F} (s:state 64 F)child:=
set_locals(FEMPTY|+ (strlit "child",ValWord child)) (dec_clock s).
End Qm0.

Module Qa5y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import Qaf ProtectedGlobal Qa5w QbX QN QT QlH Qrg QJ Qa7 Qak QU.
Open Scope N_scope.



Section Preserve.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).




Hypothesis Code:code start=Yi.
Hypothesis Layout:YeW root start addr.



Definition Yax1(p:prog 64):=match p with
|panLang.Skip|Assign Local _ _|Store _ _|StoreByte _ _|Primitive _ _ _|Raise _ _|panLang.Return _|panLang.Break|panLang.Continue=>true
|Assign Global k _=>bool_decide(k<>strlit "ev")
|_=>false end.



Fixpoint observation_check(allow:mlstring->bool) (p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>observation_check allow a&&observation_check allow b
|Dec _ _ _ b|While _ b=>observation_check allow b
|DecCall _ _ f _ b=>allow f&&observation_check allow b
|Call(Some(Some(Global,_),_))_ _=>false
|Call(Some(_,Some(_,(_,b))))f _=>allow f&&observation_check allow b
|Call _ f _=>allow f
|_=>Yax1 p end.
Local Opaque evaluate Yi.





End Preserve.
Local Opaque evaluate Yi.

Fixpoint helper_routine(depth:nat) (f:mlstring):bool:=
if bool_decide(f=strlit "trap_with")then true else match depth with O=>false|S d=>
match FLOOKUP Yi f with Some(_,(p,_))=>observation_check(helper_routine d)p|None=>false end end.







Definition access_helpers:=List.map strlit["warm_address";"ext_code_of";"calculate_delegation_cost"].



Definition Yax2 {F} root(start:state 64 F):=forall f(vs:list(panSem.v 64))p ls rt entry ev,
List.In f access_helpers ->lookup_code Yi f vs=Some(p,(ls,rt)) ->reached root start p entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->YeW p entry(ev+n2w 64)%w.





Import Qa53 Qa55.
End Qa5y.

Module QvX.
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
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qc0 Qm0 Qa5y QbX QJ.

Definition Yi0:=match Yd4 with Seq _ q=>q|_=>panLang.Skip end.
Definition Yr9:=match Yd4 with Seq(If _ _(Seq _ q))_=>q|_=>panLang.Skip end.
Definition Yt3:=match Yd4 with Seq(If _ _(Seq(If _ _(Seq _ q))_))_=>q|_=>panLang.Skip end.
End QvX.
