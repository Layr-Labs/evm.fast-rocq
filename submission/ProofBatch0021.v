From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0014 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0016 ProofBatch0020 ProofBatch0003 ProofBatch0004 ProofBatch0007 ProofBatch0008 ProofBatch0010 ProofBatch0011 ProofBatch0012 ProofBatch0009 ProofBatch0015 ProofBatch0013 ProofBatch0001 ProofBatch0006.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.Baseline Require Submission.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qod.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Definition YgSf message merge access_list state_root(f:mlstring):=
if bool_decide(f=strlit "process_unchecked_system_transaction")then Ybi2 message merge
else if bool_decide(f=strlit "process_withdrawals")then YcdU+merge
else if bool_decide(f=strlit "process_general_purpose_requests")then YcnT message merge
else if bool_decide(f=strlit "build_block_access_list_rlp")then access_list
else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then YdfY
else state_root.
End Qod.

Module QzC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU QZn Qex.
Open Scope N_scope.

Import Qd3 QaP.
Lemma YcFt {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Zero;[discriminate E|].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;
apply N.eqb_neq in Zero;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Fixpoint framed_stride key(p:prog 64) : option N :=
match p with
| Seq a b=>match framed_stride key a,framed_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end
| If _ a b=>match framed_stride key a,framed_stride key b with
| Some x,Some y=>if x=?y then Some x else None | _,_=>None end
| Dec name _ _ q | DecCall name _ _ _ q=>if decide(key=name)then None else framed_stride key q
| Call(Some(Some(Local,name),None))_ _=>if decide(key=name)then None else Some 0
| Call(Some(None,None))_ _=>Some 0
| Call _ _ _=>None
| While _ b=>if QaP.framed key b then Some 0 else None
| _=>counter_effect key p end.
Lemma YajL {F} key p d : framed_stride key p=Some d ->
@acts F key p(fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve[apply Ybna;exact C].
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply YcGT;auto.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|]eqn:A,
(framed_stride key p2)as[k|]eqn:B;try discriminate C;injection C as <-.
set(f:=fun w:word 64=>(w+n2w n)%w);set(g:=fun w:word 64=>(w+n2w k)%w).
replace(fun w:word 64=>(w+n2w(n+k))%w)with(fun w=>g(f w))by
(apply functional_extensionality;intro w;unfold f,g;rewrite <- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply YceS;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(framed_stride key p1)as[n|],(framed_stride key p2)as[k|];try discriminate C.
destruct(N.eqb_spec n k)as[<-|];[|discriminate C];injection C as <-;apply Yd8B;[apply IHp1|apply IHp2];reflexivity.
- cbn[framed_stride]in C;destruct(QaP.framed key p)eqn:B;[|discriminate];injection C as <-.
intros s w W;rewrite(proj1 WORD_ADD_0);destruct(evaluate(While e p,s))as[[r|]t]eqn:E;[destruct r|];try exact I.
+ exact(YcFt _ _ s t E).
+ change(Ya t key w);unfold Ya;rewrite(YbA9 _ e _(Ybl key p B)s t None E I);exact W.
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+ cbn[framed_stride]in C;destruct(decide(key=name));[discriminate C|].
injection C as <-. intros st w W;rewrite(proj1 WORD_ADD_0);exact(Ydih _ _ _ _ n st w W).
+ apply Ybna;exact C.
- cbn[framed_stride]in C;destruct(decide(key=m));[discriminate C|];apply Yeeh;auto.
Qed.
End QzC.

Module QUo.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.

Import QJ Qml.
Import QzC.
Definition Ydwx(g:exp 64)body b:=
let price key limit:=if limit <? dimword 64 then match framed_stride key body with
| Some 1=>Some((YI(While g body)+b)*limit) | _=>None end else None in
match g with Cmp Lower(Var Local key)rhs=>price key(YaIb rhs)
| Cmp Less(Var Local key)rhs=>price key(Y4s rhs) | _=>None end.
Fixpoint framed_extra callee depth g b:option N:=match depth with O=>YaWW YI g b
| S d=>match normal_quote_using(framed_extra callee d)callee b with
| Some n=>Ydwx g b n|None=>None end end.
Definition YaN5 callee depth:=normal_quote_using(framed_extra callee depth)callee.
Lemma Yf03 {F} (valid:prog 64 -> state 64 F -> Prop)project key guard body limit price
(step:forall s q u,mapped s -> valid(While guard body)s -> child_run(While guard body)s q u -> valid q u)
(next:forall w:word 64,project w<limit -> project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,mapped s -> valid(While guard body)s -> eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,Ya s key w /\ project w<limit)
(stride:framed_stride key body=Some 1)
(cost:YCE valid body price) :
let p:=While guard body in YCE valid p(YI p+(YI p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-Yuf project st key).
eapply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(YnI YI guard body(fun st j=>valid p st /\ mapped st /\ j=rank st)price);
[|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w & word & lt).
pose proof(YajL _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(YvB _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YP _ _ _ _ run Map)|rewrite(YvB _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma Yf0P {F} (valid:prog 64 -> state 64 F -> Prop)g body b extra
(step:forall s q u,mapped s -> valid(While g body)s -> child_run(While g body)s q u -> valid q u) :
Ydwx g body b=Some extra -> YCE valid body b ->
YCE valid(While g body) (YI(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[Ydwx]in Q;match type of Q with context[?l <? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];
destruct(framed_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as <-.
- eapply(Yf03 valid w2n);[exact step| | |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+ intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w & upper & word & U & L).
exists w;split;[exact word|pose proof(YbJq _ _ _ U);lia].
- eapply(Yf03 valid YfG);[exact step| | |exact S|exact B].
+ intros;apply(YTR _ 1(Y4s g2));lia.
+ intros;eapply Yape;eassumption.
Qed.

Lemma Yc3O {F} root(start:state 64 F)callee d :
Ykr root start callee -> forall p n,YaN5 callee d p=Some n -> Ycj root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YSo;[exact env|apply YVN].
- intros p n;apply Y6m;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+ intros extra E;cbn[framed_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yf0P(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+ destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QUo.

Module QcBA.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.

Import QJ Qml.
Import QzC.
Import QUo.
Import mlstring.
Definition YgiC:=mlstring->exp 64->option N.
Definition YhU9(limits:YgiC) (g:exp 64) (body:prog 64)b:=
match g with Cmp Less(Var Local key)upper=>
match limits key upper,framed_stride key body with
|Some cap,Some 1=>if cap <? dimword 64 then Some((YI(While g body)+b)*cap)else None
|_,_=>None end|_=>None end.
Fixpoint capped_extra limits callee depth g b:option N:=match depth with O=>None
| S d=>match normal_quote_using(capped_extra limits callee d)callee b with
|Some n=>YhU9 limits g b n|None=>None end end.


Definition Yicj {F} root(start:state 64 F) (limits:YgiC) (g:exp 64) (body:prog 64):=
forall key upper cap,g=Cmp Less(Var Local key)upper ->limits key upper=Some cap ->
forall s v,mapped s ->reached root start(While g body)s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->
exists w,Ya s key w /\ w2n w<cap.
Fixpoint counter_ranges {F} root(start:state 64 F)limits(p:prog 64):Prop:=match p with
| While g b=>Yicj root start limits g b /\counter_ranges root start limits b
| Seq a b|If _ a b=>counter_ranges root start limits a /\counter_ranges root start limits b
| Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>counter_ranges root start limits b
|_=>True end.
End QcBA.

Module QZH.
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
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Definition root_helpers:=List.map strlit["htab_copy";"ws_storage_root_of";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"encode_account";"cache_get_root"].
Definition YdTC:=fold_left YNJ root_helpers YbGm.
Definition YbON f:=match YaZ YdTC f with Some n=>Some n|None=>YaZ Ya1b f end.
Definition account_quote:=YdL YbON(Yh guestFn_encode_account).
Definition root_lookup f:=if bool_decide(f=strlit "encode_account")then account_quote else YbON f.
Definition YaEs(u d w:N)f:=
if bool_decide(f=strlit "mpt_set")then Some u else
if bool_decide(f=strlit "mpt_root")then Some d else
if bool_decide(f=strlit "mpt_from_witness")then Some w else root_lookup f.
Import QUo.
Import QcBA.










Import QqD.
Local Opaque YbGm Ya1b.
Lemma YkUR {F}:@Ydk F(YaZ YdTC).
Proof.
unfold YdTC;refine(YaBb YNJ(fun m=>@Ydk F(YaZ m))root_helpers _ root_helpers YbGm(fun b H=>H)Ydt2).
intros m f Env _;unfold YNJ;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Yl0 _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YmI m f ps b sh j Env D(Yacr _ 2 Env b j Q)).
Qed.
Lemma Ye2S {F}:@Ydk F YbON.
Proof.
intros f ps p sh n D;unfold YbON;destruct(YaZ YdTC f)eqn:H;[intros[= <-];exact(YkUR _ _ _ _ _ D H)|exact(YcEV _ _ _ _ _ D)].
Qed.
Local Opaque YbON.
Lemma YgYy {F}:@Ydk F root_lookup.
Proof.
intros f ps p sh n D;unfold root_lookup;destruct(bool_decide _)eqn:E;[|exact(Ye2S _ _ _ _ _ D)].
apply bool_decide_spec in E;subst;intro Q;assert(Work:@Ycm F YI(Yh guestFn_encode_account)n)by(exact(Ye7 YbON Ye2S _ n Q)).
use_decl D "encode_account" guestFn_encode_account[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);(strlit "code_hash",One);(strlit "out",One)]One Work.
Qed.
Local Opaque root_lookup.
End QZH.

Module Qq6.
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
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import QeI QbVX QBz Qa40 Qtt QG Qaj Q0M QnM.
Import Qtk Qu1.
Import QbFm Qaw QcBu QTR.
Import list.
Import QDs QZH Qkz.
Lemma YkrJ {F} root(start:state 64 F)name args body sh ticks:
FLOOKUP Yi name=Some(args,(body,sh)) ->ALL_DISTINCT(List.map fst args)=true ->
@YaMh F name ticks ->
(forall s,reached root start body s -> mapped s ->Y7 s) ->
Ycj root start body(YlO body ticks).
Proof.
intros D Dist Paid Layout s r t k Site M E Nt W.
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi name vs=Some(body,(FEMPTY |++ ZIP(List.map fst args,vs),sh))).
{ unfold lookup_code;rewrite D,Dist.
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YdW3);rewrite B end;reflexivity. }
pose proof(Paid vs _ _ sh L s r t M(fun _=>Layout s Site M)E Nt)as T.
pose proof(YbQu body s k(proj1(Ydx8 _ _ _ _ D)) (proj1 M)W)as B.
rewrite E in B;cbn[snd]in B;unfold YlO;lia.
Qed.
Definition Yd5I:=YlO(Yh guestFn_decode_witness_to_mpt)
(Yb4V(strlit "decode_witness_to_mpt")).
Definition Yevw f:=if bool_decide(f=strlit "decode_witness_to_mpt")then Some Yd5I else Yddk f.
Definition YiSR:=YdL Yevw(Yh guestFn_mpt_from_witness).
Definition YaHq:=29856989740528143166085383970818076481050440906619598180584523609119833.
Example from_witness_checked:YiSR=Some YaHq.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yddk.
Theorem Ykt0 {F} root(start:state 64 F):
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->
Ycj root start(Yh guestFn_mpt_from_witness)YaHq.
Proof.
intro Layout;refine(YSo root start _ Yevw _ _ _(YVN _)from_witness_checked).
intros f ps p sh n D;unfold Yevw;destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;subst f. intro P;apply(f_equal(fun x:option N=>match x with Some v=>v|None=>0 end))in P;cbn beta iota in P;subst n.
assert(Decl:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
rewrite Decl in D;injection D as _ <- _.
exact(YkrJ root start(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)]
(Yh guestFn_decode_witness_to_mpt)One(Yb4V(strlit "decode_witness_to_mpt"))Decl eq_refl(@Ygvm F)Layout).
- intros V;apply Yfu;exact(@Yhkf F f ps p sh n D V).
Qed.


Import QcBA.
Definition YjqQ:=128277744259533510708656699793290913515729684217665829217322936570491410600141210.
End Qq6.

Module Qcfz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Ycm F YI(snd YmS)price.
Definition scan_cost_from_row n := YI witness_scan + (YI witness_scan+price)*n.

Theorem ranked_scan_from_row(s:state 64 F)rank :
YW2 s rank -> forall r t k,evaluate(witness_scan,s)=(r,t) -> r<>Some TimeOut ->
source_work YI witness_scan s=Some k -> k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W. refine(YnI YI _ _ YW2 price _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as[(-> & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- split.
+ intros j J. exact(Paid(dec_clock z)res u j(proj1 Config)Body Good J).
+ destruct res as[exit|].
* destruct exit;try(unfold Ynk;lia);exfalso;exact(YcFQ _ _ Body).
* exact(YbmI(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.
Theorem ordered_scan_from_row(s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) -> r<>Some TimeOut -> source_work YI witness_scan u=Some k -> k<=scan_cost_from_row(scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with |- forall _ _ _,evaluate(_,?st)=_ -> _ => set(entry:=st)end.
assert(Rank:YW2 entry(Ynk(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(ranked_scan_from_row entry _ Rank r t k E Nt W)as Price.
assert(Bound:Ynk(w2n sp-w2n fp) []1 <= scratchEnd-scratchStart+2).
{ unfold Ynk;cbn[chain_work];destruct O as(_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.


End RowPrice.
End Qcfz.

Module QcfA.
Import Base.
Import string.
Import mlstring.
Import Q3I QpK Qdn QS9 QbvH Q8D Qml Qb6 Qb3 Qay.
Open Scope N_scope.
Definition YhqN:=YeEY++map strlit["_decode_step";"_resolve_step"].
Definition YcFP:=fold_left YbxG YhqN(YcUB(affine_prices 2)).
Lemma YhqO {F}:@Ydk F(YaZ YcFP).
Proof.
apply(YaBb YbxG(fun m=>@Ydk F(YaZ m))YhqN);
[intros;apply YeZZ;assumption|intros;assumption|apply Ygcb,Y7d].
Qed.
Definition YhSb:=YdL(YaZ YcFP) (snd YmS).
Definition YcJ9:=5334572230366779640103550790730713866209484616862376.
Example checked_byte_witness:YhSb=Some YcJ9.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YcFP YaZ YdL YcJ9.
Lemma YhSc {F}:@Ycm F YI(snd YmS)YcJ9.
Proof. exact(@Ye7 F(YaZ YcFP) (@YhqO F) (snd YmS)YcJ9 checked_byte_witness). Qed.

Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qcfz Qdx QT Qaw Qaix QQ Qrp QaH QOO.
Definition decoder_from_row price:=declaration_work(Yh guestFn__decode_witness_node_body)
(1+scan_cost_from_row price(scratchEnd-scratchStart+2)+(1+operand_steps(Var Local(strlit "result")))).
Lemma decoder_from_row_sound {F} price(s:state 64 F)hp fp sp:
@Ycm F YI(snd YmS)price ->
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Qdx.YbV s(Yh guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid M P O;apply YVM.
eapply Ydhg;[|exact(ordered_scan_from_row price Paid s hp fp sp M P O)].
intros u bound r t k;exact(YaA5 witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition Ychf:=66731156260092894739068376101697575665193558036470247822701.
Example checked_witness_body:decoder_from_row YcJ9=Ychf.
Proof. vm_compute;reflexivity. Qed.
Theorem YhSa {F} (s:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Qdx.YbV s(Yh guestFn__decode_witness_node_body)Ychf.
Proof. rewrite <-checked_witness_body;apply decoder_from_row_sound,YhSc. Qed.
End QcfA.

Module Qcpq.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi Qdn Qrp QOO.
Section Decoder.
Context {F:Type} (body_price:N).
Hypothesis Decoder:forall(s:state 64 F)hp fp sp,mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YbV s(Yh guestFn__decode_witness_node_body)body_price.
Definition Yc2x := 2+(2+(1+(4+(body_price+YcsQ))+2)).
Lemma YjT4(s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
YbV s(Yh guestFn__decode_witness_node_mpt)Yc2x.
Proof.
intros M P O r t k E ok W;unfold Yc2x.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine(Yqr _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine(YaA5 _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply Yb0c.
- exact M.
- intros ps p sh ls L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- YbV ?entry _ _ => exact(Decoder entry hp fp sp M P O)end.
- exact(Ye7(YaZ Yak0)Yas8(YbN0(strlit "MptErr"))YcsQ Yf5w).
Qed.
Definition Yaxu := 1+(2+(2+(2+(1+((5+(Yc2x+10))+10))))).

Lemma YdI2(s:state 64 F) : mapped s -> Y7 s ->
YbV s(Yh guestFn__decode_witness_node)Yaxu.
Proof.
intros M A. unfold Yaxu.
cbn[Yh guestFn__decode_witness_node body].
match goal with |- YbV _(DecCall ?key ?sh ?f ?args ?q)_ => refine(YaNr key sh f args q 2(2+(2+(1+((5+(Yc2x+10))+10))))s(@Y7 F)_ _ _)end;[exact M| |].
- intros ps p ret ls L.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([], (Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;cbn zeta;split.
+ intros r t k;exact(Ye7(YaZ Yak0)Yas8(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
+ intros v u E;rewrite evaluate_eqn in E;cbn[Yh guestFn_scratch_mark body evaluate_body]in E.
destruct(eval _ _);[destruct(_<=?_)|];injection E as _ <-;exact A.
- intros u ls Mu(hp & fp & sp & P & O)r t k E ok W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine(Yqr _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate(Seq ?p ?q,?entry)=_ => eapply(YGN p q(5+(Yc2x+10))10 entry)end;[exact Mu| | |exact Z|exact G'|exact J].
+ apply Yb0c;[exact Mu| |].
* intros ps p sh ls' L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- YbV ?entry _ _ => exact(YjT4 entry hp fp sp Mu P O)end.
* apply(Ye7(YaZ Yak0)Yas8(YbN0(strlit "RlpErr"))10);vm_compute;reflexivity.
+ apply(Ye7(YaZ Yak0)Yas8 release_return 10);vm_compute;reflexivity.
Qed.

End Decoder.
End Qcpq.

Module QbIK.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QcfA Qcpq QEW Qa3J Qa2G QDr Qdn Qb6 Qaix Qdx Qaw QT QN.
Open Scope N_scope.
Local Opaque Yi.
Definition Ygu7(f:mlstring):=match FLOOKUP Yi f with Some(_,(p,_))=>Some p|None=>None end.
Lemma Yboe {F} f p n:Ygu7 f=Some p ->@Y3Y F p n ->@YaaY F f n.
Proof. intros Fn Price ps body sh D;unfold Ygu7 in Fn;rewrite D in Fn;injection Fn as ->;exact Price. Qed.
Definition Ycdp ordinary price:=
ordered_quote ordinary(YaDd ordinary(strlit "_decode_witness_node")price)lookup_effects
(Bind(Sequence Plain(Bind(Sequence Plain LastBind)))) (Yh guestFn_decode_witness_to_mpt).
Definition Yhmc ordinary price:=
ordered_quote ordinary(YaDd ordinary(strlit "decode_witness_to_mpt")price)lookup_effects
(Bind(Sequence Plain LastBind)) (drop_declarations storage_body).
Definition Yhl9 ordinary price:=
ordered_quote ordinary(YaDd ordinary(strlit "ws_storage_trie")price)YdZP
(Bind(Bind(Sequence Plain LastBind))) (Yh guestFn_ws_get_storage).
Import Q3I QS9.
Definition YflL:=map strlit["decode_account_from_leaf";"ws_get_account_optional";"ws_storage_root_of";
"get_pre_state_account_optional";"get_pre_tx_account";"idx_start_account"].
Definition YceD:=fold_left YbxG YflL YcFP.
Lemma YbTg {F}:@Ydk F(YaZ YceD).
Proof.
apply(YaBb YbxG(fun m=>@Ydk F(YaZ m))YflL);
[intros;apply YeZZ;assumption|intros;assumption|apply YhqO].
Qed.
Definition YeIj:=
let ordinary:=YaZ YceD in
match Ycdp ordinary(Yaxu Ychf)with
|Some public=>match Yhmc ordinary public with
|Some inner=>match Yhl9 ordinary(declaration_work storage_body inner)with
|Some rd=>Some(public,inner,rd)|None=>None end|None=>None end|None=>None end.

Local Opaque YceD YcFP YaZ
declaration_work Yaxu Ychf.
Theorem YjB5 {F} pub inner rd:YeIj=Some(pub,inner,rd) ->
@Y3Y F(Yh guestFn_ws_get_storage)rd.
Proof.
unfold YeIj.
destruct(Ycdp _ _)as[a|]eqn:Pub;[|discriminate].
destruct(Yhmc _ _)as[b|]eqn:Storage;[|discriminate].
destruct(Yhl9 _ _)as[c|]eqn:Read;[|discriminate];intros[= <- <- <-].
assert(Node:@YaaY F(strlit "_decode_witness_node") (Yaxu Ychf)).
{ apply(Yboe _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YdI2 F Ychf(@YhSa F)). }
assert(Public:@YaaY F(strlit "decode_witness_to_mpt")a).
{ apply(Yboe _(Yh guestFn_decode_witness_to_mpt));[vm_compute;reflexivity|].
exact(Yb4W _ _ _(@YbTg F) (Yb7p _ _ _(@YbTg F)Node)
YcrR _ _ _ Pub). }
assert(Trie:@YaaY F(strlit "ws_storage_trie") (declaration_work storage_body b)).
{ apply(Yboe _ storage_body);[vm_compute;reflexivity|];apply YhI5.
exact(Yb4W _ _ _(@YbTg F) (Yb7p _ _ _(@YbTg F)Public)
YcrR _ _ _ Storage). }
exact(Yb4W _ _ _(@YbTg F) (Yb7p _ _ _(@YbTg F)Trie)
Yhcr _ _ _ Read).
Qed.
End QbIK.

Module QcSQ.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Definition YdMM := 19906518464874900118980764669613737840758.
Lemma Ykc4 : Ye3T "ws_get_storage" 0 guestFn_get_pre_tx_storage=Some YdMM.
Proof. vm_compute;reflexivity. Qed.
Definition Ykc5 := YdMM+Ydbi.
End QcSQ.

Module QaJz.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QcSQ.
Definition Yf8V := Yp4(Yp4 Yc7A(strlit "st_le32")) (strlit "st_le64").
Definition Yll8 := YaXU(YaZ(affine_prices 2))Yf8V(strlit "get_pre_tx_storage")0(Yh guestFn_idx_start_storage).
Definition YfaZ := 19906518464874900118187554684646653322836.
Example checked_index_quote : Yll8=Some YfaZ.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8C {F} : @YMP F Yf8V.
Proof. apply YbYL,YbYL,YdT8. Qed.
Definition Yda7 := YfaZ+Ykc5.
End QaJz.

Module Qb1t.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Ast.
Import QbIK QaJz QcSQ QG1 QEW Qa3J QDr Qa2G QcfA QpK Qdn QT QN.
Open Scope N_scope.
Definition YcXv:=66731173110567081228068151496003115873348566579585942645787.
Example checked_storage_path:YeIj=Some
(66731156260092894739068376101697575665986768045668094570380,
66731156260092894758974894566572475784174322715011108590394,YcXv).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YcXv Yi affine_prices YaXU YaZ.
Lemma YjB8 {F}:@YaaY F(strlit "ws_get_storage")YcXv.
Proof.
apply(Yboe _(Yh guestFn_ws_get_storage));[vm_compute;reflexivity|].
exact(@YjB5 F _ _ _ checked_storage_path).
Qed.
Definition YdFz:=YfaZ+(YdMM+YcXv).
Lemma YjBN {F}:@YaaY F(strlit "idx_start_storage")YdFz.
Proof.
assert(Pre:@YaaY F(strlit "get_pre_tx_storage") (YdMM+YcXv)).
{ apply(Yboe _(Yh guestFn_get_pre_tx_storage));[vm_compute;reflexivity|].
exact(YkXx _ _ _ _(@YjB8 F)Ykc4). }
apply(Yboe _(Yh guestFn_idx_start_storage));[vm_compute;reflexivity|].
apply(YgBV _ _ _ _(Y7d 2)Yi8C Pre).
exact(YgBU _ _ _ _ _ checked_index_quote _).
Qed.
End Qb1t.

Module Qbhq.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qbqz QZn QU Qg1 QRB QXz QaP Qb3 QQ QT Qdz QN Qiz QaC Qml Qb6 Qay QaH.
Open Scope N_scope.

Definition YdtF {F} base key scale off b:=forall(s u:state 64 F),
mapped s -> evaluate(b,s)=(None,u) -> exists p i,Ya s base p /\ Ya s key i /\
sourceBase<=w2n(Ygh p i scale+n2w off)%w<heapEnd.

Lemma YiBk {F} base key scale off g b price:
0<scale<=32 -> (forall(s:state 64 F)v,eval s g=Some(ValWord v) -> v<>n2w 0 -> exists i,Ya s key i) -> framed base b=true -> @acts F key b(fun w=>(w+n2w 1)%w) ->
@YdtF F base key scale off b -> @Ycm F YI b price ->
let loop:=While g b in @Ycm F YI loop
(YI loop+(YI loop+price)*Yj2 scale).
Proof.
intros Range Guard Frame Step Probe Price loop s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st(indexed_address base key scale)with
|Some(Val(Word w))=>Ywx(w+n2w off)%w scale|_=>0 end).
assert(K:k<=YI loop+(YI loop+price)*rank s).
{ eapply(YnI YI g b(fun st n=>mapped st /\ n=rank st)price);
[|split;[exact M|reflexivity]|exact E|exact Good|exact W].
intros st j v res u[Map ->]G nz fuel Run Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Run Ok H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
- exfalso;destruct(Guard st v G nz)as(i & I);pose proof(Step(dec_clock st)i I)as No;rewrite Run in No;exact No.
- destruct(Probe(dec_clock st)u Map Run)as(p & i & P & I & Bounds).
pose proof(Step(dec_clock st)i I)as Inc;rewrite Run in Inc.
assert(Pu:Ya u base p)by(unfold Ya;rewrite(Ybl _ _ Frame _ _ _ Run Logic.I);exact P).
exists(rank u);split;[|split;[exact(YP _ _ _ _ Run Map)|reflexivity]].
unfold rank;rewrite(Yud u _ _ _ _ scale Pu Inc),(Yud st _ _ _ _ scale P I),Yans.
change(1+Ywx((Ygh p i scale+n2w(1*scale))+n2w off)%w scale<1+Ywx(Ygh p i scale+n2w off)%w scale).
rewrite N.mul_1_l,<-WORD_ADD_ASSOC,(WORD_ADD_COMM(n2w scale)),WORD_ADD_ASSOC.
apply N.add_lt_mono_l,Y9M;assumption. }
eapply N.le_trans;[exact K|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,Yj2;destruct(eval s _)as[[[w]| | ]|];try lia;unfold Ywx.
apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import Qf2 Qbj Qa1 Qhj Qex.

Definition YcWO:=snd(YasB guestFn_encode_logs).
Definition YbmZ:=snd(YasB guestFn_tx_put_access_list).

Lemma Yjxg {F}:@YdtF F(strlit "p") (strlit "i")8 0 YcWO.
Proof.
intros s u M E;destruct(Ya4K YcWO(indexed_address(strlit "p") (strlit "i")8)false _ _ _ eq_refl E(or_introl eq_refl))as(v & V).
destruct(Y5V _ _ s _(proj2 M)V)as(w & A & B).
destruct(YajT _ _ _ _ _ A)as(p & i & P & I & Eq);injection Eq as ->.
exists p,i;rewrite(proj1 WORD_ADD_0);auto.
Qed.
Lemma Yhtv {F}:@YdtF F(strlit "recs") (strlit "i")24 16 YbmZ.
Proof.
intros s u M E;destruct(YdH _ _ _ _ _ _ E)as(rec & t & A & Tail & _).
destruct(YajT s(strlit "recs") (strlit "i")24 _ A)as(p & i & P & I & ->).
destruct(YdH _ _ _ _ _ _ Tail)as(v & z & V & _).
set(entry:=set_var(strlit "rec")(ValWord(Ygh p i 24))s)in *.
assert(Rec:Ya entry(strlit "rec") (Ygh p i 24))by
(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y5V false(increment(strlit "rec")(n2w 16))entry v(proj2 M)V)as(w & Addr & Bounds).
rewrite(Ybc entry _ _(n2w 16)Rec)in Addr;injection Addr as <-;exists p,i;auto.
Qed.
Lemma Yjxh {F}:@acts F(strlit "i")YcWO(fun w=>(w+n2w 1)%w).
Proof. unfold YcWO;cbn[YasB first_loop Yh guestFn_encode_logs body snd];counter_tail. Qed.
Lemma Yflq {F}:@acts F(strlit "i")YbmZ(fun w=>(w+n2w 1)%w).
Proof. unfold YbmZ;cbn[YasB first_loop Yh guestFn_tx_put_access_list body snd];counter_tail. Qed.

Definition YeqM scale c(g:exp 64)b:=option_map
(fun n=>(YI(While g b)+n)*Yj2 scale) (Yl0 c 1 b).
Definition YbYp scale c:=normal_quote_using(YeqM scale c)c.

Lemma YfTC {F} name key scale off g b c :
@Ydk F c -> 0<scale<=32 ->
(forall(s:state 64 F)v,eval s g=Some(ValWord v) -> v<>n2w 0 -> exists i,Ya s key i) ->
framed name b=true -> @acts F key b(fun w=>(w+n2w 1)%w) -> @YdtF F name key scale off b ->
@loop_obligations(YeqM scale c)F(While g b).
Proof.
intros Env R G Fr Step Probe extra Q;unfold YeqM in Q.
destruct(Yl0 c 1 b)as[n|]eqn:L;[|discriminate Q].
injection Q as <-;exact(YiBk _ _ _ _ _ _ _ R G Fr Step Probe(Yacr _ 1 Env _ _ L)).
Qed.

Lemma Yfls {F} c n : @Ydk F c ->
YbYp 24 c(Yh guestFn_tx_put_access_list)=Some n ->
@Ycm F YI(Yh guestFn_tx_put_access_list)n.
Proof.
intros Env Q;refine(YAk _ _ Env _ _ _ Q).
unfold Yh;cbn[guestFn_tx_put_access_list body loop_obligations];repeat split.
apply(YfTC(strlit "recs") (strlit "i")24 16 _ YbmZ c Env);
[split;reflexivity || discriminate| |reflexivity|apply Yflq|apply Yhtv].
intros s v G NZ;destruct(lower_true _ _ _ _ G NZ)as(i & limit & I & _);exists i;exact I.
Qed.
Lemma YgkS {F} c n : @Ydk F c ->
YbYp 8 c(Yh guestFn_encode_logs)=Some n ->
@Ycm F YI(Yh guestFn_encode_logs)n.
Proof.
intros Env Q;refine(YAk _ _ Env _ _ _ Q).
unfold Yh;cbn[guestFn_encode_logs body loop_obligations];repeat split.
apply(YfTC(strlit "p") (strlit "i")8 0 _ YcWO c Env);
[split;reflexivity || discriminate| |reflexivity|apply Yjxh|apply Yjxg].
intros s v G NZ;destruct(Yape _ _ _ _ G NZ)as(i & I & _);exists i;exact I.
Qed.
End Qbhq.

Module Qb1u.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qbhq QpK Qdn Qdt Qb6 QqD QbP QN QT Qay Qb3.
Open Scope N_scope.
Definition YiBo:=map strlit[
"logs_encoded_bound";"trap_with";"alloc";"rlp_be_len";"rlp_put_be";
"rlp_encode_word";"memzero";"heap_mark";"keccak_f1600";"keccak_absorb_block";
"memcpy";"keccak256";"heap_release";"add_to_bloom";"logs_bloom";
"rlp_write_header";"rlp_encode_bytes";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";
"rlp_finish_list";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";
"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";
"u256_limb";"u256_to_be_min";"tx_put_u256";"tx_put_to";"tx_put_blob_hashes";
"tx_put_authorizations"].
Definition YeqK:=fold_left YtH YiBo(affine_prices 1).
Definition YdBj(table:Yoa)f d width:=match YbYp width(YaZ table) (Yh d)with
|Some n=>table |+ (strlit f,n)|None=>table end.
Definition log_table:=YdBj YeqK "encode_logs" guestFn_encode_logs 8.
Definition YeqQ:=YdBj log_table
"tx_put_access_list" guestFn_tx_put_access_list 24.
Definition YfTE:=map strlit["encode_receipt";"tx_encode_generic";"encode_transaction"].
Definition YcPl:=fold_left YtH YfTE YeqQ.

Lemma YfTz {F}:@Ydk F(YaZ YeqK).
Proof. apply(YoB YtH(fun m=>@Ydk F(YaZ m)) (@YIh F)),Y7d. Qed.
Lemma Ygca {F} table f d width ps sh :
@Ydk F(YaZ table) -> FLOOKUP Yi(strlit f)=Some(ps,(Yh d,sh)) ->
(forall n,YbYp width(YaZ table) (Yh d)=Some n ->
@Ycm F YI(Yh d)n) ->
@Ydk F(YaZ(YdBj table f d width)).
Proof.
intros Env Decl Bound;unfold YdBj;destruct(YbYp _ _ _)as[n|]eqn:Price;[|exact Env].
exact(YmI _ _ _ _ _ _ Env Decl(Bound n eq_refl)).
Qed.
Definition log_decl : FLOOKUP Yi(strlit "encode_logs")=
Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)).
Proof. vm_compute;reflexivity. Qed.
Definition access_decl : FLOOKUP Yi(strlit "tx_put_access_list")=
Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(Yh guestFn_tx_put_access_list,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yglj {F}:@Ydk F(YaZ log_table):=
@Ygca F YeqK "encode_logs" guestFn_encode_logs 8 _ _(@YfTz F)log_decl
(fun n=>YgkS _ n(@YfTz F)).
Definition YiBr {F}:@Ydk F(YaZ YeqQ):=
@Ygca F log_table "tx_put_access_list" guestFn_tx_put_access_list 24 _ _(@Yglj F)access_decl
(fun n=>Yfls _ n(@Yglj F)).
Definition YfTD {F}:@Ydk F(YaZ YcPl):=
YoB YtH(fun m=>@Ydk F(YaZ m)) (@YIh F)
YfTE YeqQ(@YiBr F).
Definition receipt_price:=370039900350725829074299542736655584117228283399293201755731620083791.
Definition YlAP:=8379371279692469871749504969089240480138718271064.
Example reflected_encoding_prices:(let m:=YcPl in map(YaZ m)
(map strlit["encode_receipt";"encode_transaction"]))=[Some receipt_price;Some YlAP].
Proof. vm_compute;reflexivity. Qed.
Local Opaque YcPl YaZ.
Lemma receipt_budget {F}:@Ycm F YI(Yh guestFn_encode_receipt)receipt_price.
Proof.
eapply(@YfTD F(strlit "encode_receipt") [(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)]_(Comb[One;One])receipt_price);[vm_compute;reflexivity|].
exact(f_equal(fun xs=>List.hd None xs)reflected_encoding_prices).
Qed.
End Qb1u.

Module Qasr.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qb1u Qb1n QpK Qdn Qb6 Qdt QqD Qay Qb3 QbP QT QN.
Open Scope N_scope.
Import Qml.
Import QaJz QJ QLl.
Definition YeeN := map strlit["htab_item";"st_le32";"st_le64";"memcpy";"htab_find_leaf";"memeq";
"htab_get";"trap_with";"alloc";"htab_grow";"htab_new_node";"htab_new_leaf";
"htab_first_diff";"htab_new_internal";"htab_set";"record_pre_state_read";"heap_mark";"memzero";
"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"heap_release";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";
"scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item_total_unchecked";
"rlp_list_to_slices";"rlp_item";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_tx_account";"idx_start_account";
"u256_eq";"htab_new";"lst_new";"bal_ensure_account";"lst_push";"lst_upsert_idx";
"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"sk_make";"nodedb_lookup";
"ws_get_code";"get_code";"add_code_change";"add_storage_write";"htab_del";"remove_storage_write"].
Definition builder_table := fold_left YtH YeeN(affine_prices 2).
Definition Ycg7 f := if decide(f=strlit "idx_start_storage")then Some Yda7 else YaZ builder_table f.
Definition YhRj := Yl0 Ycg7 2(Yh guestFn_update_builder_from_tx).
Import panSem.
Import Qaw QEW QQ.
Definition YbDm := 13466609398749234128129069229985577902073243865605993752136188641582344820794635952624760536883848892487390.
Example checked_builder_work : YhRj=Some YbDm.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Yl0 YaZ builder_table YbDm Yda7.
Definition Yfx7 {F}:@Ydk F(YaZ builder_table):=
YoB YtH(fun m=>@Ydk F(YaZ m)) (@YIh F)
YeeN(affine_prices 2) (@Y7d F 2).
End Qasr.

Module QkM.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu Qaa QaM QJ Qam Q49 QeK Qa8 Qbl QT QN Qay QaH QdG Qf2 QcE Qfi QQ.
Open Scope N_scope.
Definition merge_call:prog 64:=Call(Some(None,None)) (strlit "incorporate_tx_into_block") [].
Definition YhC:=Yh guestFn_incorporate_tx_into_block.
Definition merge_mark(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition YIj:=match prefix_target merge_mark[]Ybfh with Some(Seq _ b)=>b|_=>Skip end.
Definition YbUu:=before_mark merge_mark Ybfh.
Example YbJ9:prefix_target merge_mark[]Ybfh=Some(Seq merge_call YIj).
Proof. reflexivity. Qed.

Definition YeJa {F} (settlement entry:state 64 F):=reached Ybfh settlement YhC entry /\ exists caller,
caller_path merge_mark(Seq merge_call YIj)caller Ybfh settlement /\
globals entry=globals caller.

Lemma Yh7I {F} (s t:state 64 F)k :
mapped s -> evaluate(merge_call,s)=(None,t) -> source_work YI merge_call s=Some k ->
exists(entry z:state 64 F)ret j,mapped entry /\
evaluate(YhC,entry)=(Some(panSem.Return ret),z) /\ source_work YI YhC entry=Some j /\ globals entry=globals s /\ reached merge_call s YhC entry /\ k=1+j.
Proof.
intros M E W;assert(Fn:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(YhC,One)))by(vm_compute;reflexivity).
unfold merge_call in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd]in E,W.
lazymatch type of E with context[bool_decide ?P]=>assert(Ok:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite Ok in E,W end;cbn[andb]in E,W.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?entry)]=>set(start:=entry)in * end.
destruct(evaluate(YhC,start))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(YaQ YI YhC start)as(j & J);rewrite J in W.
assert(Enter:entry_call s(strlit "incorporate_tx_into_block") []YhC FEMPTY One).
{ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite(proj1 M),Fn;cbn[list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd];rewrite Ok;reflexivity|apply N.eqb_neq,Clock]]. }
assert(R:reached merge_call s YhC start)by(eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Enter)]).
exists start,z,v,j;split;[exact M|];split;[exact B|];split;[exact J|];split;[reflexivity|];split;[exact R|];injection W as <-;change(1+(j+0)=1+j);lia.
Qed.
Theorem transaction_merge_work {F} (s t:state 64 F)ret k :
mapped s -> evaluate(Ybfh,s)=(Some(panSem.Return ret),t) -> source_work YI Ybfh s=Some k ->
exists(cut entry done_ tail last:state 64 F)result pre merge post,
evaluate(YbUu,s)=(None,cut) /\ source_work YI YbUu s=Some pre /\
mapped entry /\ evaluate(YhC,entry)=(Some(panSem.Return result),done_) /\ source_work YI YhC entry=Some merge /\
mapped tail /\ evaluate(YIj,tail)=(Some(panSem.Return ret),last) /\ source_work YI YIj tail=Some post /\
YeJa s entry /\ k=pre+1+merge+post.
Proof.
intros M Run W;destruct(YgP _ _ _ _ YbJ9 _ _ _ _ _(reached_root _ s)Run)
as(caller & last & Path & R & _ & E).
destruct(YaQ YI(Seq merge_call YIj)caller)as(suffix & S).
destruct(Ybwd _ _ _ _ _ Path k suffix W S)as(cut & pre & Cut & Pre & Sum).
assert(Mc:mapped caller)by(split;[rewrite(YlG _ _ _ _ R);exact(proj1 M)|rewrite(YbN _ _ _ _ R);exact(proj2 M)]).
destruct(Yax6 merge_call YIj caller last ret suffix
(fun a b v Run=>Yih merge_call eq_refl a b _ Run)E S)
as(tail & j & h & Call & J & End & H & Eq).
destruct(Yh7I _ _ _ Mc Call J)as(entry & z & result & m & Me & B & Cost & Gl & RM & ->).
assert(Origin:YeJa s entry)by(split;[eapply Qaa.Yn;[eapply reached_child;[exact R|apply seq_left_run]|exact RM]|exists caller;auto]).
exists cut,entry,z,tail,last,result,pre,m,h;repeat first[assumption|exact(YP _ _ _ _ Call Mc)|split];lia.
Qed.
End QkM.

Module Q6B.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qb1u Qb1n QpK Qdn Qb6 Qdt QqD Qay Qb3 QbP QT QN.
Open Scope N_scope.
Definition YeX8:=261336857795280741362244793799120674793211.
Definition Ye6i:=YcPl |+ (strlit "secp256k1_recover",YeX8).
Definition Yg4b:=map strlit["tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";
"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";
"sender_address_from_public_key";"recover_sender_with_chain_id"].
Definition Ya9m:=fold_left YtH Yg4b Ye6i.

Example recovery_lookup:YaZ Ybxj(strlit "secp256k1_recover")=Some YeX8.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi76 {F} (m donor:Yoa)key value :
@Ydk F(YaZ m) -> @Ydk F(YaZ donor) -> YaZ donor key=Some value ->
@Ydk F(YaZ(m |+ (key,value))).
Proof.
intros M D V f ps p sh n Decl Q;unfold YaZ in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[->|];[injection Q as <-;exact(D _ _ _ _ _ Decl V)|exact(M _ _ _ _ _ Decl Q)].
Qed.
Definition Yk7d {F}:@Ydk F(YaZ Ye6i):=
@Yi76 F YcPl Ybxj(strlit "secp256k1_recover")YeX8
(@YfTD F) (@YdQC F)recovery_lookup.
Definition Yg4q {F}:@Ydk F(YaZ Ya9m):=
YoB YtH(fun m=>@Ydk F(YaZ m)) (@YIh F)
Yg4b Ye6i(@Yk7d F).
End Q6B.

Module Q5z.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeK QkM Q6B QPo Qdn Qml Qb6 Qdt Qam Q49 Qb0 Qbl QQ Qay QaH QT Qa8 QJ.
Open Scope N_scope.
Definition YbfD(first second:Yoa)f:=match YaZ first f with
|Some n=>Some n|None=>YaZ second f end.



Definition YkeL:=28116707968251753412722821994031952502502221301507882013254952.
Definition Yk9v:=105255009181132128823045249672994747969344837156524801492451429387648609943807322.
Definition YlVH:=YkeL+Yk9v+32.


Lemma Yf68 {F} a b:@Ydk F(YaZ a) -> @Ydk F(YaZ b) ->
@Ydk F(YbfD a b).
Proof. intros A B f ps p sh n D Q;unfold YbfD in Q;destruct(YaZ a f)eqn:L;
[injection Q as <-;exact(A _ _ _ _ _ D L)|exact(B _ _ _ _ _ D Q)]. Qed.
Local Opaque Ya9m YXI YaZ.
Definition Yff5 {F}:=@Yf68 F _ _(@Yg4q F) (@YaVR F).
Import Qb3 QU QY.







Definition YjGi {F} (s:state 64 F) (message merge:N):Prop:=
exists(entry done_ settlement combine final:state 64 F)out gas left bank result,
reached Yar s(Yh guestFn_process_message_call)entry /\ mapped entry /\ evaluate(Yh guestFn_process_message_call,entry)=(Some(panSem.Return(ValWord out)),done_) /\
source_work YI(Yh guestFn_process_message_call)entry=Some message /\
Ya settlement(strlit "gas")gas /\ Yj done_ out 0=panSem.Word left /\
Yj done_ out 56=panSem.Word bank /\ eval settlement Yf34=Some(ValWord(gas-left-bank)%w) /\
reached Yar s Ybfh settlement /\ globals settlement=globals done_ /\ YeJa settlement combine /\ mapped settlement /\ mapped combine /\ evaluate(YhC,combine)=(Some(panSem.Return result),final) /\ source_work YI YhC combine=Some merge.

Definition YlVg {F} message merge := exists s:state 64 F,YjGi s message merge.
End Q5z.

Module QbcR.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QJ.
Lemma Ybo0 {F} allow p(s:state 64 F)q u :
@YMP F allow -> arena_check allow p=true -> mapped s -> Y7 s ->
child_run p s q u -> Y7 u.
Proof.
intros Env Check M A Child;destruct Child;try exact A.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Left Right].
eapply(YvL _ Env _ Left);[exact M|exact A|eassumption|exact I].
- cbn[arena_check]in Check. eapply(YvL _ Env _ Check(dec_clock s));[exact M|exact A|eassumption|].
destruct H3 as[->| ->];exact I.
- destruct dst as[[kind name]|];discriminate Check.
- cbn[arena_check]in Check;apply Bool.andb_true_iff in Check as[Head Tail].
destruct H as(vs & Args & Lookup & Clock);rewrite(proj1 M)in Lookup.
exact(Env _ Head _ _ _ _ Lookup(dec_clock s)u val M A H0).
Qed.
End QbcR.

Module QaK3.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QJ QLl QbcR Qml.
Section OrderedCounter.
Context {F:Type}.
Variable allow:mlstring->bool.
Hypothesis effects:@YMP F allow.
Definition YcZU(_:prog 64) (s:state 64 F) := Y7 s.
Lemma YbK0(valid:prog 64->state 64 F->Prop)loop
(loops:forall g b,arena_check allow b=true -> forall extra,loop g b=Some extra ->
YCE valid(While g b) (YI(While g b)+extra)):
forall p,arena_check allow p=true -> context_checks valid(arena_check allow)loop p.
Proof.
fix IH 1;intros p Safe;destruct p;split;try exact Safe;cbn[arena_check]in Safe;try exact I;
try solve[apply IH,Safe|apply Bool.andb_true_iff in Safe as[L R];split;apply IH;assumption|
apply Bool.andb_true_iff in Safe as[L R];apply IH,R|apply loops,Safe].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;destruct dst as[[kind slot]|];discriminate Safe.
Qed.
Lemma YctV callee d :
YbcT YcZU callee -> forall p n,arena_check allow p=true ->
Yl0 callee d p=Some n -> @Y3Y F p n.
Proof.
intros env;induction d as[|d IH];intros p n Safe Q s M A r t k E ok W.
all:eapply(@YbcU F YcZU(arena_check allow)_ _ _ env p n _ Q s r t k A M E ok W).
Unshelve.
all:try exact(fun p s q u=>@Ybo0 F allow p s q u effects).
all:apply YbK0;[|exact Safe].
- intros g b H extra Price st res u j _ Map Run Good Work.
exact(YbVS _ _ _ _ st j Price(proj1 Map)Work).
- intros g b H extra Price;cbn[counted_loop_extra]in Price.
destruct(normal_quote_using _ _ b)as[v|]eqn:B in Price;[|discriminate].
eapply(Yejl YcZU);[|exact Price|].
+ intros st q u Map Order Step;exact(@Ybo0 F allow(While g b)st q u effects H Map Order Step).
+ intros st res u j Order Map;exact(IH _ _ H B st Map Order res u j).
Qed.
End OrderedCounter.
End QaK3.

Module QvA.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.

Import QJ QLl Qml.
Import string.
Import mlstring.
Definition scan_keys(g:exp 64) := match g with
| Cmp Less(Var Local i) (Var Local upper)=>Some(i,upper)
| _=>None end.
Fixpoint scan_extra(limit:mlstring->mlstring->option N)callee depth g b : option N :=
match depth with
| O=>None
| S d=>match scan_keys g,normal_quote_using(scan_extra limit callee d)callee b with
| Some(i,upper),Some n=>match limit i upper,nested_stride i b with
| Some cap,Some 1=>if cap <? dimword 64 then Some((YI(While g b)+n)*cap)else None
| _,_=>None end
| _,_=>None end end.
Definition scan_quote limit callee depth := normal_quote_using(scan_extra limit callee depth)callee.
Definition Yk15 {F} (valid:prog 64->state 64 F->Prop)limit g b :=forall i upper cap,
scan_keys g=Some(i,upper) -> limit i upper=Some cap -> forall s v,
mapped s -> valid(While g b)s -> eval s g=Some(ValWord v) -> v<>n2w 0 ->
exists w,Ya s i w /\ w2n w<cap.



Import QaK3 QbcR Qaw QbP.
Definition YPH {F} root(start:state 64 F)p s:=reached root start p s /\ Y7 s.
Fixpoint program_ranges {F} (valid:prog 64 -> state 64 F -> Prop)limit(p:prog 64) : Prop :=
match p with
| While g b=>Yk15 valid limit g b /\ program_ranges valid limit b
| Seq a b|If _ a b=>program_ranges valid limit a /\ program_ranges valid limit b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>program_ranges valid limit b
| _=>True end.
End QvA.

Module QbqB.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qb1u Qb1n QpK Qdn Qb6 Qdt QqD Qay Qb3 QbP QT QN.
Open Scope N_scope.
Import Qml.
Import QaJz QJ QLl.
Import Qb7V QLM QG1 Qasr.
Definition YR2 := fold_left YbBU
(YeeN++map strlit["get_pre_tx_storage";"idx_start_storage";"update_builder_from_tx";
"htab_union_into";"merge_tx_into_block"])YdYA.
Lemma YaBI {F} : @YMP F YR2.
Proof. exact(@YdvW F _ _(@Yg9s F)). Qed.
Example incorporation_arena_checks :
(arena_check YR2(Yh guestFn_update_builder_from_tx),
arena_check YR2(Yh guestFn_incorporate_tx_into_block))=(true,true).
Proof. vm_compute;reflexivity. Qed.
End QbqB.

Module Qag5.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq QgP Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QmG QY.
Import QaJy QaWz QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.
Import QbmF Qdl Qea QnG QfZ.
Import QaY QcE Qap.
Import Qnr Qbc Qgk Qa7.
Import QhY QaZz.
Import Qbtb QZ QcZ.
Import Qzz Qiz.
Import Parameters SourceSemantics.
Definition YFm stride := (2952790016-2701131776-88)/(stride+40)-1.
Lemma YbJc {F} (s:state 64 F)tab keys nodes order pos size stride cap:
mapped s -> YdP s tab keys nodes order pos size stride cap ->
cap<=YFm stride /\ w2n pos<=YFm stride.
Proof.
intros(_ & Dom) ((A & B & C) & D & E & Pos & _ & (Valid & _) & _).
rewrite(proj1 WORD_ADD_0),Dom in Valid;destruct(YBS _ Valid)as[Low _].
change(2701131776<=w2n tab)in Low;change(w2n order+(cap+1)*8<=2952790016)in C.
assert(Fits:(cap+1)*(stride+40)<=2952790016-2701131776-88)by nia.
assert(Q:cap+1<=(2952790016-2701131776-88)/(stride+40)).
{ apply N.div_le_lower_bound;[lia|rewrite N.mul_comm;exact Fits]. }
unfold YFm;lia.
Qed.
End Qag5.

Module QW6.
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

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 Qasr.
Definition YhRb(outer inner:N)i upper :=
if decide((i,upper)=(strlit "i",strlit "cap"))then Some outer else
if decide((i,upper)=(strlit "j",strlit "icap"))then Some inner else None.
Definition YlUM outer inner :=
scan_quote(YhRb outer inner)Ycg7 2(Yh guestFn_update_builder_from_tx).


Import QbqB QaJz QJ.


Local Opaque scan_quote program_ranges Yi builder_table YaZ Yda7 arena_check YR2.


Definition YlVd:=543911243972329305311567121819378407443896819840524141007344080031659094824853110.
End QW6.

Module Q4z.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qb1t QbIK Qasr Q5z QvA QbqB QW6 Qdn QJ QQ QEW QT Qay Qb6.
Open Scope N_scope.
Definition YhRg:=YbfD YceD builder_table.
Definition Y8a:=Qa3J.YaDd YhRg(strlit "idx_start_storage")YdFz.


Local Opaque YceD builder_table YdFz.


Definition YiTM:=293486803080831472088749006331653570459802966806224825713756573228073000.
End Q4z.

Module QXA.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qb1u Qb1n QpK Qdn Qb6 Qdt QqD Qay Qb3 QbP QT QN.
Open Scope N_scope.
Import Qml.
Definition merge_helpers := map strlit["htab_new";"htab_item";"htab_union_into"].
Definition YbKa := fold_left YtH merge_helpers(affine_prices 2).
Definition YjFv := Yl0(YaZ YbKa)2(Yh guestFn_merge_tx_into_block).
Definition Yaqf := 6773837220382997435376652345478208597461006057695486526214165273378887374388769.
Example block_merge_quote : YjFv=Some Yaqf.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbKa affine_prices YtH YaZ Yl0.
Definition YeJc {F}:@Ydk F(YaZ YbKa):=
YoB YtH(fun m=>@Ydk F(YaZ m)) (@YIh F)
merge_helpers(affine_prices 2) (@Y7d F 2).
Theorem YfvE {F}:@Ycm F YI(Yh guestFn_merge_tx_into_block)Yaqf.
Proof. exact(@Yacr F(YaZ YbKa)2(@YeJc F) (Yh guestFn_merge_tx_into_block)Yaqf block_merge_quote). Qed.
End QXA.

Module Q5A.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Definition Yf2g:=6+YiTM+Yaqf.
End Q5A.

Module QpT.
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
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH QcBA QUo.
Definition YebJ:=List.map strlit["lst_new";"bal_ensure_account";"add_storage_read";"add_touched_account";"htab_keys";"u256_from_be";"bal_sort_gt"].
Definition YdiJ:=fold_left YNJ YebJ YbGm.
Definition Yv9 f:=match YaZ YdiJ f with Some n=>Some n|None=>YbON f end.
Definition YdiI(sort:N)f:=if bool_decide(f=strlit "sort_elems")then Some sort else Yv9 f.
Definition YhFR sort:=YdL(YdiI sort)(Yh guestFn_sorted_keys32).
Definition YdiE sort f:=if bool_decide(f=strlit "sorted_keys32")then YhFR sort else YdiI sort f.
Definition YhFO sort:=YaN5(YdiE sort)2(Yh guestFn_bal_encode_account).
Definition YebI sort f:=if bool_decide(f=strlit "bal_encode_account")then YhFO sort else YdiE sort f.
Definition YdiF sort:=YaN5(YebI sort)2(Yh guestFn_build_block_access_list_rlp).






Import QqD.
Local Opaque YbGm YbON.
Lemma YhFS {F}:@Ydk F(YaZ YdiJ).
Proof.
unfold YdiJ;refine(YaBb YNJ(fun m=>@Ydk F(YaZ m))YebJ _ YebJ YbGm(fun b H=>H)Ydt2).
intros m f Env _;unfold YNJ;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Yl0 _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YmI m f ps b sh j Env D(Yacr _ 2 Env b j Q)).
Qed.
Lemma Ycf0 {F}:@Ydk F Yv9.
Proof.
intros f ps p sh n D;unfold Yv9;destruct(YaZ YdiJ f)eqn:B;[intros[= <-];exact(YhFS _ _ _ _ _ D B)|exact(Ye2S _ _ _ _ _ D)].
Qed.
Local Opaque Yv9.
Lemma Yb7L {F} root(start:state 64 F)rest name ps p sh quote:
Ykr root start rest -> FLOOKUP Yi name=Some(ps,(p,sh)) ->
(forall n,quote=Some n ->Ycj root start p n) ->
Ykr root start(fun f=>if bool_decide(f=name)then quote else rest f).
Proof.
intros Env Decl Body f args b ret n D;destruct(bool_decide(f=name))eqn:C;[|exact(Env _ _ _ _ _ D)].
apply bool_decide_spec in C;subst f;rewrite Decl in D;injection D as _ <- _;exact(Body _).
Qed.
Theorem Yflr {F} root(start:state 64 F)sort n:
Ycj root start(Yh guestFn_sort_elems)sort -> YdiF sort=Some n ->
Ycj root start(Yh guestFn_build_block_access_list_rlp)n.
Proof.
intros Sort Q.
assert(E:Ykr root start(YdiI sort)).
{ unfold YdiI;refine(Yb7L root start Yv9(strlit "sort_elems")
[(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)]
(Yh guestFn_sort_elems)One _ _ _ _).
- intros f ps p sh k D P;apply Yfu;exact(Ycf0 _ _ _ _ _ D P).
- vm_compute;reflexivity.
- intros k[= <-];exact Sort. }
assert(K:Ykr root start(YdiE sort)).
{ unfold YdiE;refine(Yb7L root start _(strlit "sorted_keys32") [(strlit "t",One);(strlit "tmp",One)]
(Yh guestFn_sorted_keys32) (Comb[One;One])_ E _ _).
- vm_compute;reflexivity.
- intros k P;exact(YSo root start _ _ E _ _(YVN _)P). }
assert(A:Ykr root start(YebI sort)).
{ unfold YebI;refine(Yb7L root start _(strlit "bal_encode_account") [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)]
(Yh guestFn_bal_encode_account)One _ K _ _).
- vm_compute;reflexivity.
- intros k P;exact(Yc3O root start _ 2 K _ _ P). }
exact(Yc3O root start _ 2 A _ _ Q).
Qed.
End QpT.

Module QcSR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbP QPo QbRn QpK QqD Qdt Qb6 Qdn QN QT Qb3 QQ Qay QaH.
Open Scope N_scope.
Definition YgOi:=YXI |+ (strlit "compute_jumpdests",Yb12).
Definition YgFu:=List.map strlit["get_pre_state_account";"acct_is_empty";"is_account_alive";"get_delegated_code_address"].
Definition YcxX:=List.fold_left YtH YgFu YgOi.
Definition Yiwx:=YdL(YaZ YcxX) (Yh guestFn_prepare_dispatch).
Definition Yepn:=19885858311591827617579760673718272046076810437319864443564883.
Example checked_dispatch_prep:Yiwx=Some Yepn.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YXI YaZ YtH.
Lemma YgOj {F}:@Ydk F(YaZ YcxX).
Proof.
assert(JD:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",panLang.One);(strlit "n",panLang.One)],(Yh guestFn_compute_jumpdests,panLang.One)))by(vm_compute;reflexivity).
pose proof(@YmI F _ _ _ _ _ _ YaVR JD YeC8)as Seed.
exact(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)YgFu YgOi Seed).
Qed.
Theorem Yiww {F}:@Ycm F YI(Yh guestFn_prepare_dispatch)Yepn.
Proof. exact(@Ye7 F(YaZ YcxX)YgOj _ _ checked_dispatch_prep). Qed.
End QcSR.

Module QbbB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Definition YVu:=match Q6m.first_while(Yh guestFn_set_delegation)with
| Some(g,b)=>While g b|None=>Skip end.
Definition YLY:=match YVu with While _ b=>b|_=>Skip end.
Definition YbCp:=indexed_address(strlit "auths")(strlit "i")120.
Local Opaque evaluate.
Lemma YfrM {F} (s t:state 64 F):mapped s ->evaluate(YLY,s)=(None,t) ->
exists w,eval s YbCp=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdH _ _ _ _ _ _ E)as(v & u & A & Next & _).
change(eval s YbCp=Some v)in A.
destruct(YajT s(strlit "auths") (strlit "i")120 v A)as(p & i & P & I & ->).
destruct(YdH _ _ _ _ _ _ Next)as(z & u1 & _ & Next1 & _).
destruct(YdH _ _ _ _ _ _ Next1)as(cid & u2 & Read & _).
exists(Ygh p i 120);split;[exact A|].
cbn[eval is_wf_shape extra.OPT_MMAP set_var set_locals locals]in Read;rewrite !FLOOKUP_UPDATE in Read.
cbn in Read;rewrite ?(proj1 WORD_ADD_0)in Read;unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec _)as[D|]in Read;[|discriminate Read].
change(memaddrs s(Ygh p i 120))in D;rewrite(proj2 M)in D;destruct(YBS _ D);lia.
Qed.
Lemma YfrN w:sourceBase<=w2n w<heapEnd ->
Ywx(w+n2w 120)%w 120<Ywx w 120.
Proof.
intro Room;unfold Ywx;rewrite Yq by(change(dimword 64)with 18446744073709551616;change(2701131776<=w2n w<33806089704)in Room;lia).
rewrite !N.max_r by lia;lia.
Qed.
Lemma YhFa {F} price:@Ycm F YI YLY price ->
@Ycm F YI YVu
(YI YVu+(YI YVu+price)*Yj2 120).
Proof.
intros Price s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st YbCp with Some(Val(Word w))=>Ywx w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(evaluate(While g YLY,s)=(r,t))in E;change(source_work YI(While g YLY)s=Some k)in W.
assert(C:k<=YI YVu+(YI YVu+price)*rank s).
{ eapply(YnI YI g YLY(fun st n=>mapped st /\ n=rank st)price);
[|exact(conj M eq_refl)|exact E|exact Good|exact W].
intros st n v res u[Map ->]G NZ Cl Run Ok;split;[intros h H;exact(Price(dec_clock st)_ _ h Map Run Ok H)|].
destruct(Yape _ _ _ _ G NZ)as(i & I & Rng).
pose proof(YhS(strlit "i")YLY 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(YfrM(dec_clock st)u Map Run)as(w & A & Room).
destruct(YajT(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p & idx & P & Ix & Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as <-.
pose proof(YhS(strlit "auths")YLY 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|split;[exact(YP _ _ _ _ Run Map)|reflexivity]].
unfold rank,YbCp;rewrite(Yud u _ _ _ _ 120 Same Delta),Yans.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold YbCp in A;rewrite A;apply N.add_lt_mono_l,YfrN,Room. }
eapply N.le_trans;[exact C|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,Yj2.
destruct(eval s _)as[[[w]| |]|];try lia;unfold Ywx;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.




 
End QbbB.

Module QbbC.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QcSR QbbB Q6B QbP Qdt Qdn QpK QqD Qb6 QN QT Qb3 Qay QaH Qiz.
Open Scope N_scope.
Definition YgPK:=261336857797455640426627111701187798234936.
Example recover_authority_quote:YdL(YaZ Ya9m)(Yh guestFn_recover_authority)=Some YgPK.
Proof. vm_compute;reflexivity. Qed.
Definition YfrO:=YcxX |+ (strlit "recover_authority",YgPK).
Definition YfrL:=List.map strlit["is_valid_delegation";"validate_authorization_checks";"account_exists";"set_code";"increment_nonce"].
Definition Ybby:=fold_left YtH YfrL YfrO.
Local Opaque YaZ YcxX Ya9m YtH.
Lemma Yebi {F}:@Ydk F(YaZ Ybby).
Proof.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yh guestFn_recover_authority,One)))by(vm_compute;reflexivity).
pose proof(@Ye7 F _ Yg4q _ _ recover_authority_quote)as R.
pose proof(@YmI F _ _ _ _ _ _ YgOj Fn R)as S.
exact(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)YfrL YfrO S).
Qed.
Definition Ygdo:=YdL(YaZ Ybby)YLY.
Definition YfrW(price:N) (g:exp 64) (b:prog 64):=Some((YI(While g b)+price)*Yj2 120).
Definition Yipr price:=normal_quote_using(YfrW price)(YaZ Ybby)(Yh guestFn_set_delegation).
Definition item_price:=25591743792530026171871010946008750840926254800628651894652906.
Definition Yenf:=6633584315506222343477922255396674188764548999776063479588905761232936.
Example checked_authorizations:(Ygdo,Yipr item_price)=(Some item_price,Some Yenf).
Proof. vm_compute;reflexivity. Qed.
Theorem YioT {F}:@Ycm F YI(Yh guestFn_set_delegation)Yenf.
Proof.
pose proof(f_equal fst checked_authorizations)as Quote;change(Ygdo=Some item_price)in Quote.
pose proof(@Ye7 F(YaZ Ybby)Yebi YLY item_price Quote)as Item.
refine(@YAk _ _ _ Yebi _ _ _(f_equal snd checked_authorizations)).
unfold Yh;cbn[guestFn_set_delegation body loop_obligations].
repeat split;intros extra[= <-];exact(YhFa item_price Item).
Qed.
End QbbC.
