From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0004 ProofBatch0009 ProofBatch0006 ProofBatch0015 ProofBatch0018 ProofBatch0155 ProofBatch0038 ProofBatch0014 ProofBatch0023 ProofBatch0040 ProofBatch0007 ProofBatch0010 ProofBatch0008 ProofBatch0003 ProofBatch0011 ProofBatch0012 ProofBatch0017 ProofBatch0005 ProofBatch0016 ProofBatch0019 ProofBatch0041 ProofBatch0035 ProofBatch0039 ProofBatch0021 ProofBatch0020 ProofBatch0042 ProofBatch0027 ProofBatch0026 ProofBatch0045 ProofBatch0013 ProofBatch0022 ProofBatch0119 ProofBatch0154 ProofBatch0044 ProofBatch0024 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0068 ProofBatch0151 ProofBatch0066 ProofBatch0138 ProofBatch0025 ProofBatch0037 ProofBatch0028 ProofBatch0034 ProofBatch0052 ProofBatch0065 ProofBatch0152 ProofBatch0149 ProofBatch0043 ProofBatch0047 ProofBatch0054 ProofBatch0051 ProofBatch0067 ProofBatch0069 ProofBatch0112 ProofBatch0059 ProofBatch0030 ProofBatch0029 ProofBatch0060 ProofBatch0071 ProofBatch0055 ProofBatch0057 ProofBatch0058 ProofBatch0046 ProofBatch0036 ProofBatch0078 ProofBatch0079 ProofBatch0073 ProofBatch0063 ProofBatch0080 ProofBatch0095 ProofBatch0075 ProofBatch0072 ProofBatch0136 ProofBatch0137 ProofBatch0134 ProofBatch0114 ProofBatch0133 ProofBatch0129 ProofBatch0076 ProofBatch0070 ProofBatch0094 ProofBatch0126 ProofBatch0104 ProofBatch0130 ProofBatch0125 ProofBatch0103 ProofBatch0084 ProofBatch0062 ProofBatch0120 ProofBatch0124 ProofBatch0093 ProofBatch0077 ProofBatch0074 ProofBatch0105 ProofBatch0061 ProofBatch0132 ProofBatch0146 ProofBatch0106 ProofBatch0053 ProofBatch0089 ProofBatch0139 ProofBatch0081 ProofBatch0088 ProofBatch0056 ProofBatch0082 ProofBatch0118 ProofBatch0096 ProofBatch0102 ProofBatch0097 ProofBatch0091 ProofBatch0140 ProofBatch0131 ProofBatch0123 ProofBatch0127 ProofBatch0116 ProofBatch0086 ProofBatch0111 ProofBatch0049 ProofBatch0064 ProofBatch0090 ProofBatch0099 ProofBatch0083 ProofBatch0033 ProofBatch0092 ProofBatch0100 ProofBatch0101 ProofBatch0122 ProofBatch0085 ProofBatch0098 ProofBatch0031 ProofBatch0032 ProofBatch0117 ProofBatch0121 ProofBatch0128 ProofBatch0135 ProofBatch0050 ProofBatch0141 ProofBatch0142 ProofBatch0144.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require NArith List Lia Bool Relations ZArith.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.

Module Qa2u.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YacY:=Yaly(Yaly(Yaly Yhj4 guestAst)guestAst)guestAst.
Lemma YcSu {F}:@YagD F YacY.
Proof. apply Ya6b,Ya6b,Ya6b,YlCN. Qed.
Definition price_in(m:Yoa) (f:mlstring):N:=match FLOOKUP m f with Some n=>n |None=>0 end.
Definition Ya5U f:=Yj2 32*(1+(1+price_in YacY f)).
Local Transparent Yi guestAst.
Definition YbJp:=List.map strlit["htr_pbytes";"htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition YhAq(m:Yoa):=List.forallb(fun f=>match FLOOKUP m f with Some _=>true |None=>false end)YbJp.
Example list_functions_priced:YhAq YacY=true.
Proof. vm_compute;reflexivity. Qed.


Lemma YgCV:List.In(strlit "htr_pbytes",2%nat)YQz. Proof. apply YbsF;vm_compute;reflexivity. Qed.
Lemma Yfju:List.In(strlit "htr_withdrawal",1%nat)YQz. Proof. apply YbsF;vm_compute;reflexivity. Qed.
Lemma Ydrx:List.In(strlit "htr_deposit",1%nat)YQz. Proof. apply YbsF;vm_compute;reflexivity. Qed.
Lemma Yd40:List.In(strlit "htr_wdreq",1%nat)YQz. Proof. apply YbsF;vm_compute;reflexivity. Qed.
Lemma Ydn3:List.In(strlit "htr_cons",1%nat)YQz. Proof. apply YbsF;vm_compute;reflexivity. Qed.
Lemma Ydi4:List.In(strlit "htr_bdep",1%nat)YQz. Proof. apply YbsF;vm_compute;reflexivity. Qed.
Lemma Ydjz:List.In(strlit "htr_bexit",1%nat)YQz. Proof. apply YbsF;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque YacY.
Lemma YjuN {F} f:List.In f YbJp ->@YawK F f(price_in YacY f).
Proof.
intro In;pose proof(proj1(List.forallb_forall _ _)list_functions_priced f In)as P;cbv beta in P.
apply YcSu;unfold price_in;destruct(FLOOKUP YacY f);[reflexivity|discriminate P].
Qed.
Lemma YfId {F} f args i:List.In f YbJp ->@YBN F(counted_call f args i) (1+price_in YacY f).
Proof.
intro In;rewrite <-(N.add_0_r(1+_));apply Ybg8;[exact(YjBG f args _(YjuN f In))|].
intros s _;exact(YCX(Assign Local i(increment i(n2w 1)))0 eq_refl s).
Qed.
Definition YaDT:=strlit "roots".
Definition i_key:=strlit "i".
Lemma list_loop {F} g f args j:List.In f YbJp ->List.In(f,j)YQz ->List.nth_error args j=Some(slot(Var Local YaDT)i_key 32) ->
@YBN F(While g(counted_call f args i_key)) (Ya5U f).
Proof.
intros Is In Arg;unfold Ya5U;apply(YfH7 YQz g f args i_key YaDT 32 j _ YaVU In Arg);
[vm_compute;reflexivity|lia|exact(YfId f args i_key Is)].
Qed.
Lemma YlcX(P:list edge ->N ->Prop)a x b y:P a x ->P b y ->forall q k,List.In(q,k) [(a,x);(b,y)] ->P q k.
Proof. intros A B q k[E|[E|[]]];injection E as <- <-;assumption. Qed.
Lemma listed f:List.existsb(fun g=>bool_decide(g=f))YbJp=true ->List.In f YbJp.
Proof. intro H;apply List.existsb_exists in H as(x & In & E);apply bool_decide_spec in E;subst;exact In. Qed.
Definition payload:=Yh guestFn_htr_payload.
Definition rights n:=List.repeat right_seq n.
Definition nests n:=List.repeat nested n.
Definition Ycc9:=(nests 3++rights 13++nests 5++[left_seq])%list.
Definition YbmA:=(nests 3++rights 13++nests 5++rights 3++nests 2++rights 2++[left_seq])%list.
Definition YaCi(p:prog 64):exp 64:=match p with While g _=>g |_=>Const(n2w 0)end.
Definition Yb28(p:prog 64):list(exp 64):=match p with While _(Seq(Call _ _ a)_)=>a |_=>[]end.
Lemma YdLt:site Ycc9 payload=While(YaCi(site Ycc9 payload)) (counted_call(strlit "htr_pbytes") (Yb28(site Ycc9 payload))i_key) /\
List.nth_error(Yb28(site Ycc9 payload))2=Some(slot(Var Local YaDT)i_key 32) /\
site YbmA payload=While(YaCi(site YbmA payload)) (counted_call(strlit "htr_withdrawal") (Yb28(site YbmA payload))i_key) /\
List.nth_error(Yb28(site YbmA payload))1=Some(slot(Var Local YaDT)i_key 32).
Proof. repeat split;reflexivity. Qed.
Definition YeQF:=[(Ycc9,Ya5U(strlit "htr_pbytes"));(YbmA,Ya5U(strlit "htr_withdrawal"))].
Definition payload_price:=match Yqd YacY YeQF payload with Some n=>n |None=>0 end.
Example payload_price_checked:Yqd YacY YeQF payload=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Theorem Yj6W {F}:@YBN F payload payload_price.
Proof.
destruct YdLt as(L1 & A1 & L2 & A2).
refine(YeID YacY YcSu payload YeQF _ _ payload_price_checked).
apply YlcX.
- rewrite L1;exact(list_loop _ _ _ 2(listed(strlit "htr_pbytes")eq_refl)YgCV A1).
- rewrite L2;exact(list_loop _ _ _ 1(listed(strlit "htr_withdrawal")eq_refl)Yfju A2).
Qed.

 
Definition YDp:=strlit "kind".
Definition step_i:prog 64:=Assign Local i_key(increment i_key(n2w 1)).
Fixpoint dispatch args(fs:list(N*mlstring)):prog 64:=match fs with[]=>step_i
|(c,f)::r=>Seq(If(Cmp Equal(Var Local YDp) (Const(n2w c))) (Call(Some(None,None))f args)panLang.Skip) (dispatch args r)end.
Definition differs(w:word 64) (x:N*mlstring):bool:=negb(bool_decide(w=n2w(fst x))).
Fixpoint pick(w:word 64) (fs:list(N*mlstring)):option mlstring:=match fs with[]=>None
|(c,f)::r=>if bool_decide(w=n2w c)then if List.forallb(differs w)r then Some f else None else pick w r end.
Lemma kind_guard {F} (s:state 64 F)w c:Ya s YDp w ->eval s(Cmp Equal(Var Local YDp) (Const(n2w c)))=Some(ValWord(if bool_decide(w=n2w c)then n2w 1 else n2w 0)).
Proof. intro K;cbn[eval];rewrite K;reflexivity. Qed.
Lemma Yg7O {F} (s:state 64 F)w c f args p:Ya s YDp w ->bool_decide(w=n2w c)=false ->
evaluate(Seq(If(Cmp Equal(Var Local YDp) (Const(n2w c))) (Call(Some(None,None))f args)panLang.Skip)p,s)=evaluate(p,s).
Proof.
intros K D;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
rewrite(kind_guard s w c K),D;cbn[ValWord];change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Lemma Yepo {F} args w fs:forall s:state 64 F,Ya s YDp w ->List.forallb(differs w)fs=true ->evaluate(dispatch args fs,s)=evaluate(step_i,s).
Proof.
induction fs as[|[c f]r IH];intros s K D;[reflexivity|];cbn[List.forallb]in D;apply andb_true_iff in D as(A & B);cbn[dispatch].
rewrite(Yg7O s w c f args _ K);[exact(IH s K B)|apply negb_true_iff;exact A].
Qed.
Lemma YbqE {F} args w f fs:forall s:state 64 F,Ya s YDp w ->pick w fs=Some f ->evaluate(dispatch args fs,s)=evaluate(counted_call f args i_key,s).
Proof.
induction fs as[|[c g]r IH];intros s K P;[discriminate P|];cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:cbn[dispatch];rewrite(Yg7O s w c g args _ K D);exact(IH s K P).
destruct(List.forallb(differs w)r)eqn:R;[|discriminate P];injection P as ->;unfold counted_call;cbn[dispatch].
rewrite !(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite !fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
rewrite(kind_guard s w c K),D;cbn[ValWord];change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E;[reflexivity|].
refine(Yepo args w r t _ R);unfold Ya;rewrite(Ybl YDp(Call(Some(None,None))f args)eq_refl _ _ _ E Logic.I);exact K.
Qed.
Definition YTJ:=[(0,strlit "htr_deposit");(1,strlit "htr_wdreq");(2,strlit "htr_cons");(3,strlit "htr_bdep");(4,strlit "htr_bexit")].
Definition Yahr:=Yh guestFn_htr_request_list.
Definition request_loop:=site[nested;nested;nested;left_seq]Yahr.
Definition YQY:list(exp 64):=match request_loop with While _(Seq(If _(Call _ _ a)_)_)=>a |_=>[]end.
Lemma request_shape:request_loop=While(YaCi request_loop) (dispatch YQY YTJ) /\
List.nth_error YQY 1=Some(slot(Var Local YaDT)i_key 32).
Proof. split;reflexivity. Qed.
Lemma YkIY {F} w f:pick w YTJ=Some f ->List.In f YbJp ->List.In(f,1%nat)YQz ->
forall s:state 64 F,mapped s ->Ya s YDp w ->clock s<=Ya5U f+clock(snd(evaluate(request_loop,s))).
Proof.
intros P Is In s M K;destruct request_shape as(Sh & Arg);rewrite Sh;unfold Ya5U.
apply(YeKm(YaCi request_loop)_(slot(Var Local YaDT)i_key 32)32(1+price_in YacY f) (fun u=>Ya u YDp w)ltac:(lia));try auto.
- intros a Ma Ka;rewrite(YbqE YQY w f _ a Ka P);exact(YfId f YQY i_key Is a Ma).
- intros a t Ma Ka E;rewrite(YbqE YQY w f _ a Ka P)in E.
refine(Ya3i YQz f YQY i_key(Var Local YaDT)32 1(fun u=>Ya u YDp w)YaVU In Arg eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybl YDp(counted_call f YQY i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(YbgS _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.

 
Fixpoint kept_path key(path:list edge) (p:prog 64):bool:=match path,p with
|[],_=>true |nested::q,Dec k _ _ r=>negb(bool_decide(key=k))&&kept_path key q r
|nested::q,DecCall k _ _ _ r=>negb(bool_decide(key=k))&&kept_path key q r
|left_seq::q,Seq l _=>kept_path key q l |right_seq::q,Seq l r=>framed key l&&kept_path key q r |_,_=>false end%bool.
Lemma Yg0k(a b:mlstring):bool_decide(a=b)=false ->a=b ->False.
Proof. intros D E;apply(proj2(bool_decide_spec _))in E;congruence. Qed.
Lemma some_value(a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem Yjnl {F} m key w n:@YagD F m ->forall path p b,
(forall s:state 64 F,mapped s ->Ya s key w ->clock s<=n+clock(snd(evaluate(site path p,s)))) ->
surround_price m path p n=Some b ->kept_path key path p=true ->
forall s:state 64 F,mapped s ->Ya s key w ->clock s<=b+clock(snd(evaluate(p,s))).
Proof.
intros S path;induction path as[|e path IH];intros p b Core P Kp s M K;[injection P as <-;exact(Core s M K)|].
destruct e,p;try discriminate P;cbn[surround_price]in P;cbn[kept_path]in Kp;cbn[site]in Core.
- apply andb_true_iff in Kp as(D & Kp);apply negb_true_iff in D;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[v|];[|cbn[snd];lia];destruct(bool_decide(_=shape_of v));[|cbn[snd];lia].
match goal with |-context[evaluate(p,?u)]=>pose proof(IH p b Core P Kp u M)as B;assert(Ku:Ya u key w)by
(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[exfalso;exact(Yg0k _ _ D(eq_sym Eq))|exact K])end.
specialize(B Ku);match goal with |-context[evaluate ?x]=>destruct(evaluate x)end;exact B.
- apply andb_true_iff in Kp as(D & Kp);apply negb_true_iff in D.
destruct(FLOOKUP m _)as[c|]eqn:L;[|discriminate P];destruct(surround_price m path p n)as[k|]eqn:Q;[|discriminate P];apply some_value in P;rewrite <-P;clear P.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]; [|cbn[snd];lia]. rewrite(proj1 M).
destruct(lookup_code _ _ _)as[[q[ls sh]]|]eqn:Lk; [|cbn[snd];lia].
destruct(clock s =? 0)eqn:Z; [apply N.eqb_eq in Z;lia|]. apply N.eqb_neq in Z.
rewrite fix_clock_evaluate. pose proof(S _ _ L _ _ _ _ Lk(set_locals ls(dec_clock s))M)as Cal.
destruct(evaluate(q,_))as[[r|]t]eqn:E;cbn[snd clock set_locals dec_clock set_clock]in Cal.
2: cbn[snd];lia.
destruct r;try(cbn[clock snd set_locals empty_locals];lia).
destruct(_ && _)%bool; [|cbn[snd];lia].
match goal with |- context[evaluate(p,?u)] =>
pose proof(IH p k Core Q Kp u(YP _ _ _ _ E M))as B;assert(Ku:Ya u key w)by
(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[exfalso;exact(Yg0k _ _ D(eq_sym Eq))|exact K]);
specialize(B Ku);destruct(evaluate(p,u))end.
cbn[snd clock set_var set_locals]in *;lia.
- destruct(surround_price m path p1 n)as[k|]eqn:Q;[|discriminate P];destruct(summarize m p2)as[c|]eqn:A;[|discriminate P];apply some_value in P;rewrite <-P;clear P.
apply YOE;[exact(IH p1 k Core Q Kp s M K)|intros t E;exact(Ya6d m S _ _ A t(YP _ _ _ _ E M))].
- apply andb_true_iff in Kp as(D & Kp).
destruct(summarize m p1)as[c|]eqn:A;[|discriminate P];destruct(surround_price m path p2 n)as[k|]eqn:Q;[|discriminate P];apply some_value in P;rewrite <-P;clear P.
apply YOE;[exact(Ya6d m S _ _ A s M)|intros t E;apply(IH p2 k Core Q Kp t(YP _ _ _ _ E M))].
unfold Ya;rewrite(Ybl key p1 D _ _ _ E Logic.I);exact K.
Qed.
End Qa2u.

Module Qban.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst YacY.

 
Definition YbtA f:=match surround_price YacY[nested;nested;nested;left_seq]Yahr(Ya5U f)with Some n=>n |None=>0 end.
Definition known(o:option N):bool:=match o with Some _=>true |None=>false end.
Definition YgfO(f:mlstring):bool:=known(surround_price YacY[nested;nested;nested;left_seq]Yahr(Ya5U f)).
Example kind_prices:List.forallb(fun x=>YgfO(snd x))YTJ=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma YdRT:FLOOKUP Yi(strlit "htr_request_list")=Some([(YDp,One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(Yahr,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma Yjnv c f:List.In(c,f)YTJ ->surround_price YacY[nested;nested;nested;left_seq]Yahr(Ya5U f)=Some(YbtA f).
Proof.
intro In;pose proof(proj1(List.forallb_forall _ _)kind_prices(c,f)In)as P;cbn beta in P;change(snd(c,f))with f in P;unfold YgfO in P;unfold YbtA;revert P.
generalize(surround_price YacY[nested;nested;nested;left_seq]Yahr(Ya5U f));intros[n|]P;[reflexivity|discriminate P].
Qed.
Lemma Yc5D {F} c f:List.In(c,f)YTJ ->pick(n2w c)YTJ=Some f ->List.In f YbJp ->List.In(f,1%nat)YQz ->
forall s:state 64 F,mapped s ->Ya s YDp(n2w c) ->clock s<=YbtA f+clock(snd(evaluate(Yahr,s))).
Proof.
intros In P Is Touch;apply(Yjnl YacY YDp(n2w c) (Ya5U f)YcSu[nested;nested;nested;left_seq]Yahr(YbtA f));
[exact(YkIY(n2w c)f P Is Touch)|exact(Yjnv c f In)|vm_compute;reflexivity].
Qed.
Lemma YcQE {F} c args n:(forall s:state 64 F,mapped s ->Ya s YDp(n2w c) ->clock s<=n+clock(snd(evaluate(Yahr,s)))) ->
@YBN F(Call(Some(None,None)) (strlit "htr_request_list") (Const(n2w c)::args)) (1+n).
Proof.
intros B s M;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP(eval s) (Const(n2w c)::args))as[vs|]eqn:A;[|cbn[snd];lia]. rewrite(proj1 M).
destruct(lookup_code Yi _ vs)as[[p[ls sh]]|]eqn:L;[|cbn[snd];lia].
destruct(YcW6 _ _ _ _ _ _ _ _ 0%nat YDp One(n2w c)YdRT L eq_refl(YcZh s _ _ 0%nat(Const(n2w c))_ A eq_refl eq_refl))as(-> & K).
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;cbn[snd];lia|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate;specialize(B(set_locals ls(dec_clock s))M K).
destruct(evaluate(Yahr,set_locals ls(dec_clock s)))as[[r|]t]eqn:E;cbn[snd clock set_locals dec_clock set_clock]in B;[|cbn[snd];lia].
destruct r;try(cbn[clock snd set_locals empty_locals];lia). destruct(negb _);cbn[clock snd set_locals];lia.
Qed.
Definition requests:=Yh guestFn_htr_requests.
Definition request_site n:=(nests 2++rights n++[left_seq])%list.
Definition YhTy(p:prog 64):list(exp 64):=match p with Call _ _(_::a)=>a |_=>[]end.
Definition YcVz c n:prog 64:=Call(Some(None,None)) (strlit "htr_request_list") (Const(n2w c)::YhTy(site(request_site n)requests)).
Lemma YkIA:site(request_site 0)requests=YcVz 0 0 /\site(request_site 1)requests=YcVz 1 1 /\site(request_site 2)requests=YcVz 2 2 /\
site(request_site 3)requests=YcVz 3 3 /\site(request_site 4)requests=YcVz 4 4.
Proof. repeat split;reflexivity. Qed.
Definition YeZ9:=[(request_site 0,1+YbtA(strlit "htr_deposit"));(request_site 1,1+YbtA(strlit "htr_wdreq"));
(request_site 2,1+YbtA(strlit "htr_cons"));(request_site 3,1+YbtA(strlit "htr_bdep"));(request_site 4,1+YbtA(strlit "htr_bexit"))].
Definition requests_price:=match Yqd YacY YeZ9 requests with Some n=>n |None=>0 end.
Example requests_price_checked:Yqd YacY YeZ9 requests=Some requests_price.
Proof. vm_compute;reflexivity. Qed.
Lemma YlcT(P:list edge ->N ->Prop)a b c d e v w x y z:P a v ->P b w ->P c x ->P d y ->P e z ->
forall q k,List.In(q,k) [(a,v);(b,w);(c,x);(d,y);(e,z)] ->P q k.
Proof. intros A B C D E q k[H|[H|[H|[H|[H|[]]]]]];injection H as <- <-;assumption. Qed.
Theorem requests_cost {F}:@YBN F requests requests_price.
Proof.
destruct YkIA as(C0 & C1 & C2 & C3 & C4).
refine(YeID YacY YcSu requests YeZ9 _ _ requests_price_checked);apply YlcT.
- rewrite C0;apply YcQE,(Yc5D 0(strlit "htr_deposit"));[cbn[YTJ List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_deposit")eq_refl)|exact Ydrx].
- rewrite C1;apply YcQE,(Yc5D 1(strlit "htr_wdreq"));[cbn[YTJ List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_wdreq")eq_refl)|exact Yd40].
- rewrite C2;apply YcQE,(Yc5D 2(strlit "htr_cons"));[cbn[YTJ List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_cons")eq_refl)|exact Ydn3].
- rewrite C3;apply YcQE,(Yc5D 3(strlit "htr_bdep"));[cbn[YTJ List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_bdep")eq_refl)|exact Ydi4].
- rewrite C4;apply YcQE,(Yc5D 4(strlit "htr_bexit"));[cbn[YTJ List.In];auto 6|vm_compute;reflexivity|exact(listed(strlit "htr_bexit")eq_refl)|exact Ydjz].
Qed.
Definition request_map:=YacY |+ (strlit "htr_payload",payload_price) |+ (strlit "htr_requests",requests_price).
Local Transparent Yi guestAst.
Lemma YeQw:exists ps rt,FLOOKUP Yi(strlit "htr_payload")=Some(ps,(payload,rt)).
Proof. eexists _,_;vm_compute;reflexivity. Qed.
Lemma requests_decl:exists ps rt,FLOOKUP Yi(strlit "htr_requests")=Some(ps,(requests,rt)).
Proof. eexists _,_;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma request_map_sound {F}:@YagD F request_map.
Proof.
destruct YeQw as(ps & rt & D);destruct requests_decl as(ps' & rt' & D').
apply Ya7B;[apply Ya7B;[exact YcSu|]|];eapply YaTP;[exact D|exact Yj6W|exact D'|exact requests_cost].
Qed.
Definition Ye0e:=match summarize request_map(Yh guestFn_htr_new_payload_request)with Some n=>n |None=>0 end.
Example request_ticks_checked:summarize request_map(Yh guestFn_htr_new_payload_request)=Some Ye0e.
Proof. vm_compute;reflexivity. Qed.
Example request_ticks_value:Ye0e=4287738552893143003829.
Proof. vm_compute;reflexivity. Qed.
Theorem YkIQ {F}:@YBN F(Yh guestFn_htr_new_payload_request)Ye0e.
Proof. exact(Ya6d request_map request_map_sound _ _ request_ticks_checked). Qed.
End Qban.

Module QdcJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Definition YeJl:=YlO(Yh guestFn_htr_new_payload_request)4287738552893143003829.
Lemma YjF5 {F}:@Ycm F YI(Yh guestFn_htr_new_payload_request)YeJl.
Proof.
eapply(YcDI(strlit "htr_new_payload_request") [(strlit "si",One);(strlit "out",One)]_ One);[vm_compute;reflexivity|reflexivity|].
intros vs p ls sh L;apply Y9q;refine(YaTP _ _ _ _ _ _ _ _ _ _ _ L);[vm_compute;reflexivity|].
rewrite <-request_ticks_value;exact YkIQ.
Qed.


Theorem YjGa:phase_ok Merkle YeJl.
Proof. intros input Gas out events E O ctxt s0 k res fin C D Run Outcome;exact(Yfu _ _ _ _ YjF5). Qed.
End QdcJ.

Module QdcK.
Import Base.
Import QmQ QrN Qqf QhM Qbam QJP QKW QXL QvI QQe QQj QdcJ Qa7G Qqt Qq6 QwN QN0 QqE QLa QcY Qay QN QT.
Import Ast.
Open Scope N_scope.
 
Definition YcAN:=Eval vm_compute in YayA Ya9r Y6T.
Definition YdVM:=Eval vm_compute in YaVX+2*YcAN.
Definition Yc8t:=Eval vm_compute in match YaRp table_limit Ya9r Y6T YaHq with Some n=>n|None=>0 end.
Lemma Yk4B:YayA Ya9r Y6T=YcAN.
Proof. vm_compute;reflexivity. Qed.
Lemma Yk4u:YaVX+2*YcAN=YdVM.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg23:YaRp table_limit Ya9r Y6T YaHq=Some Yc8t /\dead_cost(Yh guestFn_compute_state_root)<=Yc8t.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque YaRp YayA Ya9r Y6T YaHq Yc8t YcAN YdVM YaVX.
Theorem Yg25:phase_ok PayloadTrie YcAN.
Proof. rewrite <-Yk4B;exact(Yddl _ _ Ye6z(Yc68 Ydh)). Qed.
Theorem Yk4v:phase_ok Header YdVM.
Proof. rewrite <-Yk4u;exact(Yf6p _ Yg25). Qed.
Theorem Yk4A:phase_ok StateRoot Yc8t.
Proof. exact(YhaM _ _ _ _ Ye6z(Yc68 Ydh)(Yf12 Ydh)(proj1 Yg23)(proj2 Yg23)). Qed.
Definition second_prices:prices:=replaced(replaced(replaced(replaced(YdeR today Ybyb Ybe5 Ye29)
PayloadTrie YcAN)Header YdVM)StateRoot Yc8t)Merkle YeJl.
Theorem Yk4x:YHQ second_prices.
Proof.
apply YBZ;[|exact YjGa].
apply YBZ;[|exact Yk4A].
apply YBZ;[|exact Yk4v].
apply YBZ;[|exact Yg25].
exact(YkVl _ Yly6).
Qed.
End QdcK.

Module QdRh.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Qlg Qbh Qxx Qa1 Qwv Qdn Qjw QPF QaQ Qx3.
Import Q6z QhM QkJ.
Import QXL Qaca QaSP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition YcJu:=Eval vm_compute in match Y4F Ybyb YE8 with Some t=>t|None=>0 end.
Lemma YhNF:Y4F Ybyb YE8=Some YcJu.
Proof. vm_compute;reflexivity. Qed.


Theorem YiTQ p:YHQ p ->YHQ(replaced p Transactions(window_rows YcJu)).
Proof. exact(YhNH Ydh Yf7 p _ _ YhNF YgYZ). Qed.
End QdRh.

Module QdRi.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf Qbam QbLQ QpT.
Open Scope N_scope.
 
Definition Ycev:N:=14358219240370299625074847586509298999326564573776726169073821395474143808716690.
Lemma YhtK:YdiF Yc95=Some Ycev.
Proof. vm_compute;reflexivity. Qed.
Theorem YhtI:phase_ok AccessList Ycev.
Proof.
refine(Yb9 _ _ _ Yh1);intros input ctxt s0 k _.
exact(Yflr _ _ Yc95 Ycev(Yfu _ _(Yh guestFn_sort_elems)Yc95(@YlfP HostMemory))YhtK).
Qed.
End QdRi.

Module QdRj.
Import Base.
Import QmQ QrN Qqf QdcK QdRh QdRi QsE Qay.
Open Scope N_scope.
 
Local Opaque second_prices YcJu Ycev.
Definition Yd11:prices:=replaced(replaced second_prices Transactions(window_rows YcJu))AccessList Ycev.
Theorem YlxB:YHQ Yd11.
Proof. apply YBZ;[exact(YiTQ _ Yk4x)|exact YhtI]. Qed.
Local Transparent second_prices YcJu Ycev.
End QdRj.

Module QdcL.
Import Base.
Import Ast.
Import QmQ QrN Qqf QhM Qbam QJP QKW QvI QQe QQj QdcJ Qa7G Qqt Qq6 QwN QN0 QqE QLa QcY QN QT.
Import QdcK QdRj QaDZ QI6 QDk QaUU QXL QsE Qay.
Import ListNotations.
Open Scope N_scope.
 
Definition Ycni:=Eval vm_compute in match YaRp table_limit Ya9r Y6T YS4 with Some n=>n|None=>0 end.
Lemma YfZY:YaRp table_limit Ya9r Y6T YS4=Some Ycni /\dead_cost(Yh guestFn_compute_state_root)<=Ycni.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque YaRp Ya9r Y6T YS4 Ycni Yd11 YcFL YczT Yc7d Yc7e YbUM capped_state_init window_rows.
Theorem YiPl:phase_ok StateRoot Ycni.
Proof. exact(YhaM _ _ _ _ Ye6z(Yc68 Ydh)YbrT(proj1 YfZY)(proj2 YfZY)). Qed.
Definition Yeun:prices:=replaced(replaced(replaced(replaced(replaced(replaced(replaced Yd11
StateRoot Ycni)Block YbUM)Init capped_state_init)
Withdrawals YcFL)SystemCall YczT)Requests Yc7d)Transactions(window_rows Yc7e).
Theorem YiPk:YHQ Yeun.
Proof.
apply YkVp.
apply YBZ;[|exact init_capped].
apply YBZ;[|exact YhLM].
apply YBZ;[exact YlxB|exact YiPl].
Qed.
Local Transparent YaRp Ya9r Y6T YS4 Ycni Yd11 YcFL YczT Yc7d Yc7e YbUM capped_state_init window_rows.
End QdcL.

Module Qbmq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Import QDB QE5 QAL QaVI QJ9 QaUV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+Yjg(w2n(p-(d+n2w 9))%w)|_=>800 end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(Ybt3 F)|exact(YaaL F)|exact(Ybej F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=Yjg ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
Qed.
Lemma YiLA(d a b c e:word 64):w2n a<=9 ->w2n b<=9 ->w2n c<=29 ->w2n e<=9 ->finish_steps[panSem.Val(Word d);panSem.Val(Word(d+n2w 9+a+b+c+e)%w)]<=2300.
Proof.
intros A B C E;cbn[finish_steps].
replace(d+n2w 9+a+b+c+e-(d+n2w 9))%w with(a+b+c+e)%w by stack_removeProof.wring.
assert(L:w2n(a+b+c+e)%w<=56).
{ rewrite <-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),<-(n2w_w2n e),!word_add_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small;lia. }
unfold Yjg;lia.
Qed.
Definition withdrawal_cost:N:=8000.
Lemma YcFz F:@Ycm F YI(Yh guestFn_encode_withdrawal_rlp)withdrawal_cost.
Proof.
refine(YaeZ[(strlit "alloc",_);(strlit "rlp_encode_word",_);(strlit "rlp_encode_bytes",_);(strlit "rlp_finish_list",_)]40 _[strlit "wd"]_ _ _);
[tables;[exact(Y2G F)|exact(YbYn F)|exact(YaGX F)|exact(finish_list_spec F)]|].
intros[|wd[|? ?]]w kx L Hx;try discriminate L;clear L;unfold withdrawal_cost in Hx.
unfold guestFn_encode_withdrawal_rlp;walk.
Ltac pieces:=match goal with |-match wordLang.word_op ?a ?b with _=>_ end=>destruct(wordLang.word_op a b)| |-match ?x with _=>_ end=>destruct x end.
Ltac twenty:=match goal with H:_<=Yr3(w2n ?a) |-_=>let E:=fresh in assert(E:Yr3(w2n a)=1200)by(vm_compute;reflexivity);rewrite E in H;clear E end.
all:repeat(progress(try pieces;walk;try twenty;try solve[apply Hx;unfold after,Yr3,YjN in *;lia])).
all:match goal with H:_<=finish_steps[_;panSem.Val(Word(?d+_+?a+?b+?c+?e)%w)],A:written _ _ _(panSem.Val(Word ?a)),B:written _ _ _(panSem.Val(Word ?b)),
C:YNy[_;_;panSem.Val(Word ?n)] (panSem.Val(Word ?c)),D:written _ _ _(panSem.Val(Word ?e)) |-_=>
assert(Fs:finish_steps[panSem.Val(Word d);panSem.Val(Word(d+n2w 9+a+b+c+e)%w)]<=2300)
by(refine(YiLA d a b c e(proj2(proj2 A)) (proj2(proj2 B))_(proj2(proj2 D)));exact(proj1(proj2(proj2(proj2 C)))));
pose proof(N.le_trans _ _ _ H Fs)end.
all:apply Hx;unfold after in *;lia.
Qed.

Lemma YcFC:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
End Qbmq.

Module Qbon.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Definition trie_price:N:=Eval vm_compute in YayA set_price root_price.
Lemma trie_price_checked:YayA set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite <-trie_price_checked;exact(Yddl _ _ sharp_set sharp_root). Qed.

Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=23135240787201409085250164882226.
Lemma payload_checked:Yl0(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(Ydo1 _ _ _ _ payload_checked).
refine(YMY _ _ _ _ _ _ _ requests_known(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(YaAa _ _ _ _(Ya1k _)requests_checked). }
refine(YMY _ _ _ _ _ _ _ YcFC(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(YcFz _). }
exact(YMY _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.

 
Definition block_known f:=least(YcaR f)(YcJd f).
Lemma block_known_sound F:@Ydk F block_known.
Proof. exact(YcV2 F _ _(YbP2 F)(YfvH F)). Qed.


Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))Y9P then Some(0,[f])else option_map Y4v(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Y9P then Some(cost f)else block_known f.


Local Opaque block_known.
End Qbon.

Module QSc.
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
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import QiJ.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
 
Lemma work_more {F}(s:state 64 F)p a b:YbV s p a ->a<=b ->YbV s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YaqL(count_word "sw") (YaqL zero
(1+((scan_cost(below(strlit "i") (var "cap"))YEj r1 L+c*2952790018)+tail_cost r3 r4 w e L))).
Definition heap_root_calc L c callee w:=
bind(heap_quote c callee no_marks slot_row) (fun r=>bind(heap_quote c callee no_marks YaCV) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t))YEj) (fun r1=>
bind(region_quote no_marks no_loops callee YWX) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YacB) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Wit:Ycj root start(Yh guestFn_mpt_from_witness)w.
Local Opaque slot_row YEj YWX account_row YaCV YbQn YacB scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YaXT(YbLO r L).
Proof.
intros Row s R M.
destruct phrases as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & E3).
rewrite E1 in R|-*;unfold YbLO;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as <-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab & pos & Tab & Slot & Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YYq _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+ exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+ intros st y;exact(YapH "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+ intros st H;exact H.
+ exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+ exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+ exact M.
+ apply Y7k;[discriminate|apply YNM].
+ exact(YNM _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YP _ _ _ _ Run M)(Ye8Y u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YaCV t ->paid C root start YadL(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as <-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YaXT(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+ exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+ vm_compute;reflexivity.
+ intros st v _ _;reflexivity.
+ intros st _;reflexivity.
+ exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+ exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+ exact M.
+ apply YNM.
+ vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YP _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YEj r1 ->Ycj root start YWX r3 ->
Ycj root start account_row r4 ->Ycj root start YacB e ->
Ycj root start YXb(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbV s YXb(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab & pos & Tab & Slot & Fit).
destruct phrases as(E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & _).
destruct root_strides as(St & Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(Yacy root start);[exact R|];intros v V R1.
pose proof(YYq _ _ _ _ _ Tab Slot V)as ->.
apply(Yacy root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as <-.
set(s2:=set_var(strlit "i")_ _)in *.
assert(Cap:Ya s2(strlit "cap")pos)by(apply Y7k;[discriminate|apply YNM]).
rewrite E2 in R2|-*.
apply Yze.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")YEj pos r1 L _ small _ _ _ Row1 _ M(YNM _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YapH "cap" YEj pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold room;pose proof(YcSP(globals s2));lia. }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YP _ _ _ _ Run M)as M3.
pose proof(YcrC(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YcIY;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs & _ & Look & _).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply Y7k;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply YaIe;intros z Z Run4;cbn[zero eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YWX YbaY pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(YapH "cap" YWX pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YNM|apply Y7k;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab & apos & Atab & Aslot & Afit).
rewrite E6 in R6|-*;apply(Yacy root start);[exact R6|];intros av AV R7.
pose proof(YYq _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply YaIe;intros z Z Run7;cbn[zero eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YacB apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(YapH "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YNM|apply Y7k;[discriminate|apply YNM]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.

Local Opaque region_quote heap_quote YXb YadL mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:
marked_regions(mark_at "pass" a)YEj=[(YadL,a)] /\ marked_regions(mark_at "cap" b)replay=[(YXb,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C callee w=Some n ->Ycj root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>Y4f root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r & Q0 & Q);apply bind_some in Q as(t & Qt & Q);apply bind_some in Q as(r1 & Q1 & Q).
apply bind_some in Q as(r3 & Q3 & Q);apply bind_some in Q as(r4 & Q4 & Q);apply bind_some in Q as(e & Qe & Q).
assert(Pass:paid C root start YadL(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start YEj r1).
{ refine(quote_marks C root start callee Env _ _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(Y4f root start _ _ replay n Env _ Q);apply Y3M;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QSc.

Module QdcM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
 
Definition witness_params:=match FLOOKUP Yi(strlit "mpt_from_witness")with Some(ps,_)=>ps|None=>[]end.
Lemma witness_decl:FLOOKUP Yi(strlit "mpt_from_witness")=Some(witness_params,(Yh guestFn_mpt_from_witness,One)).
Proof. vm_compute;reflexivity. Qed.
Definition root_layers:list(mlstring*N):=(strlit "mpt_from_witness",YS4)::trie_tops++trie_layers.
Lemma root_layers_covered:Y0V root_layers.
Proof. exact(YMY _ _ _ _ _ _ trie_env_covered witness_decl(YbrT)). Qed.
Definition paid_root_price:N:=17696353637293078558396552009632.
Lemma paid_root_checked:heap_root_calc table_limit set_price(over root_layers)YS4=Some paid_root_price /\dead_cost replay<=paid_root_price.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque heap_root_calc set_price over YS4 paid_root_price root_layers.
Theorem paid_root_phase:phase_ok StateRoot paid_root_price.
Proof.
refine(Yb9 _ _ _(YaI _ _ YbWQ(YaI _ _ root_layers_covered(YbrT)))).
intros input ctxt s0 k(Counts & Env & Bw)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)(proj2 paid_root_checked)).
- refine(heap_root_paid replay en table_limit set_price YS4(over root_layers)_(Counts en At _)_ _ _(proj1 paid_root_checked)en r t j(reached_root _ _)M E Good Work).
+ reflexivity.
+ lia.
+ intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+ intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
Qed.
End QdcM.

Module QbiV.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import words alignment.
Import QaO QpJ Qag5 Qc9 Qe0 Qk2 Qbb Qa9 Qcb QmG QaI Qb7 QhW Qar QaG QMQ Qc4 Qx1 Qco QfL Qav0.
Import Qblh QbFY QaYD Qch QNm Qaa Qab.
Import QkJ QQj.

Import panSem panProps.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).

 
Definition YhLj {F}(s:state 64 F)bs:=
(forall spec,List.In spec(block_rows++[YaC]) ->
exists tab,Yaj s bs(record_offset spec)tab /\YWW s tab(YFm(record_stride spec))) /\
exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab(YFm 24).
Lemma YdDb {F}(s:state 64 F)tab ks ns ord pos size stride cap:mapped s ->
YdP s tab ks ns ord pos size stride cap ->YWW s tab(YFm stride).
Proof. intros M Lay;pose proof(YbJc _ _ _ _ _ _ _ _ _ M Lay)as(_ & C);exists pos;split;[apply Lay|exact C]. Qed.
Theorem YcJf {F}(s:state 64 F)bo arr pl rows n bs cell:mapped s ->YbO s bo arr pl rows n bs cell ->YhLj s bs.
Proof.
intros M(_ & _ & (hp & log & buf & items & rq & _ & _ & _ & _ & _ & _ & Rows & (Items & _) & _) & (h & dir & parts & records & zones & kb & fl & Dir & _));split.
- intros spec In;destruct(Yz6 _ _ _ Rows spec In)as(x & Ix & Rx).
exists(Yv x);exact(Ybyf s hp bs spec x M Rx(YaO _ _ _(proj1(Items x Ix)))).
- destruct Dir as(_ & Name & _ & _ & Index & _);exists dir;split;[exact Name|].
destruct Index as[(ks & ns & ord & half & Lay & _)|((ks & ns & ord & half & pos & nx & _ & Ready & _) & _)].
+ exact(YdDb _ _ _ _ _ _ _ _ _ M Lay).
+ destruct Ready as((Lay & _) & _);exact(YdDb _ _ _ _ _ _ _ _ _ M Lay).
Qed.

Local Definition named(f:funname):=bool_decide(f=strlit "build_block_access_list_rlp").
Local Example list_origin:
forallb(YqF Qaig.Yb2K named)(functions guestAst)=true /\
forallb(Qax.YaE(YhI Qaig.Yb2K(fun _=>false))(fun _=>true))(functions guestAst)=true /\
Qaig.Yb2K listbody=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeFQ {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start listbody en ->
exists caller args ls rt,QJ.entry_call caller(strlit "build_block_access_list_rlp")args listbody ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct list_origin as(D & Parents & Mark).
destruct(Ygb Qaig.Yb2K(fun _=>false)named D Parents QG.entry_call start en listbody C eq_refl eq_refl At Mark)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & E)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;exists u,args,ls,sh;exact(conj Enter E).
Qed.
End QbiV.

Module QaFc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).

 
 
Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n /\w2n n<half.
Proof.
intros C G;apply Yv4 in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite YcaW in G by assumption;discriminate G].
rewrite Ya9F in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply YAx in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite Ya9F in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->0<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold YcQ,wrap in *;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold YcQ,wrap in *;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=2400*YjN+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->0<w2n e ->Yzk(Yjg(w2n e))*w2n k<=2320*YjN /\Yjg(w2n e)<=300+20*YjN.
Proof.
intros P Pos;apply Y70 in P;unfold Yzk,step_price,Yjg,Y3t,YjN in *.
split;[|lia];assert(w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
 
Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,
l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base /\
(w2n lo<=w2n i<=w2n mid /\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j /\inside dst(w2n k*w2n e)) /\a<=h+Yzk m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+Yzk m*l+step_price m*(k-l) ->l<=k ->b<=a+m+Y3t+90 ->b<=h+Yzk m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in *;lia. Qed.
Lemma turn_cost m h l a k:a<=h+Yzk m*l+step_price m*(k-l) ->l<=k ->a<=h+Yzk m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=Yzk m*(k-l))by(apply N.mul_le_mono_r;unfold Yzk;lia).
assert(Yzk m*k=Yzk m*l+Yzk m*(k-l))by(rewrite <-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+Yzk m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+Yzk m*k.
Proof.
intros A L B Hh;assert(Yzk m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold Yzk;lia).
assert(Yzk m*k=Yzk m*l+Yzk m*(k-l))by(rewrite <-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:0<w2n ?e |- _=>
let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];
try match goal with Pd:_<=_+Yzk _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in *;unfold far_price,YjN,Y3t in *;lia end.
Ltac far_placed:=match goal with |- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>
match goal with P:inside d(w2n k*w2n e),Pos:0<w2n e,In:copied _ _,Ek:w2n k+_=_+_ |- _=>
let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in *;lia));
try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;
exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,Y3t in *;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=
apply(YfE(far_state base m dst e L lo mid right h));
[first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in *;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in *;lia]]]]]
|repeat match goal with H:_<=_+Yzk m*_+step_price m*_ |- _=>clear H end;
let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in
intros ? ? ? (i & j & k & -> & ((? & ?) & (? & ?)) & (? & ?) & Co);unfold YFT;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->0<w2n e ->
goes Ycbh 40 Ycvh(YFT n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price /\l=YFT n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold YFT,Ycbh;cbv beta iota delta[Ycvh guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(YfE(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YFT n W src(ValWord dst) (ValWord e)kind /\w2n L<=w2n n /\inside dst(w2n L*w2n e) /\a<=20+Yzk(Yjg(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L & -> & Ln & InL & Co);unfold YFT;reduce.
split;[far_cost|split;intro G].
+ less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in *;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in *;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in *;lia)).
all:clamps.
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;
clear S1 S2;try clear S3;far_loop(YFT n W src(ValWord dst) (ValWord e)kind) (Yjg(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply Yeee in G2;destruct G2 as[G2 G3];rewrite Ya9F in G2,G3 by(unfold half in *;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with |- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
far_loop(YFT n W src(ValWord dst) (ValWord e)kind) (Yjg(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with |- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in *;lia]|unfold half in *;lia]end.
all:idtac "C".
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
far_loop(YFT n W src(ValWord dst) (ValWord e)kind) (Yjg(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with |- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in *;lia]|unfold half in *;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with |- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_ /\_=>exists r;split;[reflexivity|split;[assumption|]]end;
match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite <-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+ walk;first[far_cost|reflexivity].
Qed.
End QaFc.

Module QaRs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB QaFc QAL Qml QtR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Lemma YbKA(d k e:word 64):inside d(w2n k*w2n e) ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P In;destruct(N.eq_dec(w2n e)0)as[Z|Z];[left;rewrite Z;lia|].
destruct P as[Zk|[Lo Hi]].
- assert(Z0:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Z0;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Z0;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold YcQ,wrap in *;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold YcQ,wrap in *;lia]).
destruct In as[Q|[_ In]];[contradiction|];rewrite Ed in In;right;split;[exact Lo|lia].
Qed.
Lemma YcpM c:ordinaryDomain c ->inside c 8.
Proof. intro H;right;exact(Ya2V c H). Qed.
Lemma YchP(d c:word 64):inside d(w2n c*w2n(n2w 8:word 64)) ->w2n c<=rows_cap.
Proof. intro P;apply Y70 in P;change(w2n(n2w 8:word 64))with 8 in P;unfold YjN,rows_cap in *;lia. Qed.
Definition key_rows(v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word n)]=>few n|_=>False end.
Definition Y1j:N:=4000000000000.
Theorem YcTI F:spec_ok F(strlit "htab_keys") (priced(fun _=>Y1j) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_htab_keys));[tables;[exact(Y2G F)|exact(YaaL F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_htab_keys;walk;try solve[apply Hx;unfold Y1j;numbers;lia].
match goal with |- goes _ _(While _ _) (_::(_,panSem.Val(Word ?ord))::(_,panSem.Val(Word ?ks))::(_,panSem.Val(Word ?out))::(_,panSem.Val(Word ?n))::(_,panSem.Val(Word ?st))::_) ?w1 _ _ _ _ _=>
apply(YfE(fun l _ a=>exists c:word 64,l=[(strlit "i",ValWord c);(strlit "order",ValWord ord);(strlit "keys",ValWord ks);(strlit "out",ValWord out);(strlit "n",ValWord n);(strlit "stride",ValWord st);(strlit "t",ValWord t)] /\
(inside ord(w2n c*w2n(n2w 8:word 64)) /\inside out(w2n c*w2n st)) /\a<=200+(Yjg(w2n st)+60)*w2n c));
[eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[split;left;reflexivity|unfold after;lia]]|generalize ord ks out n st;clear w H H0 H1 H2 H3;clear dependent w1;intros od kb ou m sd]end.
intros l w2 a(c & -> & (Io & Iu) & Co).
assert(Rc:=YchP od c Io).
assert(Cu:(Yjg(w2n sd)+60)*w2n c<=360*w2n c+20*YjN).
{ apply Y70 in Iu;unfold Yjg;assert(N.min(w2n sd)YjN*w2n c<=w2n c*w2n sd)by nia;nia. }
assert(Cs:Yjg(w2n sd)<=300+20*YjN)by(unfold Yjg;lia).
unfold rows_cap,Y1j,YjN in *.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
- walk;try solve[apply Hx;unfold after;lia].
match goal with A:ordinaryDomain _,B:copied _ _ |- _=>assert(Io':=YbKA od c(n2w 8)Io(YcpM _ A));assert(Iu':=YbKA ou c sd Iu B)end.
assert(E:=add_one c ltac:(unfold wrap;lia)).
exists(c+n2w 1)%w;split;[reflexivity|rewrite E;split;[split;assumption|]].
rewrite N.mul_add_distr_l,N.mul_1_r;unfold after;lia.
- apply signed_false in G;[|unfold half;lia].
walk;first[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|unfold key_rows,few,rows_cap,half in *;lia]].
Qed.
End QaRs.

Module Qa4U.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QaH Qay Qdt QT QN.
Import Qiz Qsx Qi2 QoY.
Import Qa9a QbFC Qrp Qu6 QSI QbMW QbRL QbMX QayZ.
Import Qyy QDB QE5 QpT Qb6 Qb3 QL7 QaLB QMp QJ QxP QU QaP QbB2 Qb1K QaAZ QaRD Qib QdG Qdx QQ QbLQ QaFc QAL QaRs.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(YFT n(YW0 x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x<=64 ->0<w2n e ->
Qdx.YbV s(QaAZ.Yz5 QaAZ.YuA) (YIY far_price).
Proof.
intros M En Small Ex Pos r t k E Nt K.
set(R:=far_price).
set(inv:=fun(st:state 64 F)d=>mapped st /\exists y(a b:word 64),y<=64 /\env_is st(YFT n(YW0 y) (ValWord a) (ValWord b) (ValWord e)kind) /\d=65-y).
eapply N.le_trans with(m:=QaRD.row_cost QaAZ.YuA R(65-x));[|unfold YIY,QaRD.row_cost;nia].
eapply(YnI YI(fst QaAZ.YuA) (snd QaAZ.YuA)inv R);
[|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u(Map & y & a & b & Bound & Env & ->)G Nz Fuel Run Good.
destruct(YewR _ _ G)as[Dw Dn].
assert(Hw:=Ycl9 st _(strlit "width")_ Env eq_refl Dw);assert(Hn:=Ycl9 st _(strlit "n")_ Env eq_refl Dn).
destruct(N.eq_dec y 64)as[->|Ne].
{ change(YW0 64)with(n2w 0:word 64)in Hw.
exfalso;apply Good;exact(YdgH(dec_clock st)u n bit res Hw Hn G Nz Run). }
destruct(YaQ YI(snd QaAZ.YuA) (dec_clock st))as(h & Hh).
assert(Map':mapped(dec_clock st))by exact Map.
assert(W0:=YNF F(dec_clock st)).
pose proof(far_goes n(YW0 y) (ValWord a)b e kind {|wm:=memory(dec_clock st);wg:=FLOOKUP(globals(dec_clock st))|} Small(Yd5e y ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as <-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+ destruct Out as(l' & w' & _ & _ & Q);exact Q.
+ destruct Out as(w' & _ & Q);exact Q.
+ destruct Out as(l' & w' & _ & _ & Q & _);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' & w' & E' & _ & _ & ->).
exists(65-N.succ y);split;[lia|split;[exact(YP _ _ _ _ Run Map')|]].
exists(N.succ y),b,a;split;[lia|split;[rewrite <-YdHt;exact E'|reflexivity]].
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->0<w2n e ->
loop_price(fst QaAZ.YuA) (snd QaAZ.YuA)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(YIY far_price).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YFT n(YW0 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YFT;cbn[assoc].
destruct(YfA x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos).
Qed.

Definition far_sort:N:=YIY far_price+Yjg YjN+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>0<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Ygt 100);(strlit "alloc",Ygt 100);(strlit "heap_release",Ygt 100);(strlit "bal_sort_gt",Ygt Y3t);
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(YawN F)|exact(Y2G F)|exact(Yas7 F)| |exact(YaaL F)].
refine(YyI F(strlit "bal_sort_gt")_ _ _ _ _(Ye9p(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:=
[(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with |- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i & j & k & ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs /\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=YIY far_price)by(eexists;reflexivity);destruct Fs as(C & EC).
assert(Hc:forall c,Yjg c<=Yjg YjN)by(intro c;unfold Yjg;lia).
unfold far_sort in Hx,Hr;rewrite <-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YcZI C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+ rewrite EC;apply far_loop_price;assumption.
+ intros h Hk;apply Hx;unfold after in *;lia.
+ eexists _,_,_;reflexivity.
+ intros l w2 b(x & y & z & ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
* walk.
match goal with |- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L & ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
* walk;repeat match goal with H:_<=Yjg ?c |- _=>lazymatch c with YjN=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
- apply(YfE(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp /\a<=800)).
+ split;[reflexivity|unfold after;lia].
+ intros l w2 a(-> & Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
* exfalso;apply Yv4 in G;rewrite YcaW in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
* walk;repeat match goal with H:_<=Yjg ?c |- _=>lazymatch c with YjN=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
Qed.
Definition skeys_price:N:=Y1j+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(YcTI F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(0?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End Qa4U.

Module QaVK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition with_price(l:decname ->option N)f0 q:decname ->option N:=fun f=>if bool_decide(f=f0)then q else l f.
Definition body_of f:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma with_price_sound {F} l f0 q:@Ydk F l ->(forall n,q=Some n ->@Ycm F YI(body_of f0)n) ->@Ydk F(with_price l f0 q).
Proof.
intros E H f ps p sh n D;unfold with_price;destruct(bool_decide _)eqn:B;[|exact(E _ _ _ _ _ D)].
apply bool_decide_spec in B;subst f;intro Q;pose proof(H n Q)as R;unfold body_of in R;rewrite D in R;exact R.
Qed.
Lemma set_body:body_of(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Definition set_literal:N:=51638118288547.
Lemma set_literal_sound {F}:@Ycm F YI(Yh guestFn_htab_set)set_literal.
Proof. assert(E:YaV7=set_literal)by(vm_compute;reflexivity);rewrite <-E;exact Yb0Y. Qed.
Definition table_lookup:=with_price Ydek(strlit "htab_set") (Some set_literal).
Lemma table_lookup_sound {F}:@Ydk F table_lookup.
Proof. apply with_price_sound;[exact YfhG|intros n[= <-];rewrite set_body;exact set_literal_sound]. Qed.
Definition ensure_price:N:=56906520540301.
Lemma ensure_checked:Yl0 table_lookup 2(Yh guestFn_bal_ensure_account)=Some ensure_price.
Proof. vm_compute;reflexivity. Qed.
Definition ensure_lookup:=with_price table_lookup(strlit "bal_ensure_account") (Some ensure_price).
Lemma ensure_body:body_of(strlit "bal_ensure_account")=Yh guestFn_bal_ensure_account.
Proof. vm_compute;reflexivity. Qed.
Lemma ensure_lookup_sound {F}:@Ydk F ensure_lookup.
Proof. apply with_price_sound;[exact table_lookup_sound|intros n[= <-];rewrite ensure_body;exact(Yacr _ 2 table_lookup_sound _ _ ensure_checked)]. Qed.
Lemma counted_spec F f ps body sh k n:FLOOKUP Yi f=Some(ps,(body,sh)) ->Yl0 ensure_lookup 2 body=Some k ->k<=n ->spec_ok F f(Ygt n).
Proof.
intros D Q L;eapply YyI;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(Yacr _ 2 ensure_lookup_sound _ _ Q s r t j M E Nt W)L).
Qed.
Ltac counted b:=eapply(counted_spec _ _ _(Yh b));[found|found|vm_compute;discriminate].
Definition get_price:N:=2000000000000.
Theorem Yezq F:spec_ok F(strlit "htab_get") (Ygt get_price).
Proof. counted guestFn_htab_get. Qed.
Theorem YdzO F:spec_ok F(strlit "htab_has") (Ygt get_price).
Proof. counted guestFn_htab_has. Qed.


Theorem add_read_spec F:spec_ok F(strlit "add_storage_read") (Ygt 200000000000000).
Proof. counted guestFn_add_storage_read. Qed.
Theorem add_touched_spec F:spec_ok F(strlit "add_touched_account") (Ygt 100000000000000).
Proof. counted guestFn_add_touched_account. Qed.
End QaVK.

Module Qa6c.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=5000000000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=8000000000000000000000.
Definition account_cap:N:=account_base+2*account_rate*(YcQ+300).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcQ /\1<=w2n c /\w2n d+w2n c<=YcQ+50 /\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=4852995536578124.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_affine n:Yjg n<=300+20*n.
Proof. unfold Yjg;lia. Qed.
Lemma string_affine n:Yr3 n<=800+20*n.
Proof. unfold Yr3;lia. Qed.
Lemma string_cap n:Yr3 n<=800+20*31104957928.
Proof. unfold Yr3,YjN;lia. Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end)YNy);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YHE vs)v));
(strlit "rlp_put_u256",priced(fun _=>YaxB) (fun vs v=>written 1 41(YHE vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YGV 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YHE vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygt 100);(strlit "heap_release",Ygt 100);
(strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>Y1j) (fun _=>key_rows));
(strlit "htab_get",Ygt get_price);(strlit "htab_has",Ygt get_price);
(strlit "u256_from_be",priced YXE(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F:@specs_ok F encode_table.
Proof.
unfold encode_table;tables;[exact(YaGX F)|exact(YbYn F)|exact(YcwT F)|exact(Ybt3 F)|exact(Ybej F)|exact(YaaL F)
|exact(YawN F)|exact(Yas7 F)|exact(sorted_keys_spec F)|exact(YcTI F)|exact(Yezq F)|exact(YdzO F)|exact(YbZC F)|exact(sort_spec F)].
Qed.
 
Definition near(x:word 64):Prop:=w2n x<=YcQ+100.
Lemma small_add(x:word 64)k:w2n x<=YcQ+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y1m;unfold wrap,YcQ in *;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=YcQ+1000 ->w2n y<=YcQ+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,YcQ in *;lia. Qed.
 
Lemma close_list(b c h:word 64):w2n b<YcQ ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=YcQ+1000 ->
let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->
w2n l=w2n c-w2n b-9 /\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=YcQ+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold YcQ in *;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold YcQ in *;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold YcQ in *;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite <-Es;apply sum_value;rewrite Es;unfold wrap,YcQ in *;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
| H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->)
| H:key_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
| H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with |- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=4856995536578224.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
| H:written _ _ _ ?v |- _=>is_var v;unfold written,YHE in H;destruct H as(? & _)
| H:written _ _ _ _ |- _=>unfold written,YHE,YGV,panSem.ValWord in H;destruct H as(? & ? & ?)
| H:YGV _ _ _ |- _=>unfold YGV,panSem.ValWord in H;destruct H as(? & ?)
| H:YNy _ _ |- _=>unfold YNy in H;destruct H as(? & ? & ? & ? & ?)
| H:_<=Yr3 ?x |- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H
| H:_<=Yjg ?x |- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in *;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YaxB,get_price,Y1j,far_sort_cost,YcQ in *.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:Yr3(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YXE[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold YcQ in *;lia)
| |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold YcQ in *;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w |- _=>
let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold YcQ in *;lia)In)as(L1 & L2 & L3);
try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
| H:w2n(?x+n2w ?k)%w<_ |- _=>rewrite(small_add x k)in H by(sums;unfold YcQ in *;lia)
| H:w2n(?x+?y)%w<_ |- _=>rewrite(cursor_add x y)in H by(sums;unfold YcQ in *;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=YcQ+_ |- _=>match A with
| context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold YcQ in *;lia)
| context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold YcQ in *;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_ |- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=YcQ+9 |- _=>generalize dependent x;intros end;try payload.
End Qa6c.

Module Qa7K.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition YaKz(t o:word 64) (w:world):Prop:=w2n(YgV w(t+n2w 24)%w)<=w2n o \/ordinaryDomain(YgV w(t+n2w 48)+o*n2w 8)%w.
Definition item_result(v:panSem.v 64):Prop:=exists a b c:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b);panSem.Val(Word c)].
Definition Ybgm:spec:=fun vs w kx kr=>(forall k,k<=100 ->kx k) /\forall v k,k<=100 ->item_result v ->(match vs with[panSem.Val(Word t);panSem.Val(Word o)]=>YaKz t o w|_=>True end) ->kr v w k.
Theorem item_ok F:spec_ok F(strlit "htab_item")Ybgm.
Proof.
eapply(body_ok F[]20 _ _ _(Yh guestFn_htab_item));[exact specs_nil|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|[[o]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_htab_item;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|eexists _,_,_;reflexivity|].
- left;match goal with H:_<>_ |- _=>apply Yv4 in H;cbn[word_cmp]in H;rewrite YqS in H end.
destruct(N.ltb_spec(w2n o) (w2n(YgV w(t+n2w 24)%w)));[discriminate|assumption].
- right;assumption.
Qed.
 
Definition laid(d:word 64) (k:N):Prop:=k=0 \/YRR<=w2n d /\w2n d+24*(k-1)+8<=YcQ.
Lemma YdCF(d c:word 64):laid d(w2n c) ->w2n c<1000000000000 ->ordinaryDomain(d+c*n2w 24)%w ->laid d(w2n c+1).
Proof.
intros L Small A;apply Ya2V in A.
assert(Ec:w2n(c*n2w 24)%w=w2n c*24)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 24:word 64))with 24;apply N.mod_small;change(dimword 64)with wrap;unfold wrap;lia).
right;destruct L as[Z|[Lo Hi]].
- assert(E0:(c*n2w 24)%w=n2w 0)by(apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0)in A;rewrite Z;lia.
- assert(Es:w2n(d+c*n2w 24)%w=w2n d+w2n c*24)by(rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,YcQ in *;lia]).
rewrite Es in A;lia.
Qed.
Lemma YdCE d k:laid d k ->k<=rows_cap.
Proof. unfold laid,YRR,YcQ,rows_cap;lia. Qed.
End Qa7K.

Module Qbhd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out(YHE vs)v k ->kr v w' k.
Definition read_cost:N:=200000000000000.
Definition touch_cost:N:=100000000000000.
Definition list_table:specs:=[
(strlit "htab_item",Ybgm);(strlit "add_storage_read",Ygt read_cost);(strlit "add_touched_account",Ygt touch_cost);(strlit "alloc",Ygt 100);
(strlit "htab_keys",priced(fun _=>Y1j) (fun _=>key_rows));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr);
(strlit "htab_get",Ygt get_price);(strlit "bal_encode_account",account_spec);
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YGV 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YHE vs)v))].
Definition list_loop k:=loop_at k(Yh guestFn_build_block_access_list_rlp).
Ltac show_list:=cbv beta iota zeta delta[list_loop inner loop_at whiles List.app List.nth guestFn_build_block_access_list_rlp Yh panLang.body].
Ltac titem:=match goal with H:item_result ?v |- _=>is_var v;destruct H as(? & ? & ? & ->)end.
Ltac third:=match goal with |- context[EL 2(?x::?y::?z::?l)]=>change(EL 2(x::y::z::l))with z;cbv beta iota end.
Ltac lwalk:=repeat first[third|match goal with |- Ybgm _ _ _ _=>unfold Ybgm;cbv beta iota | |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Lemma YahY(c:word 64):w2n c<half ->w2n(c+n2w 1)%w=w2n c+1.
Proof. intro H;apply add_one;unfold half,wrap in *;lia. Qed.
Definition scan_rate:N:=300000000000000.
 




Definition YvV(addrs tmp ar i cap sr:panSem.v 64):env:=[(strlit "addrs",addrs);(strlit "tmp",tmp);(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)].
 
Theorem Yle0 n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs)w k) ->
goes list_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YvV va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs /\
inside(YgV w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> & j & total' & -> & In & Co);unfold list_table,YvV;reduce.
pose proof(YchP _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ei:=YahY j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:YaKz _ _ _ |- _=>destruct R as[R|R];[exfalso;lia|apply YcpM in R;pose proof(YbKA _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Lemma YduW(d x y:word 64):(d+(x+y))%w=((d+y)+x)%w.
Proof. rewrite(proj1 WORD_ADD_COMM x y)||rewrite(WORD_ADD_COMM x y);rewrite ?WORD_ADD_ASSOC;reflexivity. Qed.
Theorem Yh5I n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs)w' k) ->w2n j0=0 ->
goes list_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YvV va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs /\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j & total' & -> & In & Co);unfold list_table,YvV;reduce.
pose proof(YdCE _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ei:=YahY j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w |- _=>rewrite YduW in R;pose proof(YdCF _ _ In ltac:(unfold rows_cap in *;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
End Qbhd.

Module Qczb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=YcQ+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(YcQ+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=YcQ+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=YcQ+100 /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold YcQ in *;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0(j & cs & w1 & -> & Fc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,YcQ in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qczb.

Module QcPM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qczb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(0?=40)=Lt)end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+4860000000000000)_ _ _ _ _).
* sums;unfold YcQ in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcQ+41)by(sums;unfold YcQ in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcPM.

Module QdcN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qczb QcPM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:few cnt ->a<=h ->
(forall k,k<=h+read_rate*(rows_cap+1) ->kx k) ->
(forall i kept w' k,w2n kept<=rows_cap ->k<=h+10+read_rate*rows_cap ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp /\w2n kept<=w2n i<=rows_cap /\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold rows_cap;split;lia].
- intros l0 w2 a0(i & kept & -> & (Ki & Ic) & Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,rows_cap in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold rows_cap,half in *;lia].
assert(Ci:w2n i+1<=rows_cap)by(destruct Few;[lia|unfold half in *;lia]).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,get_price,rows_cap in *;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,rows_cap in *;lia));assert(Ek:=add_one kept ltac:(unfold wrap,rows_cap in *;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,get_price in *;split;lia].
+ apply Hn;[lia|unfold after,read_rate,rows_cap in *;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold YcQ in *;lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdcN.

Module QdRk.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qczb QcPM QdcN.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in *;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<YcQ ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=YcQ+9 ->
inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->
w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=YcQ+9.
Proof.
intros -> D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold YcQ in *;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold YcQ in *;lia)In)as(El & Et & Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold YcQ in *;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E & T);apply Hr;unfold account_out;rewrite E in *.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<YcQ,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9 |- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YbII p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->Qi2.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YbII];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_ |- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64 |- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcQ+9 |- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=YcQ+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with |- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with
| Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end
| Seq _ q=>after_loops n q | Dec _ _ _ q=>after_loops n q | DecCall _ _ _ _ q=>after_loops n q | _=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->w2n p+9<=w2n q<=YcQ+50 ->
a<=7776600000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcQ+9 |- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in * end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->w2n p+9<=w2n q<=YcQ+50 ->
a<=7776310000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
stage 7776400000000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7776500000000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7776600000000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdRk.

Module Qb6y.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qczb QcPM QdcN.
Import QdRk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->
a<=7776300000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in *.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in *.
match goal with P:YNy _ _ |- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<YcQ /\w2n st9+1<=w2n p<=YcQ+31)by
(plain;split;[assumption|rewrite cursor_add by(unfold YcQ in *;lia);lia]);
assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt & Pt)Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:key_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:few y)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,rows_cap in *;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7776300000000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,rows_cap in *;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End Qb6y.

Module Qa7L.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd.
Import QaVI Qb6y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.

Definition YCW:N:=6000000000000.
Theorem Yldi n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:few y ->a<=h ->
(forall k,k<=h+YCW*(rows_cap+1) ->kx k) ->
(forall i total' w' k,k<=h+10+YCW*rows_cap ->kn((strlit "total",ValWord total')::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes list_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs /\w2n i<=rows_cap /\a0<=h+YCW*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold rows_cap;split;lia].
- intros l0 w2 a0(i & total' & -> & Ir & Co);unfold list_table,YvV;reduce.
split;[apply Hx;unfold after,YCW,rows_cap in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QaFc.signed_true i _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=rows_cap)by(destruct Few;[lia|unfold half in *;lia]).
assert(Ei:=YahY i ltac:(unfold rows_cap,half in *;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yle0 with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,YCW,rows_cap,get_price in *;lia|]end.
intros j t2 k9 Ck;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yh5I with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,YCW,rows_cap,get_price in *;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,rows_cap,get_price in *;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,YCW,get_price,rows_cap in *;split;lia].
+ apply Hn;unfold after,YCW,rows_cap in *;lia.
Qed.
Definition account_turn:N:=8000000010000000000000.
Definition YbF8:N:=account_turn*rows_cap+account_rate*(YcQ+100)+2*account_cap.
Definition YafP(p buf total:word 64) (addrs vt vr vi vc vs:panSem.v 64):env:=(strlit "p",ValWord p)::(strlit "buf",ValWord buf)::(strlit "total",ValWord total)::YvV addrs vt vr vi vc vs.
Theorem YiAZ n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:few y ->a<=h ->
(forall k,k<=h+YbF8 ->kx k) ->
(forall i p w' k,k<=h+YbF8 ->kn(YafP p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes list_table(Nat.add 60 n) (list_loop 3) (YafP p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i p:word 64,l0=YafP p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs /\w2n i<=rows_cap /\
(p=p0 \/w2n p0<=w2n p<=YcQ+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold rows_cap;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i & p & -> & Ir & Pp & Co);unfold list_table,YafP,YvV;reduce.
assert(Gap:w2n p-w2n p0<=YcQ+50)by(destruct Pp as[->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*rows_cap)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,YbF8,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QaFc.signed_true i _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=rows_cap)by(destruct Few;[lia|unfold half in *;lia]).
assert(Ei:=YahY i ltac:(unfold rows_cap,half in *;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _ |- _=>unfold account_out,YHE in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,YbF8,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcQ in *;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,YbF8,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcQ in *;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcQ in *;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcQ in *;destruct Pp as[->|?];lia.
+ apply Hn;unfold after,YbF8,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia.
Qed.
Definition Yd1A:N:=32000000000000000000000000000000.
Ltac small_sums:=unfold YbF8,after,far_sort_cost,YCW,rows_cap,get_price,Y1j,YbF8,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia.
Definition YPs:prog 64:=match Yh guestFn_build_block_access_list_rlp with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _ t)))))))=>t|_=>panLang.Skip end.
Theorem YlvY ar i cap sr w(kx:N ->Prop):(forall k,k<=Yd1A ->kx k) ->
goes list_table 150 YPs[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intro Hx;unfold Yd1A in Hx;unfold list_table;rewrite far_sort_literal.
cbv beta iota zeta delta[YPs guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
all:try needs.
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Yldi with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;small_sums|]end.
intros iA tA wA kA CA;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply YiAZ with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;small_sums|]end.
intros iB pB wB kB CB;unfold YafP,YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
Qed.
Theorem account_ok F:spec_ok F(strlit "bal_encode_account")account_spec.
Proof.
eapply(body_ok F encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[exact(encode_table_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
Theorem list_table_ok F:@Qi2.specs_ok F list_table.
Proof.
unfold list_table;tables.
- exact(item_ok F).
- exact(add_read_spec F).
- exact(add_touched_spec F).
- exact(Y2G F).
- exact(YcTI F).
- exact(sort_spec F).
- exact(Yezq F).
- exact(account_ok F).
- exact(Ybt3 F).
- exact(Ybej F).
Qed.
Theorem YlvQ F:@Ycm F YI YPs Yd1A.
Proof.
refine(YaeZ list_table 150 _[strlit "ar";strlit "i";strlit "cap";strlit "sr"]_(list_table_ok F)_).
intros[|ar[|i[|cap[|sr[|? ?]]]]]w kx L Hx;try discriminate L;exact(YlvY ar i cap sr w kx Hx).
Qed.
End Qa7L.

Module Qbfi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.


Import QbBk QaRq QbEC QKS Qah QJ Qbbj.



Import Qyy QDB QE5 QaLB QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd Qa7L.
Import Qag5 Qu6 Qrp Qb3 Qay QaH QdG.

Local Opaque source_work.
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Lemma Ydcs:access_tail=YPs.
Proof. reflexivity. Qed.
 
Definition scan_limit:N:=3932157.
Definition scan_cost:N:=10+scan_rate*(scan_limit+1).
Theorem short_scan n p src name(cap tab:word 64)w(kx:N ->Prop)kn:w2n cap<=scan_limit ->
(forall k,k<=scan_cost ->kx k) ->(forall l w' k,k<=scan_cost ->kn l w' k) ->
(p=list_loop 0 /\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1 /\src=strlit "ar" /\name=strlit "s2") ->
goes list_table(Nat.add 20 n)p[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)]w 0 kx(fun _ _=>kx)kn(fun _ _=>kx).
Proof.
intros Small Hx Hn[(-> & -> & ->)|(-> & -> & ->)];show_list;cbn[Nat.add].
1:apply(YfE(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap /\a0<=scan_rate*w2n i)).
3:apply(YfE(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap /\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;lia].
all:intros l0 w2 a0(i & -> & Ih & Co);unfold list_table;reduce;unfold scan_cost,scan_limit in *.
all:split;[apply Hx;unfold after,scan_rate in *;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in *;lia.
all:destruct(QaFc.signed_true i _ ltac:(unfold half;lia)G)as[G1 G2];assert(Ei:=YahY i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in *;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in *;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F)cap tab src:Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s src tab ->
Qi2.env_is s[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold Ya in *.
destruct(YfA x(strlit "i"))as[->|_];[congruence|destruct(YfA x(strlit "cap"))as[->|_];[congruence|destruct(YfA x src)as[->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "sr")tab ->
w2n cap<=scan_limit ->YbV s read_loop scan_cost.
Proof.
intros M I C T L;change read_loop with(list_loop 0).
refine(QoY.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_introl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "ar")tab ->
w2n cap<=scan_limit ->YbV s touched_loop scan_cost.
Proof.
intros M I C T L;change touched_loop with(list_loop 1).
refine(QoY.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s2")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_intror(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma Y7z {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->YbV(set_var k v s)q n) ->YbV s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Yqr k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma Ybbv {F} k e(s:state 64 F):YbV s(Assign Local k e) (YI(Assign Local k e)).
Proof. intros r t j _ _ W;rewrite Ybn in W;cbn[work_layer]in W;change(Some(YI(Assign Local k e)+0)=Some j)in W;injection W as <-;lia. Qed.
Lemma Ydfm {F}(s:state 64 F)p a b:YbV s p a ->a=b ->YbV s p b.
Proof. intros H <-;exact H. Qed.
Local Definition sourceBase:N:=2701131776.
Definition Yk23:N:=2*scan_cost+Yd1A+28.
Theorem list_work {F}(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrc X en hp acc rows R out Q ->YCv X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yv r8) ->Yj en bs 24=Word(Yv r24) ->
Yay en hp r8 ->Yay en hp r24 ->Yas r8=20 ->Yas r24=52 ->
(forall b n,YV r8 b n ->X b n /\Y b n) ->(forall b n,YV r24 b n ->X b n /\Y b n) ->
Yj en(Yv r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yv r24)24=Word c24 ->w2n c24<=scan_limit ->
YbV en listbody Yk23.
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaGL.Ybm0 in *;unfold QaGL.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Ydfm.
apply Y7z;intros sr E1.
pose proof(QaGL.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yv r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaGL.one_shape _ _ _ E1)))as At1.
apply Y7z;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaGL.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yv r24)24)=ValWord c24);refine(YaWN _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y7z;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as <-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YY9 X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yv r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Ys3;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YbDK X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaGL.YbPv in *;apply Y7z;intros ar E5.
pose proof(QaGL.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yv r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaGL.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yv r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yv r8)88)by(unfold YV,YJE,Ytq;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx & _).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YY9 X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yv r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yv r8)24=Word c8)by exact Head.
clearbody s5;apply Ys3;[apply Ybbv|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Ys3;[apply Ybbv|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YIl _ _ _ _ A6)as(c6 & E6 & ->);destruct(YIl _ _ _ _ A7)as(c7 & E7 & ->).
pose proof(YaWN _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as <-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YY9 X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yv r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Ys3;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YbDL X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ydcs;intros r t k;exact(YlvQ F s8 r t k(proj1 Cat8)).
vm_compute;reflexivity.
Qed.
End Qbfi.

Module QdcO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.


Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbV:=(Qdx.YbV).
 




Definition Yk28:N:=32000000002359294800000000000048.
End QdcO.

Module Qbx5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 Qb6 Qb3 Qml QpT QaLB QAL Qa4U QaFc QaRs QaVK Qa6c Qa7K Qbhd QaVI.
Import Qbda QJ Qei QJ9.

Import QjV Qgi Qgl QmQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
 
Definition quiet(n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v k,k<=n ->kr v w k.
Lemma YlaN(ps:list(mlstring*shape)) (vs:list(panSem.v 64)):List.map snd ps=List.map(shape_of(a:=64))vs ->LIST_REL(fun p v=>snd p=shape_of v)ps vs.
Proof. revert vs;induction ps as[|p ps IH];intros[|v vs]E;try discriminate E;[constructor|injection E as E1 E2;constructor;[exact E1|exact(IH vs E2)]]. Qed.
Lemma quiet_ok F d f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->ALL_DISTINCT(MAP fst ps)=true ->@Ycm F YI body n ->returning_frame_reader d f=true ->spec_ok F f(quiet n).
Proof.
intros D Nd B R ps' body' sh' D' s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K;rewrite D in D';injection D' as <- <- <-.
pose proof(B s r t k M E Nt K)as Le;destruct r as[[]|];try exact(Hx k Le).
exists w;split;[|exact(Hr _ _ Le)].
assert(Lk:lookup_code Yi f vs=Some(body,(FEMPTY |++ ZIP(map fst ps,vs),sh))).
{ unfold lookup_code;rewrite D,Nd;cbn[andb];match goal with |- context[bool_decide ?P]=>rewrite(proj2(bool_decide_spec P) (YlaN ps vs Sh))end;reflexivity. }
pose proof(Yczv body s(fun u=>memory u=memory s /\globals u=globals s)d(proj1 M)f vs body _ sh R Lk)as Q.
destruct(Q s t _(reached_root body s)E(conj eq_refl eq_refl))as[Qm Qg].
destruct W as[Wm Wg];split;[exact(eq_trans Qm Wm)|intro x;etransitivity;[exact(f_equal(fun g=>FLOOKUP g x)Qg)|exact(Wg x)]].
Qed.
Definition Yaro:N:=1255862677188.
Definition YbqJ:N:=2303.
Definition check_table:specs:=[(strlit "htab_item",Ybgm);(strlit "htab_has",quiet Yaro);(strlit "udiv",Ygt YbqJ)].
Lemma price_in f n:sharp_listed sharp_rows f=Some n ->List.In(f,n)sharp_rows.
Proof. exact(Ye7B sharp_rows f n). Qed.
Lemma check_table_ok F:@Qi2.specs_ok F check_table.
Proof.
unfold check_table;tables.
- exact(item_ok F).
- assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_has")=Some(ps,(Yh guestFn_htab_has,sh)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps & sh & D);refine(quiet_ok F 8 _ _ _ _ _ D _ _ _);[pose proof D as D2;vm_compute in D2;injection D2 as <- _;reflexivity| |vm_compute;reflexivity].
exact(QLz.Yc9v F _ _(price_in(strlit "htab_has")Yaro ltac:(vm_compute;reflexivity))_ _ _ D).
- assert(D:exists ps sh,FLOOKUP Yi(strlit "udiv")=Some(ps,(Yh guestFn_udiv,sh)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps & sh & D);refine(YyI F _ _ _ _ _ D _).
exact(QLz.Yc9v F _ _(price_in(strlit "udiv")YbqJ ltac:(vm_compute;reflexivity))_ _ _ D).
Qed.
 
Definition rowed(d:word 64) (k:N):Prop:=k=0 \/YRR<=w2n d /\w2n d+8*(k-1)+8<=YcQ.
Lemma rowed_step(d c:word 64):rowed d(w2n c) ->w2n c<1000000000000 ->ordinaryDomain(d+c*n2w 8)%w ->rowed d(w2n c+1).
Proof.
intros L Small A;apply Ya2V in A.
assert(Ec:w2n(c*n2w 8)%w=w2n c*8)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;apply N.mod_small;change(dimword 64)with wrap;unfold wrap;lia).
right;destruct L as[Z|[Lo Hi]].
- assert(E0:(c*n2w 8)%w=n2w 0)by(apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0)in A;rewrite Z;lia.
- assert(Es:w2n(d+c*n2w 8)%w=w2n d+w2n c*8)by(rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,YcQ in *;lia]).
rewrite Es in A;lia.
Qed.
Lemma rowed_cap d k:rowed d k ->k<=rows_cap.
Proof. unfold rowed,YRR,YcQ,rows_cap;lia. Qed.
 
Definition short(lim:N) (n:word 64):Prop:=lim=rows_cap \/w2n n<=lim.
Lemma round_step w t(i:word 64)lim:lim<=rows_cap ->rowed(YgV w(t+n2w 48)%w) (w2n i) ->w2n i<=lim ->short lim(YgV w(t+n2w 24)%w) ->
w2n i<w2n(YgV w(t+n2w 24)%w) ->YaKz t i w ->rowed(YgV w(t+n2w 48)%w) (w2n(i+n2w 1)%w) /\w2n(i+n2w 1)%w<=lim /\w2n(i+n2w 1)%w=w2n i+1.
Proof.
intros Cap L Le Sh G[Bad|A];[lia|].
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YahY;unfold rows_cap,half in *;lia).
pose proof(rowed_step _ i L ltac:(unfold rows_cap in *;lia)A)as N1;rewrite Ei;split;[exact N1|split;[|reflexivity]].
destruct Sh as[->|Sh];[exact(rowed_cap _ _ N1)|lia].
Qed.
Ltac cwalk:=repeat first[match goal with |- quiet _ _ _ _ _=>unfold quiet;cbv beta iota end|progress lwalk].
Definition check_round:N:=1255862680000.
Definition check_loop k:=loop_at k(Yh guestFn_validate_block_access_list_gas_limit).
Ltac show_check:=cbv beta iota zeta delta[check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit Yh panLang.body].
Definition slot_env(j rcap sr sc ad s i cap items g:panSem.v 64):env:=[(strlit "j",j);(strlit "rcap",rcap);(strlit "sr",sr);(strlit "sc",sc);(strlit "ad",ad);(strlit "s",s);(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Theorem slots_check n lim(sr:word 64)sc ad s i cap(it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->short lim(YgV w(sr+n2w 24)%w) ->a<=h ->
(forall k,k<=h+10+check_round*(lim+1) ->kx k) ->
(forall(j it':word 64)k,k<=h+10+check_round*(lim+1) ->kn(slot_env(ValWord j) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it')g)w k) ->
goes check_table(Nat.add 20 n) (inner 0(check_loop 0)) (slot_env(ValWord(n2w 0)) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap Sh Ha Hx Hn;show_check;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists j it':word 64,l0=slot_env(ValWord j) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it')g /\
rowed(YgV w(sr+n2w 48)%w) (w2n j) /\w2n j<=lim /\a0<=h+check_round*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> & j & it' & -> & Ro & Lj & Co);unfold slot_env,check_table;reduce.
split;[apply Hx;unfold after,check_round in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
cwalk;try solve[apply Hx;unfold after,check_round,Yaro in *;lia].
all:try reflexivity.
all:match goal with R:YaKz _ _ _ |- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R)as(N1 & N2 & N3)end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,check_round,Yaro in *;lia]]].
+ apply Hn;unfold after,check_round in *;lia.
Qed.

 
Definition account_check(sub:N):N:=200+check_round*(sub+1).
Definition accounts_env(i cap items g:panSem.v 64):env:=[(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Definition reads_short(w:world) (sub:N):Prop:=forall sr,short sub(YgV w(sr+n2w 24)%w).
Theorem accounts_check n lim sub(t:word 64) (it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w(strlit "bal_accounts")=Some(ValWord t) ->
short lim(YgV w(t+n2w 24)%w) ->reads_short w sub ->a<=h ->
(forall k,k<=h+10+account_check sub*(lim+1) ->kx k) ->
(forall(i it':word 64)k,k<=h+10+account_check sub*(lim+1) ->kn(accounts_env(ValWord i) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it')g)w k) ->
goes check_table(Nat.add 60 n) (check_loop 0) (accounts_env(ValWord(n2w 0)) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;show_check;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists i it':word 64,l0=accounts_env(ValWord i) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it')g /\
rowed(YgV w(t+n2w 48)%w) (w2n i) /\w2n i<=lim /\a0<=h+account_check sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> & i & it' & -> & Ro & Li & Co);unfold accounts_env,check_table;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:account_check sub*(lim+1)=account_check sub*lim+account_check sub)by lia.
assert(Mono:account_check sub*w2n i<=account_check sub*lim)by(apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in *;lia|split;intro G].
+ destruct(QaFc.signed_true i _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Mono1:account_check sub*(w2n i+1)<=account_check sub*lim+account_check sub)by lia.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v |- _=>is_var v;injection E as <-;unfold panSem.ValWord in *;cbv beta iota in * end.
all:match goal with R:YaKz _ _ _ |- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R)as(N1 & N2 & N3)end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slots_check with(lim:=sub) (h:=a1);[exact CapS|apply ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,account_check in *;lia|]end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
+ apply Hn;unfold after in *;lia.
Qed.
 
Definition check_cap(lim sub:N):N:=5000+account_check sub*(lim+1).
Definition count_short(w:world) (lim:N):Prop:=forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->short lim(YgV w(t+n2w 24)%w).
Theorem check_goes lim sub g w(kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->reads_short w sub ->(forall k,k<=check_cap lim sub ->kx k) ->
goes check_table 100(Yh guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
cwalk.
all:try solve[apply Hx;unfold after,check_cap in *;lia].
match goal with E:wg w _=Some(panSem.Val(Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>
eapply accounts_check with(lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,check_cap in *;lia|]end.
intros i it2 k2 Hk2;unfold accounts_env,check_table;reduce.
cwalk.
all:solve[apply Hx;unfold after,check_cap,YbqJ in *;lia].
Qed.
Definition YfB3:N:=18985472829246869253435455473400.
Lemma Yehy:check_cap rows_cap rows_cap=YfB3.
Proof. vm_compute;reflexivity. Qed.
End Qbx5.

Module QaT9.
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

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Section Paid.
Context {F:Type}(C:N).
Lemma at_dec(s:state 64 F)key sh e q n:mapped s ->
(forall v,eval s e=Some v ->sh=shape_of v ->Yga C(set_var key v s)q n) ->Yga C s(Dec key sh e q)(YI(Dec key sh e q)+n).
Proof.
intros M Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma at_seq(s:state 64 F)p q a b:Yga C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->Yga C u q b) ->Yga C s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X & Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma Yacf(s:state 64 F)p a b:Yga C s p a ->a<=b ->Yga C s p b.
Proof. intros P L r t k E Nt W;destruct(P r t k E Nt W)as(X & Y);split;[lia|exact Y]. Qed.
Definition leaf(p:prog 64):bool:=match p with Assign Local _ _|panLang.Return _|panLang.Skip=>true|_=>false end.
Lemma leaf_paid root(start:state 64 F)p:leaf p=true ->Ych C root start p(YI p).
Proof.
intro L;apply YFS;[destruct p;try discriminate L;[reflexivity|destruct v;[reflexivity|discriminate L]|reflexivity]|].
intros s r t k _ _ _ _ W;rewrite Ybn in W;destruct p;try discriminate L;cbn[work_layer]in W;injection W as <-;lia.
Qed.
Lemma YbtP(s:state 64 F)p:leaf p=true ->mapped s ->has_heap s ->Yga C s p(YI p).
Proof. intros L M H;exact(leaf_paid p s p L s(reached_root p s)M H). Qed.
 
Lemma count_rounds root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->
Ych C root start body price ->reached root start(While(YalA i upper)body)s ->mapped s ->has_heap s ->
Ya s i(n2w 0) ->Ya s upper bound ->
Yga C s(While(YalA i upper)body)(YI(While(YalA i upper)body)+(YI(While(YalA i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i v /\Ya st upper bound /\n=YfG bound-YfG v).
eapply Yacf;[|apply N.add_le_mono_l,N.mul_le_mono_l,(YbQa bound)].
refine(paid_rounds C root start(YalA i upper)body inv price Pay _ _ s Re M H(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl)))).
intros st n v r u Here Map(idx & Idx & Held0 & ->)Test NZ Fuel Run OK.
pose proof(Yfdn _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(YhS _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(YhS _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YfG(idx+n2w 1)%w=YfG idx+1).
{ apply(YTR _ 1(YfG bound));[exact Lt|].
assert(YfG bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(YfG bound-YfG(idx+n2w 1)%w);split;[rewrite Step;lia|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))].
Qed.
 
Definition YaOI e c:N:=YI YgD+(YI(Dec(strlit "j")One(panLang.Const(n2w 0))YatY)+
(YI YatY+(YI YatY+e)*c)).
Lemma YjeQ root(start s:state 64 F)e tab c:Ych C root start Yi1 e ->reached root start YgD s ->mapped s ->has_heap s ->
Ya s(strlit "inner")tab ->Yaj s tab 24 c ->Yga C s YgD(YaOI e(w2n c)).
Proof.
intros Pay Re M H Tab Cell;unfold YaOI;rewrite storage_scan_shape in Re|-*.
apply at_dec;[exact M|];intros v V Sv;pose proof(YYq _ _ _ _ _ Tab Cell V)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Sv))as R1.
apply at_dec;[exact M|];intros z Z Sz.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Z Sz))as R2.
cbn[eval]in Z;injection Z as <-.
refine(count_rounds root start _(strlit "j")(strlit "icap")Yi1 e c(f_equal(fun x=>fst(fst x))storage_scan_checks)(f_equal(fun x=>snd(fst x))storage_scan_checks)Pay R2 M H _ _).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
Qed.
 
Definition item_price:N:=Eval vm_compute in match YaZ YbKa(strlit "htab_item")with Some n=>n|None=>0 end.
Lemma Yjjk:YaZ YbKa(strlit "htab_item")=Some item_price.
Proof. vm_compute;reflexivity. Qed.
Definition Yjjl(d:option(list(varname*shape)*(prog 64*shape))):bool:=match d with Some(_,(b,_))=>floor_ok b|None=>false end.
Lemma Yjjm:Yjjl(FLOOKUP Yi(strlit "htab_item"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygdn root(start:state 64 F):forall ps body rt,FLOOKUP Yi(strlit "htab_item")=Some(ps,(body,rt)) ->Ych C root start body item_price.
Proof.
intros ps body rt D;pose proof Yjjm as Ok;rewrite D in Ok;cbn in Ok.
apply YFS;[exact Ok|apply Yfu;exact(YeJc _ _ _ _ _ D Yjjk)].
Qed.
End Paid.
End QaT9.

Module QbkC.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.









Import QVY.






Import Qig Qah.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.







Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.

Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.

Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Import QbdJ QJ4 QXs QKY QLL QaR Qajl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QtB QrX Qvu QpJ QhO QcnE.
 
Theorem YhQQ packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar sys ->reached Yar sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard Ydw,first_head)=(None,z) ->lower<=clock z ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbO sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
YbvE packet sys out en b bs pl rows n bo arr) ->
YdZ start en bs arr ->
reached YbG b YbX z ->
exists tx msg fence first h0 outer sources,Yia z tx h0 outer sources /\
(exists owns,YZ z bs tx msg fence first owns /\forall p k,Ydu sources p k ->owns p k) /\
forall inner,reached YbX z YgD inner ->lower<=clock inner ->
(exists X,YhU inner h0 sources X) /\Ykj z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YF)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YR1 start en(proj1 M)R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(YaA0 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbR b hp ws item)by(change(YbR(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaH _ _ _ _ ToEn);pose proof(YaH _ _ _ _ Build);pose proof(YaH _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(YaEL start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key Yayu ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YVd _ _ _ Code Route key J).
exact(YVd _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(YaC8 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)
as(KeyDir & DirFrame).
destruct(YaLC start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)Ybz=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)Ybz=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YaKI sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YS c l p k)by(intros c l[]).
pose proof(YaRe sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yah bs tx)by(unfold Yah;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:Yq5 tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(YakM tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)
RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YS bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YS;lia. }
unfold YS in Gap;lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YaKJ sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite <-Frame;exact Htop. }
destruct(YatC sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(Yack sys b
(YBD sys en b AcOrigin(YFa en b Frame))Origin Pair0)as Pair.
destruct(YaDY sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->YdE b dir(Yin c l))by(intros c l[]).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YS p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YF)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaA en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(Yqb en b w0 i0 Live(f_equal(@Yx _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:YaA b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YatH sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgB pl bo a ->Yfx region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\YA p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YF)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfx;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YYv sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End QbkC.

Module QcnJ.
 
Import NArith List Lia Bool.
Import ListNotations.
Open Scope N_scope.
Definition total(l:list(N*N)):N:=fold_right(fun x a=>snd x+a)0 l.
Definition beside(x y:N*N):Prop:=fst x+snd x<=fst y \/fst y+snd y<=fst x.
Lemma YlzN f l:total l=total(List.filter f l)+total(List.filter(fun x=>negb(f x))l).
Proof. induction l as[|x l IH];[reflexivity|]. cbn[List.filter];destruct(f x);cbn[negb total fold_right]in *;unfold total in *;lia. Qed.
Lemma YfXS(R:N*N->N*N->Prop)f l:List.ForallOrdPairs R l ->List.ForallOrdPairs R(List.filter f l).
Proof.
induction 1 as[|x l H P IH];[constructor|cbn[List.filter];destruct(f x);[constructor;[|exact IH]|exact IH]].
rewrite List.Forall_forall in H|-*;intros y I;apply List.filter_In in I as(I & _);exact(H y I).
Qed.
Theorem YfQo:forall k l lo hi,(length l<=k)%nat ->lo<=hi ->List.ForallOrdPairs beside l ->
(forall x,List.In x l ->0<snd x /\lo<=fst x /\fst x+snd x<=hi) ->total l<=hi-lo.
Proof.
induction k as[|k IH];intros[|(b & n)l]lo hi Len Order Pairs Inside;try(cbn;lia);[cbn in Len;lia|].
inversion Pairs as[|? ? Head Rest];subst.
destruct(Inside(b,n)(or_introl eq_refl))as(P0 & P1 & P2);cbn[fst snd]in P0,P1,P2.
rewrite List.Forall_forall in Head.
set(f:=fun x:N*N=>fst x+snd x<=?b).
assert(A:total(List.filter f l)<=b-lo).
{ apply IH;[pose proof(List.filter_length_le f l);cbn in Len;lia|lia|exact(YfXS _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I & F);unfold f in F;apply N.leb_le in F.
destruct(Inside x(or_intror I))as(Q0 & Q1 & Q2);auto. }
assert(B:total(List.filter(fun x=>negb(f x))l)<=hi-(b+n)).
{ apply IH;[pose proof(List.filter_length_le(fun x=>negb(f x))l);cbn in Len;lia|lia|exact(YfXS _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I & F);unfold f in F;apply negb_true_iff,N.leb_gt in F.
destruct(Inside x(or_intror I))as(Q0 & Q1 & Q2);destruct(Head x I)as[Q|Q];cbn[fst snd]in Q;[auto|lia]. }
change(n+total l<=hi-lo);rewrite(YlzN f l);lia.
Qed.
End QcnJ.

Module QaGn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi QbkC Qayc Q7g.
Open Scope N_scope.
Import QMQ Qh6 Qa4 Qad Qc9 QaI Qdk Qra Qe0 QcnJ QD0 Q91.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
 
Definition blocks(r:table_instance):list(N*N):=let a:=table_arrays_at r in
[(w2n(Yv r),88);(w2n(array_keys a),(YcT a+1)*table_stride r);(w2n(array_nodes a),(YcT a+1)*32);(w2n(array_order a),(YcT a+1)*8)].
Lemma YfvQ r x:List.In x(blocks r) ->exists b n,YV r b n /\x=(w2n b,n).
Proof.
unfold blocks,YV,YJE,Ytq;cbv zeta;intros[<-|[<-|[<-|[<-|[]]]]];do 2 eexists;(split;[|reflexivity]);tauto.
Qed.
Lemma Yc4f {F}(s:state 64 F)hp r:Ybb s hp r ->
List.ForallOrdPairs beside(blocks r) /\(forall x,List.In x(blocks r) ->0<snd x /\2701131776<=fst x /\fst x+snd x<=2952790016) /\
exists c,Yj s(Yv r)24=panSem.Word c /\memaddrs s(Yv r+n2w 24)%w /\2*w2n c<=YcT(table_arrays_at r) /\Yas r<=table_stride r /\20<=Yas r.
Proof.
intros(Base & Key & Wide & Half1 & _ & _ & _ & End & pos & next & live & slots & Layout & _ & _ & Balance & (_ & Next) & _).
destruct Layout as((A1 & A2 & A3) & K1 & K2 & _ & Width & _ & _ & _ & _ & (D & Cell) & _).
change(2701131776<=w2n(Yv r))in Base;change(w2n Yy)with 2952790016 in A3.
unfold blocks;set(a:=table_arrays_at r)in *;cbv zeta in *;set(cap:=YcT a)in *.
assert(Pos:0<(cap+1)*table_stride r)by(apply N.mul_pos_pos;lia).
split;[|split].
- repeat constructor;unfold beside;cbn[fst snd];lia.
- intros x[<-|[<-|[<-|[<-|[]]]]];cbn[fst snd];lia.
- exists pos;split;[exact Cell|split;[exact D|split;[|split;[exact Width|]]]].
+ unfold YsZ in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia].
+ clear -Key;destruct Key as[[->|[->|[-> | ->]]]| ->];lia.
Qed.
Lemma Yj5H(R:N*N->N*N->Prop)l m:List.ForallOrdPairs R l ->List.ForallOrdPairs R m ->(forall x y,List.In x l ->List.In y m ->R x y) ->List.ForallOrdPairs R(l++m).
Proof.
intros P Q J;induction P as[|x l Hx P IH];[exact Q|].
constructor;[apply List.Forall_app;split;[exact Hx|apply List.Forall_forall;intros y I;exact(J x y(or_introl eq_refl)I)]|].
apply IH;intros u y I;exact(J u y(or_intror I)).
Qed.
 
Theorem Yjks {F}(s u:state 64 F)hp h0 r q:Ybb s hp r ->Ybb u h0 q ->Yas q=32 ->
Yat(YV q)r ->
exists c d,Yj s(Yv r)24=panSem.Word c /\memaddrs s(Yv r+n2w 24)%w /\Yj u(Yv q)24=panSem.Word d /\memaddrs u(Yv q+n2w 24)%w /\
120*w2n c+144*w2n d<=251658240.
Proof.
intros R Q W Apart.
destruct(Yc4f s hp r R)as(Pr & Ir & c & Cc & Dc & Hc & Wc & Kc).
destruct(Yc4f u h0 q Q)as(Pq & Iq & d & Cn & Dd & Hd & Wd & Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply Yj5H;[exact Pr|exact Pq|].
intros x y I J;destruct(YfvQ r x I)as(b & n & Sb & ->);destruct(YfvQ q y J)as(e & m & Se & ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(YfQo _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs
(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
set(cr:=YcT(table_arrays_at r))in *;set(cq:=YcT(table_arrays_at q))in *;rewrite W in Wd.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
assert(Mq:(cq+1)*32<=(cq+1)*table_stride q)by(apply N.mul_le_mono_l;exact Wd).
clear -Sum Mr Mq Hc Hd;lia.
Qed.

Lemma YcaY {F}(s:state 64 F)hp r:Ybb s hp r ->
exists c,Yj s(Yv r)24=panSem.Word c /\memaddrs s(Yv r+n2w 24)%w /\w2n c<=2097152.
Proof.
intro R;destruct(Yc4f s hp r R)as(Pr & Ir & c & Cc & Dc & Hc & Wc & Kc).
exists c;split;[exact Cc|split;[exact Dc|]].
pose proof(YfQo _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pr Ir)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[total fold_right snd]in Sum.
set(cr:=YcT(table_arrays_at r))in *.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
clear -Sum Mr Hc;lia.
Qed.

 
Definition YcU3 {F}(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yaj z tx 32 out /\Yaj z out 24 c /\
w2n c<=2097152 /\
forall st,reached YbX z YgD st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr /\Yaj st ptr 24 d /\120*w2n c+144*w2n d<=251658240.
Definition YaOW {F}(z:state 64 F):=YcU3 0 z.
Lemma YgdW {F}(c:N)(z:state 64 F):YcU3 c(YhN c z) ->YaOW z.
Proof.
intros(tx & out & m & Ts & Slot & Cell & Le & All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(YhN c st)(You c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Lemma YgdR(initial z:S)bs tx msg fence first owns h0 outer sources low:
mapped initial ->reached QG.entry_call initial YbX z ->
YZ z bs tx msg fence first owns ->(forall p k,Ydu sources p k ->owns p k) ->Yia z tx h0 outer sources ->
(forall st,reached YbX z YgD st ->low<=clock st ->(exists X,YhU st h0 sources X) /\Ykj z st tx) ->
YcU3 low z.
Proof.
intros M Root Tabs Cover Dir All.
pose proof Dir as(Ts & Slot & _).
pose proof Tabs as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fresh & _ & (Rdy & _) & _).
destruct(Yz6 _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(Yaj z tx 32(Yv r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & Away).
destruct(YcaY z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(Yv r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X & Rows) & Snap).
destruct(Yc8j YbX initial z st storage_outer_scan_scope(proj1 M)Root At)
as(y & en & done_ & a & ptr0 & _ & _ & Item & _ & Ptr & _).
destruct(Ygds en done_ _ _ ptr0 Item)as(ptr & ->).
destruct(Yg3x initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q & I & Ad & Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yat(YV q)r)by(intros b n e k J Seg;exact(Away b n e k(Cover b n(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(Yjks z st hp h0 r q Rr Rq Wd Apart)as(c1 & d & C1 & _ & Cn & Dd & Sum).
rewrite Cc in C1;injection C1 as <-;exists ptr,d;rewrite <-Ad in *.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|exact Sum]].
Qed.
End QaGn.

Module QaRt.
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

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Lemma assigned {F}(s u:state 64 F)k e o:evaluate(Assign Local k e,s)=(o,u) ->o=None ->exists v,eval s e=Some v /\u=set_var k v s.
Proof.
intros E ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-;exists v;split;reflexivity.
Qed.
Definition row_cost e c:N:=YI YB6+(item_price+(1+(YI YcbW+N.max(YI YbzH+YaOI e c)(YI(@panLang.Skip 64))+YI YdZJ))).
Definition outer_loop:prog 64:=While(YalA(strlit "i")(strlit "cap"))YB6.
Definition tail_cost e m c:N:=YI YbX+(1+(YI Ya9q+(1+(YI YaZh+(1+((YI outer_loop+(YI outer_loop+row_cost e c)*m)+YI Yame)))))).
Section Tail.
Context {F:Type}(C:N).
Lemma YeA4 e c d:c<=d ->YaOI e c<=YaOI e d.
Proof. intro L;unfold YaOI;repeat apply N.add_le_mono_l;apply N.mul_le_mono_l;exact L. Qed.
Lemma row_paid root(z:state 64 F)e c:Ych C root z Yi1 e ->
(forall st,reached root z YgD st ->exists ptr d,Ya st(strlit "inner")ptr /\Yaj st ptr 24 d /\w2n d<=c) ->
Ych C root z YB6(row_cost e c).
Proof.
intros Pay Counts;unfold row_cost.
assert(Scan:Ych C root z YgD(YaOI e c)).
{ intros st At M H;destruct(Counts st At)as(ptr & d & P & Slot & Le).
exact(Yacf C st _ _ _(YjeQ C root z st e ptr d Pay At M H P Slot)(YeA4 e _ _ Le)). }
rewrite YdZK;apply YaPT;[intros ps body rt D;exact(Ygdn C root z ps body rt D)|].
rewrite Yfbb;apply paid_seq;[|apply leaf_paid;vm_compute;reflexivity].
rewrite Yfba;apply Yb5J;[|apply leaf_paid;reflexivity].
rewrite YdZM;apply paid_dec;exact Scan.
Qed.
Theorem Ydcq(z:state 64 F)e tx out m c:mapped z ->has_heap z ->Ych C YbX z Yi1 e ->
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yaj z tx 32 out ->Yaj z out 24 m ->
(forall st,reached YbX z YgD st ->exists ptr d,Ya st(strlit "inner")ptr /\Yaj st ptr 24 d /\w2n d<=c) ->
Yga C z YbX(tail_cost e(w2n m)c).
Proof.
intros M H Pay Ts Slot Cell Counts;pose proof(row_paid YbX z e c Pay Counts)as Row.
assert(R0:reached YbX z(Dec(strlit "outer")One Yaof YsH)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold tail_cost;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Yaof in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds & Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as <-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in *.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yaj y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply YbtP;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w & Ew & ->).
pose proof(YYq y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply YbtP;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x & Ex & ->).
cbn[eval]in Ex;injection Ex as <-.
unfold Yct8 in R3|-*;change(While outer_guard YB6)with outer_loop in *.
apply at_seq;[|intros p Ep Hp;apply YbtP;[reflexivity| |exact Hp]].
- refine(count_rounds C YbX z _(strlit "i")(strlit "cap")YB6 _ m
(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Yame)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
End Tail.

Definition YdBR:N:=916259689813.
Lemma Yjkn m c:120*m+144*c<=251658240 ->m*c<=YdBR.
Proof.
intro J;unfold YdBR.
assert(Sq:forall a b,4*(a*b)<=(a+b)*(a+b)).
{ intros a b;destruct(N.le_ge_cases a b)as[L|L];[replace b with(a+(b-a))by lia;generalize(b-a)|replace a with(b+(a-b))by lia;generalize(a-b)];intro d;ring_simplify;nia. }
pose proof(Sq(120*m)(144*c))as A;pose proof(N.mul_le_mono _ _ _ _ J J)as B.
replace(4*(120*m*(144*c)))with(69120*(m*c))in A by ring.
pose proof(N.le_trans _ _ _ A B)as D;clear -D;change(251658240*251658240)with 63331869759897600 in D;lia.
Qed.
 
Definition row_fixed:N:=YI YB6+(item_price+(1+(YI YcbW+(YI YbzH+YaOI 0 0+YI(@panLang.Skip 64))+YI YdZJ))).
Definition Ybz1 e:N:=tail_cost 0 0 0+(YI outer_loop+row_fixed)*2097152+(YI YatY+e)*YdBR.
Lemma YfdD e m c:m<=2097152 ->120*m+144*c<=251658240 ->tail_cost e m c<=Ybz1 e.
Proof.
intros L J;pose proof(Yjkn m c J)as Pr.
assert(Row:row_cost e c<=row_fixed+(YI YatY+e)*c).
{ unfold row_cost,row_fixed,YaOI;match goal with |- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in * end;
generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YI outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(YI outer_loop+row_cost e c)(YI outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold Ybz1.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(YI YatY+e);intros base row fixed w Row.
generalize(YI outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*2097152)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*YdBR)by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Theorem YfdE {F}(C:N)(z:state 64 F)e:mapped z ->has_heap z ->YaOW z ->Ych C YbX z Yi1 e ->
Yga C z YbX(Ybz1 e).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)Pay.
set(c:=(251658240-120*w2n m)/144).
assert(J:120*w2n m+144*c<=251658240)by(pose proof(N.Div0.mul_div_le(251658240-120*w2n m)144);unfold c;lia).
refine(Yacf C z _ _ _(Ydcq C z e tx out m c M H Pay Ts Slot Cell _)(YfdD e(w2n m)c Le J)).
intros st At;destruct(All st At(N.le_0_l _))as(ptr & d & P & Sd & Sum);exists ptr,d;split;[exact P|split;[exact Sd|]].
unfold c;apply N.div_le_lower_bound;lia.
Qed.
End QaRt.

Module Qbqo.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN.
Import QzC QaP QJ Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Qdz Qb3 QQ QDG Qqg QCR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition strided(p:prog 64):option(mlstring*mlstring*mlstring):=match p with
| Seq(If(Cmp _(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]]))_)_ _)_=>Some(x,i,z)|_=>None end.
Definition stride_quote(price:renv ->prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e,strided p with
| Cmp _(Var Local i)_,Some(x,i',z)=>let a:=flat(range l(Var Local z))in let w:=fst a in
if andb(andb(Yic i i') (w=?snd a)) (andb(andb(framed x p) (framed z p)) (andb(0<?w) (andb(w<=?2^62) (YGI w<?dimword 64))))then
match framed_stride i p,price[(z,a)]p with Some 1,Some n=>Some(YI(While e p)+(YI(While e p)+n)*(YGI w+1))|_,_=>None end else None
| _,_=>None end.
Section Stride.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition YeKO s(x:mlstring) (j:word 64)w:Prop:=exists c,Ya s x c /\YaFY(c+j*n2w w)%w.
Lemma YlpH p x i z:strided p=Some(x,i,z) ->exists c b A B q,p=Seq(If(Cmp c(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]]))b)A B)q.
Proof.
intro Q;unfold strided in Q;
repeat match type of Q with context[match ?e with _=>_ end]=>is_var e;destruct e;try discriminate Q end.
injection Q as -> -> ->;repeat eexists.
Qed.
Lemma YlpF p x i z s t j w:strided p=Some(x,i,z) ->mapped s ->Ya s i j ->(forall v,FLOOKUP(locals s)z=Some(ValWord v) ->w2n v=w) ->
evaluate(p,s)=(None,t) ->YeKO s x j w.
Proof.
intros Q M I Z E;destruct(YlpH p x i z Q)as(c0 & b & A & B & q & ->).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s))as[[r|]u]eqn:E1;[discriminate E|].
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]])))as[v|]eqn:V.
2:{ cbn[eval]in E1,V;rewrite V in E1;discriminate E1. }
clear E E1;cbn[eval extra.OPT_MMAP]in V;unfold Ya in I;rewrite I in V;unfold YeKO,Ya.
destruct(FLOOKUP(locals s)x)as[[[c]|?|? ?]|]eqn:Xw;destruct(FLOOKUP(locals s)z)as[[[d]|?|? ?]|]eqn:Zw;cbn in V;try discriminate V.
exists c;split;[reflexivity|].
replace(n2w w:word 64)with d by(rewrite <-(Z d eq_refl);symmetry;apply n2w_w2n).
set(qq:=(c+j*d)%w).
assert(Y:ordinaryDomain qq);[|exact(YfBj _ Y)].
rewrite ?(proj1 WORD_ADD_0),?n2w_w2n in V;rewrite(proj2 M)in V;unfold mem_load in V;cbn[mem_load_f]in V.
match type of V with context[classical_dec ?D]=>destruct(classical_dec D)as[Y|];[|discriminate V]end.
first[exact Y|unfold qq;revert Y;rewrite <-?word_mul_n2w,?n2w_w2n;exact(fun y=>y)].
Qed.
Theorem YlpC c e p x i z a price(s:state 64 F):let g:=Cmp c(Var Local i)e in let w:=fst a in
strided p=Some(x,i,z) ->framed x p=true ->framed z p=true ->framed_stride i p=Some 1 ->fst a=snd a ->0<w ->w<=2^62 ->YGI w<dimword 64 ->
(forall st,mapped st ->knows st[(z,a)] ->forall r t k,evaluate(p,st)=(r,t) ->r<>Some TimeOut ->source_work YI p st=Some k ->k<=price) ->
mapped s ->(forall v,FLOOKUP(locals s)z=Some(ValWord v) ->w2n v=w) ->
forall r t n,evaluate(While g p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While g p)s=Some n ->
n<=YI(While g p)+(YI(While g p)+price)*(YGI w+1).
Proof.
intros g w Sd Fixed Fz Step One_ Pos Small Cap Pay M Zv r t n E Nt W.
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ unfold Ya,g;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0 & I0)|Q].
2:{ rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W;rewrite Q in W;injection W as <-;lia. }
set(near:=fun j:N=>YeKO s x(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YGI w).
{ intros m All;destruct(All 0 ltac:(lia))as(b & A & _).
refine(record_room(b+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(b' & A' & N);unfold Ya in A,A';rewrite A in A';injection A' as <-.
replace(b+j0*n2w w+n2w(j*w))%w with(b+(j0+n2w j)*n2w w)%w;[exact N|exact(Yc4C b j0 j w)]. }
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w /\v<=YGI w /\(forall j,j<v ->near j) /\mapped st /\
(FLOOKUP(locals st)x=FLOOKUP(locals s)x /\FLOOKUP(locals st)z=FLOOKUP(locals s)z) /\m=YGI w+1-v).
refine(YnI YI g p inv price _(YGI w+1)s r t _ E Nt n W).
2:{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[split;reflexivity|lia]]]]]. }
intros st m y res u(v & Idx & Le & Done & Map & (Dt & Dz) & ->)Test NZ Fuel Run OK.
assert(Zs:forall v0,FLOOKUP(locals(dec_clock st))z=Some(ValWord v0) ->w2n v0=w)by(intros v0 H;apply Zv;rewrite <-Dz;exact H).
split.
{ intros k0 K0;refine(Pay(dec_clock st)Map _ _ _ _ Run OK K0);intros y0 b0 u0 A H;cbn[rassoc]in A.
destruct(YfA y0 z)as[->|_];[injection A as <-|discriminate A].
destruct u0 as[[v0]|?|? ?];try exact I;unfold ranged;apply inside_of;rewrite(Zs v0 H);unfold w in *;lia. }
pose proof(YajL _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(YlpF p x i z(dec_clock st)u _ w Sd Map Idx Zs Run)as(b & Hb & N);exists b;split;[unfold Ya in *;rewrite <-Dt;exact Hb|exact N]. }
assert(Lt:v<YGI w)by(apply Enough;intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]).
exists(YGI w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite Yc4I;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YP _ _ _ _ Run Map)|split;[|reflexivity]].
split;[rewrite <-Dt;exact(Ybl _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto))|rewrite <-Dz;exact(Ybl _ _ Fz(dec_clock st)u None Run ltac:(cbn;auto))].
Qed.
End Stride.
Definition Ycb7(L:list text)m T n(l:renv)e q:option N:=lower(stride_quote(fun l0 b=>option_map rc(cost(known m T) (all_loops L m T n)n b l0))l e q) (all_loops L m T n l e q).
Lemma YbQ7 F L n m T:texts_ok F L ->@Ydk F(YaZ m) ->List.Forall(row_fine F)T ->YbpJ(Ycb7 L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold Ycb7,lower in Q.
pose proof(all_loops_ok F L n m T Ls Env All)as Old.
assert(Sq:forall c0,stride_quote(fun l0 b=>option_map rc(cost(known m T) (all_loops L m T n)n b l0))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;unfold stride_quote in Q0;destruct e as[ | | | | | | | | | | |f a y| | | |];try discriminate Q0;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q0.
destruct(strided q)as[[[x i']z]|]eqn:Sd;[|discriminate Q0];cbv zeta in Q0.
set(a:=flat(range l(Var Local z)))in *;destruct(andb _ _)eqn:Ok in Q0;[|discriminate Q0].
apply andb_true_iff in Ok as[O1 O2];apply andb_true_iff in O1 as[Ni Ew];apply andb_true_iff in O2 as[O3 O4];apply andb_true_iff in O3 as[Fx Fz];apply andb_true_iff in O4 as[P0 O5];apply andb_true_iff in O5 as[P1 P2].
apply N.ltb_lt in P0,P2;apply N.leb_le in P1;apply N.eqb_eq in Ew;destruct(YfA i i')as[<-|];[|discriminate Ni].
destruct(framed_stride i q)as[[|[]]|]eqn:St;try discriminate Q0;destruct(cost _ _ _ _ _)as[o|]eqn:B in Q0;[|discriminate Q0];cbn[option_map]in Q0;injection Q0 as <-.
refine(YlpC f y q x i z a(rc o)s Sd Fx Fz St Ew P0 P1 P2 _ M _ r t k E Nt W).
- intros st Mt Kt r0 t0 k0 E0 N0 W0;exact(proj1(cost_sound _ _ n q st _ o(known_ok F m T Env All)Old Mt Kt B r0 t0 k0 E0 N0 W0)).
- intros v H;pose proof(range_sound s l K(Var Local z) (ValWord v)H)as R;unfold ranged in R;apply flat_inside in R;fold a in R;lia. }
destruct(stride_quote _ l e q)as[a|];destruct(all_loops L m T n l e q)as[b|]eqn:R;try discriminate Q;injection Q as <-.
- apply N.min_glb;[exact(Sq a eq_refl)|exact(Old l e q b R s r t k K M E Nt W)].
- exact(Sq a eq_refl).
- exact(Old l e q b R s r t k K M E Nt W).
Qed.
 
Definition Yah5(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (Ycb7 L(fst a) (snd a)n)n p l.
Definition YcDs(L:list text) (a:state2) (x:step):state2:=match x with
| Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match Yah5 L a n p[]with None=>a
| Some o=>match YaZ(fst a) (strlit f)with Some old=>if rc o<?old then(fst a |+ (strlit f,rc o),snd a)else a|None=>(fst a |+ (strlit f,rc o),snd a)end end end
| Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match Yah5 L a n p(List.combine(List.map fst ps)args)with None=>a
| Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma YlpB a x:good F a ->good F(YcDs L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[YcDs];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);
destruct(Yah5 _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydk F(YaZ(fst a |+ (strlit f,rc o)))).
{ refine(YmI(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (YbQ7 F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaZ(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as <- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (YbQ7 F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b & -> & Ra);exact Ra].
Qed.
Theorem YfbO xs a:good F a ->good F(List.fold_left(YcDs L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(YlpB a x G))]. Qed.
End Sound.
End Qbqo.

Module QaWu.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU Qbqo.
Import Qdt.
Open Scope N_scope.

Import QagJ QCR.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX.
Import QpJ QzL QJ QaJz QbcR.
Import QhO QM9.
Import QJS QW6.
Open Scope N_scope.
 
Definition account_plan:list step:=[Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(YcDs trial_text)account_plan(YvG,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (Ycb7 trial_text(fst accounted) (snd accounted)60)60 Ydw[]).
Definition account_row_price:N:=2185711910178500.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan YvG sharp_rows cost known Ycb7 Ydw.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(YfbO F _(trial_text_ok F));split;[exact YQH|exact(Y0n F)]. Qed.
Theorem account_row_work F:@Ycm F YI Ydw account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _)as[o|]eqn:C;[|discriminate Q];cbn[option_map]in Q;injection Q as <-.
destruct(accounted_good F)as[Env All].
exact(proj1(cost_sound _ _ 60%nat _ s[]o(known_ok F _ _ Env All) (YbQ7 F _ 60%nat _ _(trial_text_ok F)Env All)M(knows_none F s)C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work YbX.
 
Definition account_region_price tail:N:=YI Y2A+(YI YazB+(1+(YbLh account_row_price(YFm 24)Ydw+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:builder_counts root start ->YCE(YPH root start)YbX tail ->
YCE(YPH root start)Y2A(account_region_price tail).
Proof.
intros Tables Tail;
intros s r t k[R A]M;destruct(account_count_bound _ _ Tables _ R M A)as(tab & pos & Aw & Slot & Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YYq _ _ _ _ _ Aw Slot V)as ->.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as <-.
apply(@YdVp F root start _ Ydw YbX pos account_row_price tail(YFm 24)).
- exact(f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=YI Yro+(YI Yamd+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:builder_counts root start ->YCE(YPH root start)YbX tail ->
YCE(YPH root start)Yro(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
End QaWu.

Module QaUa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition tail_mark(p:prog 64):bool:=match p with Dec key _ _ q=>bool_decide(key=strlit "outer") &&Yasy q|_=>false end.
Example tail_scope:
forallb(YaE tail_mark YwL)(functions guestAst)=true /\
excludes_site tail_mark YwL Ydw=true /\
True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example tail_merge_cut:
forallb(cut_entry merge_mark tail_mark YwL)(functions guestAst)=true /\
Ye0 merge_mark tail_mark YwL Yar=true /\
Ye0 merge_mark tail_mark YwL YbX=false /\
YeS merge_mark Yar=[Ybk;Ybk;Ybk;Ybk].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq YbG q /\excludes_site tail_mark YwL q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example tail_marked:tail_mark YbX=true.
Proof. reflexivity. Qed.
Example tail_loop_split:exists g1 g2 g3,Yh guestFn_update_builder_from_tx=
Dec(strlit "idx")One g1(Dec(strlit "aw")One g2(Dec(strlit "cap")One g3(Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq(While outer_guard Ydw) (Dec(strlit "outer")One Yaof YsH))))).
Proof.
do 3 eexists;change(Yh guestFn_update_builder_from_tx)with Yro;rewrite builder_entry_shape;unfold Yamd;
rewrite account_scan_shape;unfold YazB;rewrite storage_tail_shape;reflexivity.
Qed.
Example tail_site_marks:merge_mark Ybk=true /\tail_mark Ybk=false /\tail_mark YbG=false.
Proof. repeat split;reflexivity. Qed.
Example tail_loop_scope:excludes_site tail_mark YwL(While outer_guard Ydw)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcY5 {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque YbX YsH Ydw excludes_site.
Lemma Ycth {F}(s u:state 64 F)p:code s=Yi ->excludes_site tail_mark YwL p=true ->reached p s YbX u ->False.
Proof. intros C E R;pose proof(YaT _ _(proj1 tail_scope)p s _ u C E R)as Bad;rewrite tail_marked in Bad;discriminate Bad. Qed.
Example prep_unmarked:excludes_site tail_mark YwL YsH=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhg4 {F}(z st:state 64 F):code z=Yi ->reached YbX z YbX st ->st=z.
Proof.
intros C R;pose proof R as R0;rewrite storage_tail_shape in R0 at 1;destruct(Yajh _ _ _ _ _ _ _ R0)as[(_ & E)|(v & V & _ & R1)];[exact E|].
exfalso;exact(Ycth(set_var(strlit "outer")v z)st YsH C prep_unmarked R1).
Qed.
Local Ltac YhH H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(Yajh _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Yd1E {F}(sys st:state 64 F):
code sys=Yi ->reached Yar sys YbX st ->
exists inc b first z,reached Yar sys Ybk inc /\reached Ybk inc YbG b /\
Yl b=Yl inc /\reached YbG b(While outer_guard Ydw)first /\Yl first=Yl b /\
evaluate(While outer_guard Ydw,first)=(None,z) /\reached YbG b YbX z /\st=z.
Proof.
intros C R;destruct tail_merge_cut as(Closed & Root & Bad & Only);destruct tail_site_marks as(_ & N1 & N2).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Ybk)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(YbX=Ybk)in E;rewrite <-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=Yi)by exact Ci.
destruct tail_incorporation_split as(q & Sq & Xq).
assert(Enter:reached Ybk inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybk inc YbG b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(Ycth t st q(YcY5 _ _ _ Cb Et)Xq Later). }
destruct(YTf _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(YbX=YbG)in E;rewrite <-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached YbG b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
YhH In4 Enter2. YhH In4 Enter2. YhH In4 Enter2. YhH In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(Ycth _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(Yhg4 z st(YcY5 _ _ _ Cf Ez)In5).
Qed.
End QaUa.

Module Qbqp.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU Qbqo QuR QaWu.
Import Qdt.
Open Scope N_scope.

Import QagJ QCR.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX.
Import QpJ QzL QJ QaJz QbcR.
Import QhO QM9.
Import QJS QW6.
Open Scope N_scope.
Import QxP QpJ QuJ Qgi Qgl QmQ QDk Qqf.
 
Definition YfBt:list string:=["bal_ensure_account";"lst_push";"htab_item";"add_storage_write";"remove_storage_write";"get_pre_tx_account";"idx_start_account"].
Definition changed:state2:=List.fold_left(YcDs trial_text) [Sink 300 "add_storage_write";Sink 300 "remove_storage_write"]accounted.
Definition YhYx:list N:=Eval vm_compute in List.map(fun f=>match YaZ(fst changed) (strlit f)with Some n=>n|None=>0 end)YfBt.
Definition Ydmr:list(mlstring*N):=List.combine(List.map strlit YfBt)YhYx.
Lemma YhYv:List.forallb(YadT(YaZ(fst changed)))Ydmr=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque accounted.
Lemma Yeg4 F:good F changed.
Proof. unfold changed;exact(YfbO F _(trial_text_ok F)_ _(accounted_good F)). Qed.
Theorem YhYw F:List.Forall(@YMz F)Ydmr.
Proof.
pose proof(proj1(Yeg4 F))as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)YhYv a Ia)as C;unfold YadT in C.
destruct(YaZ(fst changed) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition Yfi5(m:Yoa):Yoa:=List.fold_left(fun m a=>m |+ (fst a,snd a))Ydmr m.
Definition YdZG P:Yoa:=List.fold_left(YbM6 Yii sharp_rows 40) (List.map strlit["stor_lookup";"record_pre_state_read";"get_pre_tx_storage";"idx_start_storage"]) (Yfi5(Yeg P)).
Definition entry_price P:option N:=option_map rc(cost(known(YdZG P)sharp_rows)Yii 40 Yi1[]).
Local Opaque YvG sharp_rows Yii Yi YaZ.
Section Entry.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma YhYB m:Ykr root start(YaZ m) ->Ykr root start(YaZ(Yfi5 m)).
Proof.
unfold Yfi5;generalize(YhYw F);generalize Ydmr as l;intros l G;revert m;induction l as[|a l IH];intros m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply Yfu;exact(Ga ps p sh D).
Qed.
Lemma YfaV P:List.Forall(Ycg root start)P ->Ykr root start(YaZ(YdZG P)).
Proof.
intro G;unfold YdZG.
exact(Ycxs root start YvG Yii YQH YaKW sharp_rows 40 _ _(Y0n F) (YhYB _(YRn root start P G))).
Qed.


End Entry.
Definition fact0 f n:mlstring*N:=(strlit f,n).
Definition entry_total:N:=8612012019493600307814.
Lemma YbGc:match entry_price[fact0 "decode_witness_to_mpt" 8612008928130364014798]with Some n=>n=?entry_total|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.


 
End Qbqp.

Module Q65.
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
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import Qae.
 
Fixpoint alike(fuel:nat)(x y:exp 64):bool:=match fuel with O=>false|S fuel=>match x,y with
| Var Local v,Var Local w=>bool_decide(v=w) ||(bool_decide(v=strlit "a") &&bool_decide(w=strlit "b"))
| panLang.Const v,panLang.Const w=>w2n v=?w2n w
| panLang.Load One e,panLang.Load One f=>alike fuel e f
| LoadByte e,LoadByte f=>alike fuel e f
| Op asm.Add l,Op asm.Add m=>forallb(fun p=>alike fuel(fst p)(snd p))(List.combine l m) &&Nat.eqb(List.length l)(List.length m)
| _,_=>false end end.
Definition YcqB(k:varname):bool:=negb(bool_decide(k=strlit "a")) &&negb(bool_decide(k=strlit "b")).
Definition unequal(e:exp 64):bool:=match e with Cmp NotEqual x y=>alike 9 x y|_=>false end.
Fixpoint sane(p:prog 64):bool:=match p with
| Dec k _ _ q=>YcqB k &&sane q
| Seq p q=>sane p &&sane q
| If e p q=>sane q &&(unequal e ||sane p)
| While _ q=>sane q
| Assign Local k _=>YcqB k
| panLang.Return(panLang.Const w)=>w2n w=?1
| panLang.Skip=>true
| _=>false end.
Example memeq_sane:sane(Yh guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
Section Self.
Context {F:Type}.
Definition pointers(s:state 64 F)(v:word 64):=FLOOKUP(locals s)(strlit "a")=Some(ValWord v) /\FLOOKUP(locals s)(strlit "b")=Some(ValWord v).
Lemma Yhz3(s:state 64 F)fuel:(forall x y,alike fuel x y=true ->eval s x=eval s y) ->forall l m,
forallb(fun p=>alike fuel(fst p)(snd p))(List.combine l m)=true ->List.length l=List.length m ->extra.OPT_MMAP(eval s)l=extra.OPT_MMAP(eval s)m.
Proof.
intros IH;induction l as[|x l Il];intros[|y m]H L;try discriminate L;[reflexivity|].
cbn[List.combine forallb fst snd]in H;apply andb_true_iff in H as(H1 & H2);cbn[extra.OPT_MMAP];rewrite(IH _ _ H1),(Il m H2)by(now injection L);reflexivity.
Qed.
Lemma Yhz2(s:state 64 F)v:pointers s v ->forall fuel x y,alike fuel x y=true ->eval s x=eval s y.
Proof.
intros(A & B);induction fuel as[|fuel IH];intros x y H;[discriminate H|cbn[alike]in H].
destruct x;try discriminate H;destruct y;
repeat match type of H with context[match ?z with _=>_ end]=>is_var z;destruct z;try discriminate H end;try discriminate H.
- apply N.eqb_eq,w2n_11 in H as ->;reflexivity.
- apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H as ->;reflexivity|apply andb_true_iff in H as(H1 & H2)].
apply bool_decide_spec in H1;apply bool_decide_spec in H2;subst;cbn[eval];congruence.
- cbn[eval];rewrite(IH _ _ H);reflexivity.
- cbn[eval];rewrite(IH _ _ H);reflexivity.
- apply andb_true_iff in H as(H & L);apply Nat.eqb_eq in L.
cbn[eval];rewrite(Yhz3 s fuel IH _ _ H L);reflexivity.
Qed.
Lemma YlFs(s:state 64 F)v e w:pointers s v ->unequal e=true ->eval s e=Some(ValWord w) ->w=n2w 0.
Proof.
intros P U E;destruct e;try discriminate U;match goal with c:cmp|-_=>destruct c end;try discriminate U;unfold unequal in U.
cbn[eval]in E;rewrite(Yhz2 s v P 9%nat _ _ U)in E.
match type of E with context[eval s ?y]=>destruct(eval s y)as[[[z]| |]|];try discriminate E end.
cbn[word_cmp]in E;rewrite(proj2(bool_decide_spec(z=z))eq_refl)in E;cbn in E;now injection E.
Qed.
Definition answered(v:word 64)(r:option(panSem.result 64))(t:state 64 F):Prop:=match r with
| None|Some panSem.Continue|Some panSem.Break=>pointers t v|Some(panSem.Return w)=>w=ValWord(n2w 1)|_=>True end.
Lemma Ycts(k n:varname):negb(bool_decide(k=n))=true ->k<>n.
Proof. intros H ->;rewrite(proj2(bool_decide_spec(n=n))eq_refl)in H;discriminate H. Qed.
Lemma kept_lookup k(l:fmap varname(panSem.v 64))o n:YcqB k=true ->n=strlit "a" \/n=strlit "b" ->FLOOKUP(res_var l(k,o))n=FLOOKUP l n.
Proof.
intros K N0;unfold YcqB in K;apply andb_true_iff in K as(K1 & K2);apply Ycts in K1;apply Ycts in K2.
destruct o as[o|];cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E|_];try reflexivity;destruct N0;congruence.
Qed.
Theorem Yk5Q:forall c p(s t:state 64 F)r v,clock s<=c ->sane p=true ->pointers s v ->evaluate(p,s)=(r,t) ->answered v r t.
Proof.
induction c as[c IHc]using(well_founded_induction N.lt_wf_0).
fix IH 1;intros p s t r v Ck Ok P E;rewrite evaluate_eqn in E;destruct p;try discriminate Ok;cbn[sane]in Ok;cbn[evaluate_body]in E.
all:try(match type of E with(None,_)=_=>injection E as <- <-;exact P end).
- apply andb_true_iff in Ok as(K & Ok);destruct(eval s e)as[w|];[|injection E as <- <-;exact I].
destruct(bool_decide _);[|injection E as <- <-;exact I].
match type of E with context[evaluate(p,?u)]=>destruct(evaluate(p,u))as[o z]eqn:B end.
injection E as <- <-;apply(IH p _ _ _ v)in B;[|exact Ck|exact Ok|].
+ assert(Pz:pointers z v ->pointers(set_locals(res_var(locals z)(m,FLOOKUP(locals s)m))z)v).
{ intros(A1 & A2);split;cbn[set_locals locals];rewrite kept_lookup by(auto);assumption. }
destruct o as[[]|];cbn[answered]in*;auto.
+ destruct P as(A1 & A2);unfold YcqB in K;apply andb_true_iff in K as(K1 & K2);apply Ycts in K1;apply Ycts in K2.
split;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- match goal with k:varkind|-_=>destruct k;[|discriminate Ok]end.
destruct(eval s e)as[w|];[|injection E as <- <-;exact I].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|exact I].
destruct P as(A1 & A2);unfold YcqB in Ok;apply andb_true_iff in Ok as(K1 & K2);apply Ycts in K1;apply Ycts in K2.
split;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- apply andb_true_iff in Ok as(O1 & O2);rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o z]eqn:B;pose proof(IH p1 _ _ _ v Ck O1 P B)as X.
destruct o as[o|];[injection E as <- <-;exact X|].
exact(IH p2 _ _ _ v(N.le_trans _ _ _(evaluate_clock _ _ _ _ B)Ck)O2 X E).
- apply andb_true_iff in Ok as(O2 & O1);destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;exact I].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;[exact(IH p2 _ _ _ v Ck O2 P E)|].
apply orb_true_iff in O1 as[U|O1];[|exact(IH p1 _ _ _ v Ck O1 P E)].
rewrite(proj2(bool_decide_spec _)(YlFs s v e w P U G))in Z;discriminate Z.
- destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;exact I].
destruct(negb _);[|injection E as <- <-;exact P].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact I|apply N.eqb_neq in Z;rewrite fix_clock_evaluate in E].
destruct(evaluate(p,dec_clock s))as[o z]eqn:B.
assert(Cd1:clock(dec_clock s)<=c)by(change(clock s-1<=c);lia).
pose proof(IH p _ _ _ v Cd1 Ok P B)as X.
pose proof(evaluate_clock _ _ _ _ B)as T;change(clock z<=clock s-1)in T.
destruct o as[[]|];try solve[injection E as <- <-;exact X];
refine(IHc(clock z)_(While e p)z t r v(N.le_refl _)Ok X E);lia.
- destruct e;try discriminate Ok;cbn[eval]in E;apply N.eqb_eq in Ok.
destruct(_<=?_)in E;injection E as <- <-;[|exact I].
cbn[answered];f_equal;f_equal;apply w2n_11;rewrite Ok;reflexivity.
Qed.
Theorem YdF8(s t:state 64 F)v w:pointers s v ->evaluate(Yh guestFn_memeq,s)=(Some(panSem.Return w),t) ->w=ValWord(n2w 1).
Proof. intros P E;exact(Yk5Q _ _ s t _ v(N.le_refl _)memeq_sane P E). Qed.
End Self.
End Q65.

Module Q6l.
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
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Open Scope N_scope.

Import Qae.
Import QbL.
Import Q65.
Local Opaque evaluate Yi guestAst.
 
Definition Y2V f p:=option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit f))=Some p.
Local Ltac decl:=vm_compute;reflexivity.
Lemma YjSn:Y2V "ws_get_account_optional"(Yh guestFn_ws_get_account_optional). Proof. decl. Qed.
Lemma alloc_code:Y2V "alloc"(Yh guestFn_alloc). Proof. decl. Qed.
Lemma YdtY:Y2V "memeq"(Yh guestFn_memeq). Proof. decl. Qed.
Lemma YdTw:Y2V "ws_storage_root_of"(Yh guestFn_ws_storage_root_of). Proof. decl. Qed.
Section Kept.
Context {F:Type}.
Lemma YVC(s:state 64 F)f args body ls rt p:mapped s ->entry_call s(strlit f)args body ls rt ->Y2V f p ->body=p.
Proof.
intros M(vs & _ & L & _)D;unfold Y2V in D;unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP Yi(strlit f))as[[ps[b r]]|];[|discriminate L].
destruct(_ && _)%bool in L;[|discriminate L];cbn in D;congruence.
Qed.
Lemma seq_return p q(s t:state 64 F)v:evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->
evaluate(p,s)=(Some(panSem.Return v),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:B;[left;exact E|right;exists u;auto].
Qed.
Lemma guard_return g e(s t:state 64 F)v:evaluate(If g(panLang.Return e)(panLang.Skip),s)=(Some(panSem.Return v),t) ->eval s e=Some v /\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|discriminate E].
destruct(eval s e)as[x|];[|discriminate E];destruct(_<=?_)in E;[|discriminate E];injection E as <- <-;split;reflexivity.
Qed.
Lemma Yf4B g e(s u:state 64 F):evaluate(If g(panLang.Return e)(panLang.Skip),s)=(None,u) ->u=s /\eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- apply bool_decide_spec in Z as ->;injection E as <-;split;reflexivity.
- destruct(eval s e);[destruct(_<=?_)in E|];discriminate E.
Qed.
Lemma alloc_room(s t:state 64 F)v:mapped s ->has_heap s ->Ya s(strlit "n")(n2w 56) ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return v),t) ->room t+56<=room s /\has_heap t.
Proof.
intros M(low & H)N0 E;destruct(YaZy low s H)as(hp & (hq & Hq & Lo & Hi) & R).
destruct(YdK s t(n2w 56)v(proj1 M)N0 E)as(p & P & Up & Top & _ & _ & G).
rewrite Hq in P;injection P as <-;pose proof(Up Hi)as Up'.
assert(P2:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yaa hq(n2w 56))))by(rewrite G,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
rewrite(YD9 s hq Hq Hi),(YD9 t _ P2 Top);change(w2n(n2w 56:word 64))with 56 in Up'.
split;[lia|exists(w2n(Yaa hq(n2w 56)));eexists;split;[exact P2|split;[apply N.le_refl|exact Top]]].
Qed.
Definition YjSQ:=match Yh guestFn_ws_get_account_optional with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YjSl:=match YjSQ with Seq _ q=>q|_=>panLang.Skip end.
Definition Yguv:=match YjSl with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YjSz(s t:state 64 F)v:mapped s ->has_heap s ->evaluate(Yh guestFn_ws_get_account_optional,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w 1) \/room t+56<=room s.
Proof.
intros M H E.
match type of E with evaluate(?p,_)=_=>let q:=eval cbn in p in change p with q in E end.
destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & En & B & Q & G).
assert(Fb:floor_ok body=true).
{ destruct En as(vs & _ & L & _);unfold lookup_code in L;rewrite(proj1 M)in L.
assert(X:match FLOOKUP Yi(strlit "ws_account_leaf")with Some(_,(p,_))=>floor_ok p|None=>false end=true)by decl.
destruct(FLOOKUP Yi _)as[[ps[b r]]|];[|discriminate X];destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _ _;exact X. }
destruct(Yip body _ z _ Fb(M:mapped(set_locals ls(dec_clock s)))H B eq_refl)as(R1 & H1).
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
change(room(set_locals ls(dec_clock s)))with(room s)in R1.
destruct(seq_return _ _ _ _ _ Q)as[Q1|(u & Q1 & Q2)].
{ left;destruct(guard_return _ _ _ _ _ Q1)as(V & _);cbn[eval]in V;now injection V. }
right;destruct(Yf4B _ _ _ _ Q1)as(-> & _).
match type of Q2 with evaluate(_,?u)=_=>assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact H1;change(room z)with(room u)in R1;revert Mu Hu R1 Q2;generalize u end.
intros u Mu Hu R1 Q2;destruct(bound_return _ _ _ _ _ _ _ _ Q2)as(b2 & l2 & r2 & w & z2 & y2 & En2 & B2 & Q3 & G2).
pose proof(YVC _ _ _ _ _ _ _ Mu En2 alloc_code)as ->.
assert(Nw:Ya(set_locals l2(dec_clock u))(strlit "n")(n2w 56)).
{ destruct En2 as(vs & A & L & _);cbn[extra.OPT_MMAP eval]in A;injection A as <-;rewrite(proj1 Mu)in L.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(m & X & Y & _);injection X as <-;exact Y. }
destruct(alloc_room _ z2 w(Mu:mapped(set_locals l2(dec_clock u)))Hu Nw B2)as(R2 & H2);change(room(set_locals l2(dec_clock u)))with(room u)in R2.
assert(Mz2:mapped z2)by exact(YP _ _ _ _ B2 Mu).
assert(Ff:floor_ok Yguv=true)by decl.
pose proof(proj1(Yip Yguv _ y2 _ Ff(Mz2:mapped(set_var(strlit "a")w(set_locals(locals u)z2)))H2 Q3 eq_refl))as R3.
change(room(set_var(strlit "a")w(set_locals(locals u)z2)))with(room z2)in R3.
assert(room t=room y)by(unfold room;rewrite G;reflexivity);assert(room y=room y2)by(unfold room;rewrite G2;reflexivity);lia.
Qed.
Theorem root_keeps(s t:state 64 F)v:mapped s ->has_heap s ->evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
FLOOKUP(globals t)(strlit "empty_trie_root")=Some v \/room t+56<=room s.
Proof.
intros M H E.
match type of E with evaluate(?p,_)=_=>let q:=eval cbn in p in change p with q in E end.
destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & En & B & Q & G).
pose proof(YVC _ _ _ _ _ _ _ M En YjSn)as ->.
destruct(seq_return _ _ _ _ _ Q)as[Q1|(u & Q1 & Q2)].
{ left;destruct(guard_return _ _ _ _ _ Q1)as(V & Gy);cbn[eval]in V;rewrite G,Gy;exact V. }
destruct(Yf4B _ _ _ _ Q1)as(-> & Ne).
destruct(YjSz _ z rv(M:mapped(set_locals ls(dec_clock s)))H B)as[->|R].
{ exfalso;cbn[eval set_var set_locals locals]in Ne;rewrite FLOOKUP_UPDATE in Ne;destruct(decide _)as[_|X];[|exact(X eq_refl)].
cbn[word_cmp ValWord]in Ne;match type of Ne with context[bool_decide ?P]=>rewrite(proj2(bool_decide_spec P)eq_refl)in Ne end;cbn in Ne;injection Ne as X;vm_compute in X;discriminate X. }
right;change(room(set_locals ls(dec_clock s)))with(room s)in R.
rewrite evaluate_eqn in Q2;cbn[evaluate_body]in Q2;destruct(eval _ _)in Q2;[|discriminate Q2];destruct(_<=?_)in Q2;[|discriminate Q2];injection Q2 as _ <-.
assert(room t=room z)by(unfold room;rewrite G;reflexivity);lia.
Qed.
End Kept.
End Q6l.

Module Qws.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.

Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Section From.
Context {F:Type}(C:N).
Definition YbLG R(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
k+owed C r t<=b+C*R /\(resumes r=true ->has_heap t).
Lemma YdjA R key sh f args q(s:state 64 F)a b:mapped s ->has_heap s ->room s<=R ->
(forall body ls rt,entry_call s f args body ls rt ->floor_ok body=true /\
forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=a) ->
(forall body ls rt v z,entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->
mapped z ->has_heap z ->room z<=room s ->YbLG R(set_var key v(set_locals(locals s)z))q b) ->
YbLG R s(DecCall key sh f args q)(YI(DecCall key sh f args q)+(a+b)).
Proof.
intros M H LR P Q r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(P _ _ _ En)as(Fl & Bd).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ eq_refl Good J)as X.
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
assert(Y:resumes o=true ->room z<=room s /\has_heap z)by exact(Yip body _ z o Fl(M:mapped(set_locals ls(dec_clock s)))H B).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection W as <-;injection E as <- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);try(pose proof(proj1(Y eq_refl)));nia|try discriminate;intros _;exact(proj2(Y eq_refl))]].
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q body ls rt v z En B ltac:(congruence)ltac:(congruence)Mz(proj2(Y eq_refl)) (proj1(Y eq_refl))o2 y h Qe)as(X2 & Y2);
[injection E as <- _;exact good|exact Hw|]end.
injection E as <- <-;injection W as <-;split;[lazymatch goal with |-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma Yjmz R(s:state 64 F)p n b c:mapped s ->has_heap s ->floor_ok p=true ->room s+c<=R ->
(forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=n) ->n<=b+c*C ->YbLG R s p b.
Proof.
intros M H Fl LR P Le r t k E good W;pose proof(P r t k E good W)as X.
split;[|intro G;exact(proj2(Yip p s t r Fl M H E G))].
unfold owed;destruct(resumes r)eqn:G;[pose proof(proj1(Yip p s t r Fl M H E G));nia|nia].
Qed.
Lemma YghK R(s:state 64 F)g e q w v:has_heap s ->room s<=R ->eval s g=Some(ValWord w) ->w<>n2w 0 ->eval s e=Some v ->size_of_sh_with_ctxt(structs s)(shape_of v)<=?32=true ->
YbLG R s(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)(YI(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)+(YI(If g(panLang.Return e)(@panLang.Skip 64))+YI(panLang.Return e:prog 64))).
Proof.
intros H LR G Nz Ev Sz r t k E _ W.
assert(B:evaluate(If g(panLang.Return e)(@panLang.Skip 64),s)=(Some(panSem.Return v),empty_locals s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbv beta iota delta[ValWord];match goal with |-context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|cbn[negb];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Ev,Sz;reflexivity]. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,B in E;injection E as <- <-.
rewrite Ybn in W;cbn[work_layer]in W;rewrite B,G in W;cbv beta iota delta[ValWord]in W;match type of W with context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|].
split;[|intros _;exact H].
change(owed C(Some(panSem.Return v))(empty_locals s))with(C*room s);cbn[negb Ylp option_map]in W.
assert(X:forall a b:N,Some a=Some b ->a=b)by(intros ? ? [=];assumption);apply X in W;clear X;nia.
Qed.
End From.
Definition YaxI:=Yh guestFn_ws_get_storage.
Definition Y1R:=match YaxI with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_same:=match Y1R with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_tail:=match read_same with Seq _ q=>q|_=>panLang.Skip end.
Section Read.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Theorem read_paid a n m b:Ycj root start(Yh guestFn_ws_storage_root_of)a ->Ycj root start(Yh guestFn_memeq)n ->
Ycj root start Y1R m ->m<=b+56*C ->
YI Y1R+(n+100)<=b ->
Ych C root start YaxI(YI YaxI+(a+b)).
Proof.
intros A N0 Rest Le Small s Re M H.
change(YbLG C(room s)s(DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]Y1R)(YI YaxI+(a+b))).
refine(YdjA C(room s)_ _ _ _ _ s a b M H(N.le_refl _)_ _).
{ intros body ls rt En;pose proof(YVC _ _ _ _ _ _ _ M En YdTw)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(A _ r t k(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ _ _ _ _ En))M E good W)]. }
intros body ls rt v z En B S1 S2 Mz Hz Rz;pose proof(YVC _ _ _ _ _ _ _ M En YdTw)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B S1 S2):reached root start Y1R _)as Ru.
set(u:=set_var(strlit "root")v(set_locals(locals s)z))in *.
assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact Hz;change(room z)with(room u)in Rz.
destruct(root_keeps(set_locals ls(dec_clock s))z v M H B)as[Em|Kept].
2:{ change(room z)with(room u)in Kept;change(room(set_locals ls(dec_clock s)))with(room s)in Kept.
refine(Yjmz C(room s)u Y1R m b 56 Mu Hu _ Kept _ Le);[vm_compute;reflexivity|intros r t k E good W;exact(Rest u r t k Ru Mu E good W)]. }
assert(Vr:FLOOKUP(locals u)(strlit "root")=Some v)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
change(FLOOKUP(globals u)(strlit "empty_trie_root")=Some v)in Em.
assert(V:exists w,v=ValWord w)by(destruct v as[[w]| |];try discriminate S1;exists w;reflexivity);destruct V as(w & ->).
assert(Args:forall vs,extra.OPT_MMAP(eval u)[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]=Some vs ->vs=[ValWord w;ValWord w;ValWord(n2w 32)]).
{ intros vs X;cbn[extra.OPT_MMAP eval]in X;rewrite Vr,Em in X;now injection X. }
assert(Small':b=YI Y1R+(n+(b-(YI Y1R+n))))by lia;rewrite Small'.
change(YbLG C(room s)u(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]read_same)(YI Y1R+(n+(b-(YI Y1R+n))))).
refine(YdjA C(room s)_ _ _ _ _ u n _ Mu Hu Rz _ _).
{ intros body ls1 rt1 En1;pose proof(YVC _ _ _ _ _ _ _ Mu En1 YdtY)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(N0 _ r t k(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ _ _ _ _ En1))Mu E good W)]. }
intros body ls1 rt1 v1 z1 En1 B1 _ _ Mz1 Hz1 Rz1;pose proof(YVC _ _ _ _ _ _ _ Mu En1 YdtY)as ->.
assert(Pt:pointers(set_locals ls1(dec_clock u))w).
{ destruct En1 as(vs & X & L & _);apply Args in X;subst vs;unfold lookup_code in L;rewrite(proj1 Mu),Qyy.YaCr in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _.
split;reflexivity. }
pose proof(YdF8 _ z1 w v1 Pt B1)as ->.
set(u2:=set_var(strlit "eq")(ValWord(n2w 1))(set_locals(locals u)z1)).
assert(Hu2:has_heap u2)by exact Hz1;change(room z1)with(room u2)in Rz1.
assert(G2:eval u2(Cmp NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ assert(Q:FLOOKUP(locals u2)(strlit "eq")=Some(ValWord(n2w 1)))by(unfold u2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
cbn[eval];rewrite Q;vm_compute;reflexivity. }
assert(Nz:n2w 1<>(n2w 0:word 64)).
{ intro X;pose proof(eq_refl:w2n(n2w 1:word 64)=1)as W1;rewrite X in W1;assert(W0:w2n(n2w 0:word 64)=0)by reflexivity;rewrite W0 in W1;lia. }
set(zero:=panLang.Const(n2w 0):exp 64).
pose proof(YghK C(room s)u2(Cmp NotEqual(Var Local(strlit "eq"))zero)(panLang.RStruct[zero;zero;zero;zero])read_tail(n2w 1)
(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)])Hu2(N.le_trans _ _ _ Rz1 Rz)G2 Nz eq_refl eq_refl)as X.
intros r t k E good W;destruct(X r t k E good W)as(X1 & X2);split;[|exact X2].
eapply N.le_trans;[exact X1|apply N.add_le_mono_r].
match goal with |-?l<=_=>assert(Lc:l<=100)by(apply N.leb_le;vm_compute;reflexivity)end;lia.
Qed.
End Read.
 
Definition Y25:=fact0 "decode_witness_to_mpt" 8612008928130364014798.
Definition YwN:=YdZG[Y25].
Definition read_flat:=(YNm YwN(Yh guestFn_ws_storage_root_of),YaZ YwN(strlit "memeq"),YNm YwN Y1R).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YI Y1R+(n+100))(m-56*C)in Some(YI YaxI+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(full_rate C)no_mark 60 Yi1.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Dec:Ycg root start Y25.
Lemma entry_env:Ykr root start(YaZ YwN).
Proof. exact(YfaV root start[Y25](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ych C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ych C root start YaxI n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl & Q3);apply pair_equal_spec in Fl as(Q1 & Q2).
refine(read_paid root start C a m r _(YaJn root start YwN entry_env _ _ Q1)_(YaJn root start YwN entry_env _ _ Q3)_(N.le_max_l _ _));[|match goal with |-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ Qyy.YaCr Q2).
Qed.
Lemma code_paid(f:string)p n:Y2V f p ->Ych C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ych C root start body n.
Proof. intros D P ps body rt L;unfold Y2V in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:Y2V "ws_get_storage"YaxI. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:Y2V "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:Y2V "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ych C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(YNm YwN)(YaZ YwN)rate no_mark 60 p=Some n ->Ych C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(YNm YwN)(YaZ YwN)rate no_mark root start(YaJn root start YwN entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->Ych C root start Yi1 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition YaEw:N:=154000000000000000000.
Definition YaEy:N:=2058489716136612.
Lemma storage_row_checked:match entry_rate YaEw with Some n=>n=?YaEy|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YoE {F} C root(start:state 64 F)q z p n:reached root start q z ->Ych C root start p n ->Ych C q z p n.
Proof. intros At P s Re M H;exact(P s(Yn _ _ _ _ _ _ At Re)M H). Qed.
 
Theorem YdZW:covered_starts(fun _ _ s0 k=>Ych YaEw QG.entry_call(set_clock k s0)Yi1 YaEy).
Proof.
refine(Yb9 _ _ _ decoder_capped);intros input ctxt s0 k D.
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)YaEw _ _ Q).
intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qws.

Module Q5l.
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

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition accounts_at {F}(b:state 64 F):=has_heap b /\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yaj b tx 16 acc /\Yaj b acc 24 c /\w2n c<=2097152.
Section Pointwise.
Context {F:Type}.
Variable C:N.
Lemma YPG(D:N)(s:state 64 F)p b:C<=D ->floor_ok p=true ->mapped s ->has_heap s ->Yga C s p b ->Yga D s p b.
Proof.
intros Le Ok M H P r t k E Nt W;destruct(P r t k E Nt W)as(X & Y);split;[|exact Y].
unfold owed in *;destruct(resumes r)eqn:R;[pose proof(proj1(Yip p s t r Ok M H E R));replace D with(C+(D-C))by lia;nia|nia].
Qed.
End Pointwise.
Definition account_loop:prog 64:=While(YalA(strlit "i")(strlit "cap"))Ydw.
Definition YL3 tail:N:=YI Yro+(YI Yamd+(YI Y2A+(YI YazB+
(1+((YI account_loop+(YI account_loop+account_row_price)*2097152)+tail))))).
Lemma Yd69:floor_ok Ydw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd7A:YazB=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq account_loop YbX).
Proof. reflexivity. Qed.
Local Opaque Ydw YbX source_work.
Lemma Yfdr {F}(z:state 64 F)tx acc v:FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yaj z tx 16 acc ->eval z YceG=Some v ->v=ValWord acc.
Proof.
intros Ts(Ds & Gs)V;unfold YceG in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Gs.
change(n2w 16+n2w 0)%w with(n2w 16:word 64)in V;rewrite Gs in V;injection V as <-;reflexivity.
Qed.
 
Theorem builder_paid {F}(C:N)(s:state 64 F)tail:mapped s ->accounts_at s ->
(forall z,reached Yro s YbX z ->mapped z ->has_heap z ->Yga C z YbX tail) ->
Yga C s Yro(YL3 tail).
Proof.
intros M(H & tx & acc & m & Ts & Slot & Cell & Le)Tail;unfold YL3.
pose proof(reached_root Yro s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YI Yro)with(YI(Dec(strlit "idx")One(Var Global(strlit "bal_index"))Yamd))by(rewrite <-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in *;unfold Yamd in *.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(Yfdr y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in *.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yaj z acc 24 m)by exact Cell.
replace(YI Y2A)with(YI(Dec(strlit "cap")One(Yccx(strlit "aw"))YazB))by(rewrite <-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-* at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YYq z _ acc m c Az Cz Vc)as ->.
rewrite Yd7A in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as <-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in * end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Yacf C u _ _ _(count_rounds C Yro s u(strlit "i")(strlit "cap")Ydw account_row_price m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(YFS C _ _ _ _ Yd69(Yfu _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+ unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+ apply N.add_le_mono_l,N.mul_le_mono_l;exact Le.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbX)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End Q5l.

Module QbkD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QkM QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG Qayc.
Import QbJ Qcg QiW Qat4 Qbfh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yay1(p:prog 64):bool:=match p with Dec k _(Var Global g)_=>bool_decide(k=strlit "idx") &&bool_decide(g=strlit "bal_index")|_=>false end.
Example top_scope:
forallb(YaE Yay1 YwL)(functions guestAst)=true /\
match Yro with Dec _ _ _ q=>excludes_site Yay1 YwL q|_=>false end=true.
Proof. split;vm_compute;reflexivity. Qed.
Example top_merge_cut:
forallb(cut_entry merge_mark Yay1 YwL)(functions guestAst)=true /\
Ye0 merge_mark Yay1 YwL Yar=true /\
Ye0 merge_mark Yay1 YwL Yro=false /\
YeS merge_mark Yar=[Ybk;Ybk;Ybk;Ybk].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_cut:
forallb(cut_entry YayT Yay1 YwL)(functions guestAst)=true /\
Ye0 YayT Yay1 YwL sys_body=true /\
Ye0 YayT Yay1 YwL Yro=false /\
YeS YayT sys_body=[YeX;YeX].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_tail:exists q,YeX=Seq Ybk q /\excludes_site Yay1 YwL q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq YbG q /\excludes_site Yay1 YwL q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_marked:Yay1 Yro=true.
Proof. vm_compute;reflexivity. Qed.
Example top_site_marks:Yay1 Ybk=false /\Yay1 YbG=false /\Yay1 YeX=false.
Proof. repeat split;reflexivity. Qed.
Example Yfex:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yro,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yro excludes_site YeX.
Lemma Yhih {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Lemma no_top {F}(s u:state 64 F)p:code s=Yi ->excludes_site Yay1 YwL p=true ->reached p s Yro u ->False.
Proof. intros C E R;pose proof(YaT _ _(proj1 top_scope)p s _ u C E R)as Bad;rewrite top_marked in Bad;discriminate Bad. Qed.
Example top_unfold:exists sh e q,Yro=Dec(strlit "idx")sh e q /\excludes_site Yay1 YwL q=true.
Proof. do 3 eexists;split;[vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Lemma Ylzr {F}(z st:state 64 F):code z=Yi ->reached Yro z Yro st ->st=z.
Proof.
intros C R;destruct top_unfold as(sh & e & q & E & X);rewrite E in R at 1;destruct(Yajh _ _ _ _ _ _ _ R)as[(_ & S)|(v & V & _ & R1)];[exact S|].
exfalso;exact(no_top(set_var(strlit "idx")v z)st q C X R1).
Qed.
 
Lemma Yhij {F}(inc st:state 64 F):code inc=Yi ->reached Ybk inc Yro st ->
exists b,reached Ybk inc YbG b /\Yl b=Yl inc /\Yl st=Yl b.
Proof.
intros Ci Path;destruct top_site_marks as(N1 & N2 & _).
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(Yro=Ybk)in E;rewrite <-E in N1;rewrite top_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=Yi)by exact Ci.
destruct top_incorporation_split as(q & Sq & Xq).
assert(Enter:reached Ybk inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))as Build.
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(Yhih _ _ _ Cb Et)Xq Later). }
destruct(YTf _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(Yro=YbG)in E;rewrite <-E in N2;rewrite top_marked in N2;discriminate N2. }
assert(E2:body2=Yro).
{ unfold lookup_code in L2;rewrite Cb,Yfex in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
subst body2;exists b;split;[exact Build|split;[reflexivity|]].
rewrite(Ylzr(set_locals ls2(dec_clock b))st Cb In4);reflexivity.
Qed.
Theorem Ybom {F}(sys st:state 64 F):code sys=Yi ->reached Yar sys Yro st ->
exists inc b,reached Yar sys Ybk inc /\reached Ybk inc YbG b /\Yl b=Yl inc /\Yl st=Yl b.
Proof.
intros C R;destruct top_merge_cut as(Closed & Root & Bad & Only).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Ybk)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(Yhij inc st(YN _ _ C _ _ Seen)Path)as(b & A);exists inc,b;exact(conj Seen A).
Qed.
Theorem Ydb1 {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys Yro st ->
exists inc b,reached sys_body sys YeX inc /\reached Ybk inc YbG b /\Yl b=Yl inc /\Yl st=Yl b.
Proof.
intros C R;destruct top_sys_cut as(Closed & Root & Bad & Only).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeX)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct top_sys_tail as(q & Eq & Xq);pose proof(proj2(proj2 top_site_marks))as N3.
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[In1b|(t & Et & Later)]].
{ exfalso;pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(Yhih _ _ _ Ci Et)Xq Later). }
destruct(Yhij inc st Ci In1b)as(b & A);exists inc,b;exact(conj Seen A).
Qed.
End QbkD.

Module QbdZ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem Yjkt input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YaPs start lower ->
forall sys(z:S),reached QG.entry_call start Yar sys ->reached Yar sys YbX z ->lower+1<=clock z ->YcU3(lower+1)z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Yd1E sys z(YN _ _(proj1 M)_ _ Root)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3;pose proof(YaH _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(YIq input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:YdZ start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(YaAq start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YadI out start sys o inc inc bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(YhQQ out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx & msg & fence & first & h0 & outer & sources & Dir & (owns & Tabs & Cover) & All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work)). }
exact(YgdR start z1 bs tx msg fence first owns h0 outer sources(lower+1)M
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Route(Yn _ _ _ _ _ _ Build Tail)))Tabs Cover Dir All).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YbAg:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->YaOW z).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys z Root At.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YgdW 1 z(Yjkt input ctxt s0(k+1)0 D U1 P1 Scans(YhN 1 sys) (YhN 1 z)
(You 1 _ _ _ _ Root) (You 1 _ _ _ _ At) (N.le_add_l _ _))).
Qed.
End Facts.
End QbdZ.

Module Qbhe.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi QbkC Qayc Q7g.
Import QMQ.
Import finite_map.
Import panSem panProps.
Import Q5l QaF QaI Qae QbdZ Qh4 QaS.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import finite_map.
Import panSem panProps.
Import Q5l QaF QaI Qae QbdZ Qh4 QaS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YgxF(b:S)bs tx msg fence first owns:YZ b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp & old & fresh & warm & Hp & _ & Top & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(Yz6 _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(Yaj b tx 16(Yv r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(YcaY b hp r Rr)as(c & Cc & Dc & Le).
exists tx,(Yv r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Theorem YhvZ input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YaPs start lower ->
forall sys inc(b:S),reached QG.entry_call start Yar sys ->reached Yar sys Ybk inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->lower+1<=clock inc ->accounts_at b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
destruct(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work))
as(tx & log & buf & cell0 & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & hp0 & registry & oldRegions & private & Inner &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Input).
exact(YgxF b _ _ _ _ _ _(proj1(proj1 Input))).
Qed.
Lemma Yd8c {F}(c:N)(b:state 64 F):accounts_at(YhN c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YccS:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys Ybk inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->accounts_at b).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(Yd8c 1 b(YhvZ input ctxt s0(k+1)0 D Scans(YhN 1 sys)(YhN 1 inc)(YhN 1 b)
(You 1 _ _ _ _ Root) (You 1 _ _ _ _ Route) (You 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End Qbhe.

Module Qa2v.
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

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf Q5l QbkD QbdZ Qbhe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Lemma YaSY {F}(b s:state 64 F):Yl s=Yl b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(Yl s));rewrite E;exact H. Qed.
Definition Yd2v:N:=200000000000000000000.
Definition Ydk5:N:=Eval vm_compute in YL3(Ybz1 YaEy).
Lemma YhRc:YL3(Ybz1 YaEy)=Ydk5.
Proof. vm_cast_no_check(eq_refl Ydk5). Qed.


Example builder_floor:floor_ok Yro=true.
Proof. vm_compute;reflexivity. Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YlAD:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych Yd2v Yar sys(Yh guestFn_update_builder_from_tx)Ydk5).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YccS Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)YdZW)))).
intros input ctxt s0 k(Facts & Accounts & Joint & Rate)sys Root s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga Yd2v s Yro Ydk5).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(YPG YaEw);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-YhRc;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;apply YfdE;[exact Mz|exact Hz|exact(Joint sys z Root(Yn _ _ _ _ _ _ At Rz))|].
exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qa2v.

Module QdRl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import Qo2 QasG Qayc Qat4.
Import Qbfh Qbkz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_seed_cut:
forallb(cut_entry YayT Yao5 YaFE)(functions guestAst)=true /\
Ye0 YayT Yao5 YaFE sys_body=true /\
Ye0 YayT Yao5 YaFE merge_program=false /\
YeS YayT sys_body=[YeX;YeX].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_seed_tail:exists q,YeX=Seq Ybk q /\excludes_site Yao5 YaFE q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example then_mark_unseeded:Yao5 YeX=false.
Proof. reflexivity. Qed.
Local Opaque merge_program excludes_site YeX.
Lemma YjE4 {F}(inc s:state 64 F):code inc=Yi ->reached Ybk inc merge_program s ->
exists b final,reached Ybk inc YbG b /\
Yl b=Yl inc /\evaluate(YbG,b)=(None,final) /\
reached Ybk inc merge_program s /\Yl s=Yl final /\clock s<=clock final.
Proof.
intros Ci Path;destruct seed_site_marks as(_ & N1 & N2).
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(merge_program=Ybk)in E;rewrite <-E in N1;rewrite merge_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=Yi)by exact Ci.
assert(Enter:reached Ybk inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached Ybk inc YbG b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
{ exfalso;pose proof(YaT _ _(proj1 builder_unmarked)_ b _ s Cb(proj2 builder_unmarked)In3)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
assert(Ct:code t=Yi)by exact(none_code _ _ _ Cb Et).
pose proof(reached_child _ _ _ _ _ _ Enter(seq_right_run _ _ _ _ Et))as Go.
destruct(seq_head _ _ _ _ _ Later)as[(E & _)|[In4|(y & Ey & Last)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
2:{ exfalso;pose proof(YaT _ _(proj1 seed_scope)_ y _ s(none_code _ _ _ Ct Ey) (proj2 seed_scope)Last)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
pose proof(reached_child _ _ _ _ _ _ Go(seq_left_run _ _ _))as AtMerge.
pose proof(Yn _ _ _ _ _ _ AtMerge In4)as Whole.
destruct(YTf _ _ _ _ _ In4)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In5)].
{ exfalso;change(merge_program=Y51)in E;rewrite <-E in N2;rewrite merge_marked in N2;discriminate N2. }
assert(E2:body2=merge_program).
{ unfold lookup_code in L2;rewrite Ct,merge_root_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
subst body2.
assert(s=set_locals ls2(dec_clock t))as Es.
{ exact(YgoK(set_locals ls2(dec_clock t))s Ct In5). }
exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|split;[exact Whole|]]]].
rewrite Es;split;[reflexivity|change(clock t-1<=clock t);lia].
Qed.
Theorem YltO {F}(sys s:state 64 F):code sys=Yi ->reached sys_body sys merge_program s ->
exists inc b final,reached sys_body sys YeX inc /\reached Ybk inc YbG b /\
Yl b=Yl inc /\evaluate(YbG,b)=(None,final) /\
reached Ybk inc merge_program s /\Yl s=Yl final /\clock s<=clock final.
Proof.
intros C R;destruct sys_seed_cut as(Closed & Root & Bad & Only).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeX)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct sys_seed_tail as(q & Eq & Xq).
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[In1b|(t & Et & Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E,<-Eq,then_mark_unseeded in Bad1;discriminate Bad1. }
2:{ exfalso;assert(Ct:code t=Yi)by exact(YN _ _ Ci _ _(reached_child _ _ _ _ _ _(reached_root(Seq Ybk Skip)inc)(seq_right_run _ _ _ _ Et))).
pose proof(YaT _ _(proj1 seed_scope)_ t _ s Ct Xq Later)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
destruct(YjE4 inc s Ci In1b)as(b & final & A);exists inc,b,final;exact(conj Seen A).
Qed.
End QdRl.

Module QdRm.




Import Classical.
Import Ast HostMemory.

Import QAr QmW QbF0 QM2 QGl Qmb QLh Qtb Qwk Q1P QM4 QQr QXF QJa Qyb QYH QnZ QYG QYQ QEu QZF QRo QN8 QQc QJF QNm QRn QPR QRq QRZ QRC QlL QOM QPX QSe QPw QOi QNy QRI QRD QSs QSW QSt QRy QPU QRp Qtr QEY QBy QVM QTd QOl QOq QSo QUU QVr QVF QM6 QWc Qol Qvy QNt QWU QYK QDU QIY QVw QVp QTt QY5 Qkg QLK QU6 QXw QWT QjH QYw QYZ QU7 QLD QW3 QY6 QYn QZV QwL QDN QZD QBR QYl QVT QTB QDp QCT QPV QKp QZQ Q0s QUf QvH Qh5 QXG QQ3 Qnt Q1L Q0X QKN QIr Q1X QK4 Qvr QYd QPl QVU QL2 Qnu QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy QRu QDM QS6 Qv3 QJz Q0g QUl QVf QY2 Q0r QhK QhC QgD QAv QY7 QWd QAy QP5 QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QMN Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR QKB QZ7.

Import Q2Z Q3e QM7 Q0f QCv Qs2 QCm Qs0 Q3l Q2t Q1T QRP QQ0 QOH Q2b QBS QMJ QSY QMq QuT QNo QQR QVg QQ5 Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QRh QOS QPm QHq QV5 QIy QD6 QrE Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d QG8 Q2U QayP.
Import SourceSemantics.
Import finite_map.
Import Qpi Q5e Q3T QPi QDS QrA QakP QTJ QTU QT4 QUC Qals Q4D QF6 QXu Qs5 QFL QQq Qti QwR QakA Q23 Qala QaiQ QBA QakQ QajT Qzl QYj QUh QFe QWF QXE QakB Qmy Q6e QuL Qme QmE QmG QsR QuM QwW QHY QLC Q7t QajA QwH Q2i QagC Q2w Q0N Qak1 Qah6 QZa Qvx Q1D QHa Q1g Q27 QIC Q2V Q4p Q4q Q5B QJ1 Q1h QYM QYB Qaas Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF QMs QmM QPv QOV QPI Qtc QPJ QxJ QJ0 QNv QPp QP0 QPK QQz QQo QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qaoc Qani Qaec QGK QKv Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QBo QUQ Q7F QamJ QaaM Q7T Q5m Qapy QaqI Qqq QIJ QNn QSp QSB QO7 QarI QPj QRU QRf QS5 QUT Qao6 QagD QDf QLZ QarK Qasg QXW Q94 QadL Qag8 Q0O Qaad QafY Qapl Q75 Qaqh Qac1 Qalt Qagu QaQY QaQl QaRJ QaRA Qaym Qk2 QaOB QaJK Q3n QapV Qazj QaHT Q21 QaDm QaQ1 QaJI QaJJ QaII QaNS Q9o QaC2 QasJ QaHV QaDK QaCc QV0 Qg1 QRB Qiz QSS QJW Q51 Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QaDd QaKt QaPK Qpn Q34 Q4Y Q4r Q0c Q5b Qaat Q9b QaKz Qamo QXN QaNj QaRL QaO5 QaQs QaMP Qanc QaRM QanT QabY QOY QYV QR4 Qafc Qaft QaeI QMS QNk QOP QFl QsH QNH Qasd Qapk Qagc Qavq QavH QatH Qav3 Qawh Qazh QawE QayI Qav1 QazC QazY Qavi QatI Qaz1 Q80 QazX QaBU QaCB QayK QaAL QayJ QaAx QaDj QaK6 QaPM QaPN QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm Qas7 QQh QA4 QFT QagF Qaw1 Qazk QanY QajU QaUv QaWN QaQ3 QaMS QaMJ QaKc QaKw Q6N QatJ QaAi Qaqr QaE0 QamW QaLf QaPR QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import words alignment.
Import QyA QNM Qakc QaAG QaAH QaGi QaEl Q85 QaRl QaoG Q8B QaQO QaP9.
Import Base.
Import Qa9w Qv9 QWn Qawp Qbf6 Qbpk Q8q Q4N Qbz5 QaCi Qava QaJM QhX QaZ0 QaPa QacD Qa5p QbnH QaBI Qbf8 Qbpd QbD7 QaF7 QbD8 QbxD QbAH QbLj Qwq QbHW QbHX QbuT QbHQ Q67 Qaby Qaqn Qagh Q6o Q6c Q6T Qaf0 Q9m Qahb Q7R Q57 QW8 QagG QsJ Qadv Qapb QapE QaeK Qahn Qah8 QVl Qapp QaoM QagH QaqO Qapq QapF QakO QKy Q9N QaoW Q9k Qaqm Qapd Qaqs Qaqt Qakd QaeL Qabs QZp Q7u QadP Qajb QakD Qake Qaff QKj Qahg QmD Q8I Qadg Qakf Q7v Qaci Qanb QapW QapA Qao7 Qad4 Qgk QqR QZx QZJ QBH QajC Q2J QZK QDD QapU Q8o Qafu Qadh QHs Qanv Qapz Qwl QaqL Qapm QTv Q4U QaeH Qalp QGp Q16 QKr Qaj9 QaoJ Qaqu QPd Qao9 QaqQ QaqR QaqS QLH QPq Qzu Qaep Qalr QJX QpH QOW QanP Qanu QMi Qakx Qapn QafZ Qahl QaiA QahR QajQ Qx0 Qtl QanR Qaa1 QaoV QakN QOb QCd QagT QamH Qao8 Qaql Q3m QaqK Q28 QvB QzE Qq3 Qty QJ6 QDr QsL QLM QG1 QBh QLm QKQ QLB Q4H QXM QXj QI7 Q3S QFq QI9 QapB Qaqj Qaqk QNj QMu QN9 QHU Qatn Qate QRY QQg QRl QCt QNJ QI8 Qwx Qxw QA0 QBs Qui QDX Qato Qap7 Qaho Q3j Qarp Qat0 Q98 QawT QjB QCy QjN Qkj QFx QVs Qyu Q3v Qwd Qjn QY3 Qaxz Qaxb Qaxc QayD Q2l Qaxw Q4B Qavg Qau3 QlV Qr2 Qax9 Qax8 QaxA Q2E Qazs QVx Q36 QQZ Q7E QlC QMH QNe QanZ Qaoi Qaoj Qxz Qw2 QafE Q7N Q4F QafF Qafl QanL Qafa QaeB Qaj2 Qan7 QanM Qam2 Qzw Qanr Qzt Qanq Qzs Qanp QyK Qai1 Qan8 QaaO Q7r Q8w QaiL QalI Qalf Qaly Qamz Qale Qajx Qam3 QaaV QafG Q5v Qah3 QaaF QagA Qan9 Qahw Qak0 Qalg Qam4 Qais Qah2 Q8z QalJ Qaoa Qaj3 QaAF QZs QZC Qaj1 Qxm Qarw QPy QM3 QMG QAf QhJ QQ8 QKw Qabt QxG QPe Q9X QaaS Q5T QiN QZc QOm QBZ Q6Q Q9W Qnl Q4K QdY Q1m Qn5 Q97 QB0 QC6 QO6 Q3B QXt QadB Qaai QacF Qacl QZ4 QXv QVj Q8t QadE QKo Q7H QY0 Q7o Qaaj Qaak Qaal Q9U QaaP QQs Qacq QacL Qac9 Qado QadD QLP Q41 QBE Q1F Q1O QUB QaeM QE6 QFU QLO QJR QFV QNL Q33 Q4C QDH Q8Z QEv QSU QEA Qadk QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm Q0Q QagO QL9 QaaB Q7b Qaeu Q2O Qahq Qahj Qahk QagP QtE Qahr QYb QW2 QZg QWv QJh QAV QrW QXa Q9V QHN Qy7 QHM QO2 Qxx QpM QMk QMC Q8x Q2q QLr QHv QkY QG0 QD7 Qmq Qex QJZ QfX Qxv Qp0 QqF QtV Qut QqD QpK QNK QUS QzF Q9w QTx QCx Qaag QOU Q6d Qab0 QabA QabK QabL Q6q QzR Qmj Qid Qqs Qv6 Qj3 Qri QAe Qsy QtN QAX QBi QnL QAx Qqi QsY QCu QBP QAR QoL QtZ QAM QBJ QBD Qe0 QD4 Qzh QEV QFn QFg Qwg QFh QjR Qgx QzG QoB QkZ QCS Qpd QCe Qy8 QEI QK6 QH1 QLI Q29 QNx QDb Q0M Qtk QuJ QqE QDs Qxn Qpc QKC Qyj Q3I QBx Qyt Qkz QkE Qyp Qod Qq6 Q4z QW6 QXA QvA QkM Q5A QpT Q5z Q6B QPo QUo Qdn Q4G Q7i QUz QxP Qb6 Qf2 QFm Qdx Qu6 QA7 Qrp Q6b QaeG QU4 Q77 QiG Qr7 Qfb QAz Qvj MessageFields QL6 QVC QJp QJY QOd QU5 QA2 QJg QJo Qae3 QZd QAI Q37 QHo QRg QQQ QI4 QGu QSC QMz QBq QOG QMD QyP QHr Qafh Qyh QTM QUc Qafi Q9q Q9r QLs Q9x QQl QUY Qac3 QacE QsS Qagj QQt QeJ Qt3 QHg QHm QGN QJx QIS QlM QXb QZL QZY Qaf1 QPC Qx9 QVa QBw Qahs QahY QBL Qaib QaiI Qajt Qajg Qaju Qajv Qajw QTW QCr QEB QR0 QKR Qabg Qajp Qakb Qagf QaiM QagB QyW QVD QUN QGC Qpu QN4 QHe QLN QakW QGv QakX QFR Qah7 QJq QXi Qkw QO4 QEU Q0x Q2M QZI QOX Q2k QNq Q3c Q1i QXC QXk QBa QvX Qrd QwK QH6 Qun Qs4 QBM QBN QFP QHl QkS Qyd QHG QJ5 QAA QwQ Qq1 Qv5 QrV QDt QZo QLG Q15 QIe QJm Q2X QRS Qmo Q3s QXZ Q3i QwF QZf Q3C QXO QLw QSA QBm QKd Q1k QO3 QQX Qma QT2 QUi QQ4 QUr QQY QzD QAj QsG QAB QuE Q7Q QoJ Qp2 QWo QXP QyZ Qpf QOf Qaij Qaqi QYk QT7 QahF QR5 Q9y QTh Qr1 QxF Qamb Qam0 Qtj QabO QapL QabQ QapJ QWy QV2 QRe QapM Q8r QaqT QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QqM Qjz Q9B Q3t QaoF QKb QK7 Qkh Qy9 QE7 QxQ Q2a Qxu Qke Qp1 QYm Q5E QrT Qwh QuN QLx QVS QFj Qjf Qsg Que QVG QuH Q2Q QSV QxX QyH QWY QQy Qrq QoH Qm7 Qhk Q5u Qsb QpV QsK QeR QfY QnA QkW QVO Qi7 Qfq QjY Qj9 QZO QEZ QJt QUJ QLW Q2D Q5F Q5H Qor Qzy QPf QZP Qzr QRc QMB QVb Q5Z QaoQ Q8c QUt QaoP Qajm Qaru Qwe Q1C QCJ QarS Qyf QHd QGL QYs QMl QYW QZb QA5 QyS Q0d Qft QmN QOk QLi Qyc Qns QZ0 Q4i Qqv QT8 QQk QUP QUX QFs QfU QEM Q0v Qaau QMt Qn4 QOO QYN QsF QAg QnG Qabx QU9 QpO QkX Qhz QzA Q7j Qamm Q7q QTF Qary QaoO Qar8 QalS Qaqx Ql4 Q7W Q58 Q2p Qab5 Qaip QafQ QafR Qs9 QJ8 Qap2 Qaps Qada Q8i QadU QTz Q9E Qf7 Qm4 QKc QalU QOg Qams QTV QarV QarW Qarx Qacw QQ9 Qpb Qvk QTm Qai0 QaqU Qapt QarX QapI QalV Qafz Q6g Q45 Qb9 QGm QaqC QafS Q6i QakJ QaeU Q8N QalH Q2r QP7 QlB Q42 QPx Q7K Q0R Q69 Qqw QIp Qni Qaay Q9z QNA Qgn QWX Q4V Q9e Qaaz QaaA QaaQ Q44 Q79 Q43 Qfc Qre Qm3 QEw QmC QGF QqQ Qv8 Q68 QBO Qo9 Qic Q9Q Q6u QZe Q4M Q8U QOC Qov.

Import QOv Q9S Qaa2 Q63 Q6E QAo Q9T Q7a Q8J QMn Qis QRa QaaT QQv QPa QS7 QDK QBk QoF QRb QDh Qlb QiB Qf1 QGj QjF QcP Qkt QfF QiY Qer Qjg Qi6 QjP QdX Qh9 QsM QoK QsI RunInvCont Qnv QsP QhS QrS QCY QzX QDI QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf QvL Qxk QfT Qzq QfI QCb QA8 QBp QBK Qww Qtg Qt2 QtD Qs1 Qss Qrv QxU Ql8 QBt QCG QpR QCl QBU QhG Qvc Qt4 QBB QFz QDg QFE Qse Qw3 QBn QCi QCV QFi Qdr QgZ Qrm QnN Qoe Qks Qmn Qyg Quv Qwn Qs6 Qwt QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1 QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP QDY QE8 QD1 Qi9 QzB QFu QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qht Qe4 Qkb QE9 QC0 Qrw Qym QAp QrB QoD QBX QC5 Qrc QqY Qx8 QBj QsQ QAn QAY QuB QBv QF4 QgJ QtX QF5 Qm8 QFA QuF Qij QF2 QGD QGR QGA QHI QIl QHb QHQ QHS QIm QHT QID Qmv QIN QHR QIk QIw Qmh QHE QHD QIj QiX QiZ QbP Qj4 QGz QeS QmZ QhP Qhp Qll Qio Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1 Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx QGE QGM QGY QkI QGQ QHn QIx QH2 QIL QhL QfD Qc2 QcQ QmU Qf0 QhD Qne QpF QpQ Qi3 Qm6 QkP QrY Qq2 QzS Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi QJb QI2 QId Qx4 QxL QIE QIM QHp QGS QoM QIF QhZ Qwm QtR QJc QH3 QHh QGq QGd QFD QEL QFS QrR QnH QDR QzV Qzp QGc Qwi QH0 QhQ QmR QxH Qoy QAq QEG QHC QH9 Qu8 QvO Qvn QC9 QHc QiM QJd Qud Qlm QtH Qq8 QyO QBI QBV QBW QB4 QBC QBu QJi Qw0 Qwb QvF QsU QEg QJr QI3 Qpw Qn3 Qp3 QIO QDe QED QIG QJG Qwc QGt Qnp QAP QEh QFa QFI QlG QtL QCg Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect QJH QJs QHO Qny QpA Quq Qso QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa QJk QGX QtW QFF QJj Qyq QI1 QIt QJI QyI QJA QJJ QH5 QJT QDo QJU QJK QkK QnO Qra QlN QkN Qo2 QyX Qik Qdl QjK QbY QnW Qqa QCL QJL QFB QEK Qy3 QGT QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr QLV QG5 QLn QFG QIv QIc QIT QGZ Qu7 QCQ Qcd QKl QH4 Qie QD5 QGf QCw QzJ QLc QuG QBY QLk QxW QFy QwO Ql2 QLJ QEF QMV QEb QJB QDl QFW Qoi QLb QMO QNh QNz QJ7 QHP QGG Qx2 QF7 QMm QNU QFN QNc Qli QLt QNd QNV QG4 QrK QNl QkQ QnD Qjo QOB QN2 QNN QNE Qr3 Qsj QOD QzN QJl QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8 Qv2 QR7 Q6D QQO QQm Qbv Qc5 Qd1 QeL QOL Qbo QgR QGr QAC QjE Q4s Qjt Qgb Qd6 QG7 QbV QdE Qit Qiy QfZ Qkr Qa2 QdG Q9c Qn9 Qk9 QG9 QsO Q7k Qfi Qzz QacY Qnr Qabd QcE QcJ QCz Q6X QUq QacK QabP Qom SiteEm Qqo Qrf Qiq QjC Qj5 QlF QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF QrQ Qrr QrL Ql1 CoreSites3 QaX QpD QdP Qq9 Qln Qw6 Qw9 QnV QmX Qh7 QvK QAN Qpj Qhn Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn Qacs Qzo QOn QP1 QuS QoZ Qa3 QadS QcK QcZ QYc QIK QadG Qae5 Qaev Qaew QadF QaeN Qaex QBT QwM QacM QaeO QFK Qqk Qabj Qabk Qm5 QxN QP2 Qae6 QBc Qacr QmL QGO Qeg QGs Qqe Qup Qr9 Qkl Qch QcR QsD QOI QO5 QgW QyG QC3 Qfo QdC Qqj Q7L Qbg Qbr QOE QIP Q4O Q5R Qae4 QabN QafA QZz QafB Qaey QaeP Q1S Qxa QoX Qdy QrO Qsd Qld QQK QA3 Qadt QmV Qs8 Qoj QJM QJD Qou QvJ QKk QlA QnT QjZ QbD QKa QdQ QxT QvP Qgg QEy QML QbF Qow Qbw QbU QpY QCC Qkc QQ2 QB2 QagI Qky Qdu QbN QeO Qok QiT Qek Qox QyE QLA QaY QM0 Qoc QIh QX9 Qkp Qpp QtS Qj6 QAU Qags QwA QagY QOw QYE QpN Qyl Qjq QxC QLE Qvf Qro QPt Qu9 QPg Q2P QDF Qya Q2N QakU Qjb QRN Q8A Qarz Qasm Qia Qq7 QgS Qjp Qar7 QcW QzZ Qasi Qpa Qap QpG Qgw QarR Q7s QNG QZr QYT Qux Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU QkG QdW Qsu Qtz QeG QkT QoE QiU Qcl Qn1 Qet QlK QsB QmS QhH QkD QtK QkO Qkm QvT QuX Qwo Qys Qxs Qsc Qwz QxO QxA Qv4 Qyw Qyx Qyz QtC Qto Qvp Quy Qve Qvo Qvt QuW Qug Qvi QqP Qvh Qvs Qbp QoI QcL QnJ Qqx Ql3 QdN Qb8 Qk5 Qel QjM QjI QoT QmK QdS QhE Qcf QdO Qon Qru Qnq Qtv Qqd Qrs QtP Qj2 Qsr Qgf Quf Qpx Qca Qkf Qlg Qpz Qnz QlJ Qgt Qvb QpE QoW QvQ Qq5 QpU Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN QtF Qga Qji Qk7 QyQ QyR QFr Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT Qam5 QP6 QCk QN6 QaqA QaqV Qarg QalK QAD QkB QNB Q3w QuD Qjw Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm QapO Q6I QasF QPn QPF Qam1 QbQ QqV QPM Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QcC QvV Qgd Qur QtQ QtY QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi QPZ Qsa QO0 QvD QyL Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 Qnh QMf Qep Qano Qcc Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq Qy4 QmO Qul QoQ Qi0 Qum BBCopy Qgj QuQ QnE Qxc Quh Qk6 QhR QiF QbE Quc Qtw QxV Qw1 QxR Qsp QwU QuK QuZ QxY Qc6 Qlc Qmk Qy6 QyM Qzk QwV QwJ QwE QwG QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1 QTu QLS.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.

Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qax3 Qaw9 Qaws QVe Qafj QahM QJO QpB Qtp QJe Qaxa Q2j QLf QpZ Qo4 Qqh QZ3 Qagm QadW QSO Q9I Qalw Q5Y QGI Qan6 Qms Qaok QiK QNW Qzg Qap8 Qarh QZE Qcx Q7x Qaxy QUw Qps QXr Qasb Q7f Q8j QMw QaFs QaB5 QaBr Qlo QiW QC4 Q0z QT3 Qei Q0p QKU Qtn QZA Q0A QSj Q0B QNs QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qxe Qsw QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Q25 Qim Qbd Qby Qa0 QaU QaB Qb4 Qgh QKt QeH QF3 QQf QY1 Qdf QZT QZM QqA QTb Q0C QWJ QMv Q0D Qsf Q0e QZk QQH Q09 QWb QV9 QZ5 QLU Q1x Q08 QhV Q1Q QW0 QeC Qwp QrZ Qb0 Qam Qcw QaN QaW Qey QdT Qpv QPr Qbs Qc0 Qbi Qej Qdm Qly QaL QtO Qb7 QmI Qc1 QdD QjX Qav QCp QcV QbX QaI Qge QaD Qck Qh0 QXe Qn7 Qp5 QbI Qdj QKS Qba Qos Qb5 Qbn QiO QvC QqG QaS Qcu Qt6 Q1R Q2f Qlj Qbk Q0V Qem Qrk QOJ QYL Q0W QeE Qjc Qdc QX3 QhA Q17 QfS QPu QP9 Q1J QVy QOj QPA QYA Q3x Q3W Q4l QEm QsX Q4y QiI Qmu QjS Qrg QhW QVh QaDW QLR QZN QaQ QaE QvY Qavn QatM QET QOo Qaqa Q3X QRL Qapi Qvq Qab7 QaM7 QaGk Qapv Qec QOa QafC QaQb Q9R.
Import panProps.
Import QVY QAO QW5 QjG QNX QTK QU0 QdU QqU Qes QcX QDz Qn2 QeU QgC QjO Qd2 QFd QM8 QWD QuV Qnw Quo Qjj QdJ QnS QMy QAQ QzT QU8 QT5 Qzi QMP QbA QUv QWq QWr Qcb QKM QTL QHk QUW QlH QVL QUj QQD QQT QUE QSl QTY QRO QE4 QVV QWf QP8 QK0 Qbm QbW QaG QT0 QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm Q3d QPO QYS QYJ Qva Qc4 Qaf7 QahN QVX Q7e QIg QaqZ Qae Qcm Qab Qmd Qac4 Qasn Qap9 Qajk QZu QaqD Qar9 QacQ Q7c QRj Qrh QasE QWs QaT QME QaoR QabC QZl Qmr Q0S Qaj4 QuY Qf3 Qbl QNI QgA QsT Qgp Qyn QBG Q46 Qbx QMQ QLT QdM QZ QUD Q6w Qy0 Q6v QPz QBr Qa4 Qus QF9 QaR QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY Qi4 QaO Qbb Q6H QAS QeW QLg QqJ Qlq QNu QUF QKL QSF QzP Qax QaDa.

Import QxM QaGG Q1K Qbn6 QaXh QaPm Qaro Qg6 QtA Qag2 QaZe Qau QiH Qbod Qboe Qavo Qad9 QbEA Qbaf Qajl Q5X QaeJ QX6 Qajy Qk1 QaPz QtG QUZ Qdh Qlz QaOh.
Import QC7.OpusSystemCutRun.
Import QC7.OpusSystemCutLate.
Import QC7.OpusSystemCutExtTarget.
Import QC7.OpusSystemCutEntry.
Import QwV QwJ QwG QwE Qmk QYS QYJ QaAG Qgp QlH QahN QBG Qa18 Q7N QafE Qix Qyn Qeu QaE1 QaO Qa3o Q4F Qa5 Q3V QaR QiS Qdp QbE Qi4 QaXd QaVz QafF Qafl Qafa QaeB Qab QaqX QdM Qyo QY Qx6 QhO QuY QZl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qcb QNj Q7Z QaGE Q6h QaA QcH Qn8 QbM Qew Qas Qcj QT QU QdI Qb7 Qdh Qau QbC Qan QZ Qbj QaE Qaj QaN Qej Qvv QET Qb4 QQ QbZ QaQ Qa6 Qcs Qcy QQA Qai QcO QeG Qaf QJ Qac Qqh QeW QaT1 Qa1p Q7r QLg QOa QD3 QmO QAS Qec QkL Qlr Qlv QcU QcP Qcx Qcl Qft QcY Qaa QN Qaq Qar QG Qbh Qaz QaeJ Qrk QUZ QfG Qcg Qapv QbJ Qlz QcC Qsw QaDa Q1K Qab7 Q5X Qae QVX QaoG QIg QPO QZu Qta QqZ QgK QAt Qb9 QaJq QaVA Qa2a Qahu Qc6 QaWl QaR7 QaND QaTo QqJ Qxh Q8B Qlq Qmr Qye Qad Qa3p Qa2b QRj QEd Qf3 Qg6 Qn2 QKL QsT Qaaa QaQO QaP9 QaJr Qaxd QazO QazP Qa4I Qa3s QhW Qo7 QgA QLT QCo Qa4J QaZ Qbz QbR Qb2 QbH Qahh Qih QlT Qic QaQM Qa4K QaGk QbEg QaM7 Qa2c Qaqa QOo Qbaf QaOh.
Import QC7.OpusSystemCutRun.
Import QC7.OpusSystemCutLate.
Import QC7.OpusSystemCutBind.
Import QbsJ.OpusSystemCutAreaPublication.
Import QbBj.OpusSystemCutLaterReady.
Import QaRp.OpusSystemCutHistoryDriverTables.
Import QaRp.OpusSystemCutHistoryLaunchHeap.
Import QaZ.
Import panLang.
Import Qad7 QB8 QCo QeB Qa5p QbtY QanY Qxh Qa5D QfR.
Import QaRp.OpusSystemCutFirstScan.
Import QaRp.OpusSystemCutFirstSeed.
Import QaRp.OpusSystemCutFirstMark.
Import QC7.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qa7H QqW.
Local Definition scratchStart:N:=2952790016.
Theorem YiM8 input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret lo0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start YaW beacon ->Ya beacon(strlit "pl")pl ->
reached YaW beacon(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->
YkN(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->
YDI sys ->
Yb3 start high ->YcB sys bs ->
YhR sys(YcO(YhE sys)) ->
(forall w q,YaA sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs) ->
YrC sys bs ->sourceBase<=w2n lo0 ->
(forall key,FLOOKUP(globals sys)Ybz=Some(ValWord key) ->initialized_builder_tables sys lo0 key Yvp) ->
exists en,reached body sys YeX en /\QaBI.Ywa en bs.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry LowCache InitBlock LoLow Slab0.
assert(BufOrder:forall key,FLOOKUP(globals sys)Ybz=Some(ValWord key) ->forall w q,YaA sys w q ->YiD bs key q).
{ intros key _ w q Live c l Seg;left;exact(LowCache w q Live c l Seg). }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(YvR _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(YaH _ _ _ _ Hist);lia).
pose proof(YDa input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out /\Ya out(strlit "pl")pl /\
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route & Slot).
destruct(Ye9 _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o & Visit & Path).
exists o;split;[exact Visit|split].
- pose proof(YLz _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in *;rewrite <-Keep;exact Pl.
- exact(Yn _ _ _ _ _ _(Yd3 _ _ _ _ _ Path)Hist). }
destruct ToOut as(out & Out & PLName & To).
destruct(YqQ input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)
as(pl0 & _ & _ & _ & _ & Nib & Sponge & Pl0 & _).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as <-.
pose proof(Yn _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(YIv start sys bs arr Map(Qau.Yad _ _ _ D)Root Cache)as(v & prev & OldCache).
destruct(YcH _ _ _ U0 P0)as(U & P).
assert(SpongeBs:w2n YF<=w2n bs).
{ pose proof Prior as((_ & _ & PlBound & _) & _);lia. }
destruct(Yb0G input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)
as(after & launch & launched & child & head & before & mark & reservation & tx & log & buf & dir & floor & msg & fence & first & stop &
Log & Tail & Msg & At & Call & Active & Quiet & Group & Head & Seen & Output & Inc & Geometry & Room & Size & Tables & Catalog & (WarmHead & Reg) & Stack & Empty & Link & Recipient & Links & (ready & AtReady & HeadRows & HeadKeep & Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in *.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(Yb0M input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in HP,H;rewrite HP in H;injection H as <-;lia. }
destruct(Yb2h input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks & PreparedRows).
destruct(PreparedRows tx HP)as(Seed & PreTargets).
pose proof(Ycb sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_ & L1 & L2 & _);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Yb0(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L & Size0 & End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp & os & fs & ws & _ & _ & Cap & _ & _ & _ & Sz & Top & _).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y3x head bs msg owns Link Recipient Fit Area)as(Query & Initial & Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_ & _ & _ & _ & _ & _ & _ & (Low & _) & _).
destruct Geometry;lia. }
assert(ArrDir:w2n arr+128<=w2n dir).
{ pose proof Catalog as(_ & _ & _ & _ & _ & _ & _ & (Low & _) & _).
destruct Geometry;lia. }
pose proof Geometry as Geo.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs & _ & PL & _) & (idx & h & key & j & block & tab & _ & Sk & J & Cap & _ & KeyEnd & LogEnd & BoArr & _) & _).
destruct(YmH input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Addr).
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Addr in Sk;injection Sk as <-.
rewrite Log in J;injection J as <-.
assert(Journal:forall x,reached driver head Ycc x ->Ybt x log).
{ intros x Visit.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head Visit))))as Path.
destruct(YQs start out x sys _ _(proj1 Map)Out Path To)as(Name & Capacity).
unfold Ybt;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_ & _ & _ & _ & (_ & Name & _) & _).
destruct(Y5N input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia)U0 P0
(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf & IndexBound).
assert(OldIndex:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix) /\Yat(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd & _);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(Ytj sys hp ix b len(YaO sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- pose proof(LowCache v prev OldCache c count CacheSeg);lia. }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybz=Some(ValWord buf)).
{ rewrite(YTZ sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_ & _ & _ & _ & (_ & _ & _ & nib & K & _) & _).
assert(Nibble:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Out(Yn _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YF)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgB pl bo a ->Yfx region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & R & W).
assert(Cover:exists p len,region p len /\YA p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YF)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfx;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=YAP sys bs tx arr owns).
pose proof(Y10 sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YAW head bs tx msg fence first protected FullGroup)
(proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yb5 20 owns q ->Yb5 20 protected q).
{ intros q(FitQ & R);split;[exact FitQ|intros a X].
destruct(R a X)as(b & len & O & InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:YmD protected head).
{ intros ev Act;destruct(Target ev Act)as(pm & tgt & Size0 & L1 & L2 & Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbH bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(Yb0Q input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal
(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder
(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>
YGv bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead
(YGx bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal
(YGw bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0
(YGu bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D
(ex_intro _ out(conj Out(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))))
U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R))
(Y5u head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)
as(tailfin & x & TailRun & PrefixX & OnX & TimeX & PastX & _ & _ & (PassX & RootRows & (OldSegment & TxFields) & LiveX & PriorLoop) & Entry & Bands & Move & Fit & Source & Published & Iterator & FinishWarm & PacketBefore & Layout & Limits & AtArea & BuilderBound).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
assert(Min:sourceBase<=w2n YF)by(vm_compute;discriminate).
assert(Ord:Yah bs tx)by(unfold Yah;lia).
pose proof(Ycb sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YakK tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:YxE sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early & SizeC & EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_ & _ & _ & Write & _).
apply Write;intros i Off Alias;subst a;unfold YA in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
assert(BaseBs:sourceBase<=w2n bs)by lia.
pose proof(YN _ _(proj1 Map)_ _ Root)as CodeSys.
pose proof(Ycb sys tailfin before bs tx DriverRows Pub)as Whole.
destruct(YcUb sys bs BaseBs InitBlock)as(old0 & Rows0 & Ready0).
destruct(Yb1a sys bs arr BaseBs InitBlock)as(Based0 & tab0 & (Slot0 & Zero0 & _)).
assert(OuterEmpty:QaBI.Ywa before bs).
{ refine(Yc93 sys before bs tx _ old0 Rows0 Ready0 Whole _).
intros bw Cw;rewrite Slot0 in Cw;injection Cw as <-;exact Zero0. }
exists before;exact(conj Seen OuterEmpty).
Qed.
End QdRm.

Module QdRn.




Import Classical.
Import Ast HostMemory.

Import QAr QmW QbF0 QM2 QGl Qmb QLh Qtb Qwk Q1P QM4 QQr QXF QJa Qyb QYH QnZ QYG QYQ QEu QZF QRo QN8 QQc QJF QNm QRn QPR QRq QRZ QRC QlL QOM QPX QSe QPw QOi QNy QRI QRD QSs QSW QSt QRy QPU QRp Qtr QEY QBy QVM QTd QOl QOq QSo QUU QVr QVF QM6 QWc Qol Qvy QNt QWU QYK QDU QIY QVw QVp QTt QY5 Qkg QLK QU6 QXw QWT QjH QYw QYZ QU7 QLD QW3 QY6 QYn QZV QwL QDN QZD QBR QYl QVT QTB QDp QCT QPV QKp QZQ Q0s QUf QvH Qh5 QXG QQ3 Qnt Q1L Q0X QKN QIr Q1X QK4 Qvr QYd QPl QVU QL2 Qnu QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy QRu QDM QS6 Qv3 QJz Q0g QUl QVf QY2 Q0r QhK QhC QgD QAv QY7 QWd QAy QP5 QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QMN Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR QKB QZ7.

Import Q2Z Q3e QM7 Q0f QCv Qs2 QCm Qs0 Q3l Q2t Q1T QRP QQ0 QOH Q2b QBS QMJ QSY QMq QuT QNo QQR QVg QQ5 Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QRh QOS QPm QHq QV5 QIy QD6 QrE Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d QG8 Q2U QayP.
Import SourceSemantics.
Import finite_map.
Import Qpi Q5e Q3T QPi QDS QrA QakP QTJ QTU QT4 QUC Qals Q4D QF6 QXu Qs5 QFL QQq Qti QwR QakA Q23 Qala QaiQ QBA QakQ QajT Qzl QYj QUh QFe QWF QXE QakB Qmy Q6e QuL Qme QmE QmG QsR QuM QwW QHY QLC Q7t QajA QwH Q2i QagC Q2w Q0N Qak1 Qah6 QZa Qvx Q1D QHa Q1g Q27 QIC Q2V Q4p Q4q Q5B QJ1 Q1h QYM QYB Qaas Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF QMs QmM QPv QOV QPI Qtc QPJ QxJ QJ0 QNv QPp QP0 QPK QQz QQo QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qaoc Qani Qaec QGK QKv Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QBo QUQ Q7F QamJ QaaM Q7T Q5m Qapy QaqI Qqq QIJ QNn QSp QSB QO7 QarI QPj QRU QRf QS5 QUT Qao6 QagD QDf QLZ QarK Qasg QXW Q94 QadL Qag8 Q0O Qaad QafY Qapl Q75 Qaqh Qac1 Qalt Qagu QaQY QaQl QaRJ QaRA Qaym Qk2 QaOB QaJK Q3n QapV Qazj QaHT Q21 QaDm QaQ1 QaJI QaJJ QaII QaNS Q9o QaC2 QasJ QaHV QaDK QaCc QV0 Qg1 QRB Qiz QSS QJW Q51 Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QaDd QaKt QaPK Qpn Q34 Q4Y Q4r Q0c Q5b Qaat Q9b QaKz Qamo QXN QaNj QaRL QaO5 QaQs QaMP Qanc QaRM QanT QabY QOY QYV QR4 Qafc Qaft QaeI QMS QNk QOP QFl QsH QNH Qasd Qapk Qagc Qavq QavH QatH Qav3 Qawh Qazh QawE QayI Qav1 QazC QazY Qavi QatI Qaz1 Q80 QazX QaBU QaCB QayK QaAL QayJ QaAx QaDj QaK6 QaPM QaPN QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm Qas7 QQh QA4 QFT QagF Qaw1 Qazk QanY QajU QaUv QaWN QaQ3 QaMS QaMJ QaKc QaKw Q6N QatJ QaAi Qaqr QaE0 QamW QaLf QaPR QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import words alignment.
Import QyA QNM Qakc QaAG QaAH QaGi QaEl Q85 QaRl QaoG Q8B QaQO QaP9.
Import Base.
Import Qa9w Qv9 QWn Qawp Qbf6 Qbpk Q8q Q4N Qbz5 QaCi Qava QaJM QhX QaZ0 QaPa QacD Qa5p QbnH QaBI Qbf8 Qbpd QbD7 QaF7 QbD8 QbxD QbAH QbLj Qwq QbHW QbHX QbuT QbHQ Q67 Qaby Qaqn Qagh Q6o Q6c Q6T Qaf0 Q9m Qahb Q7R Q57 QW8 QagG QsJ Qadv Qapb QapE QaeK Qahn Qah8 QVl Qapp QaoM QagH QaqO Qapq QapF QakO QKy Q9N QaoW Q9k Qaqm Qapd Qaqs Qaqt Qakd QaeL Qabs QZp Q7u QadP Qajb QakD Qake Qaff QKj Qahg QmD Q8I Qadg Qakf Q7v Qaci Qanb QapW QapA Qao7 Qad4 Qgk QqR QZx QZJ QBH QajC Q2J QZK QDD QapU Q8o Qafu Qadh QHs Qanv Qapz Qwl QaqL Qapm QTv Q4U QaeH Qalp QGp Q16 QKr Qaj9 QaoJ Qaqu QPd Qao9 QaqQ QaqR QaqS QLH QPq Qzu Qaep Qalr QJX QpH QOW QanP Qanu QMi Qakx Qapn QafZ Qahl QaiA QahR QajQ Qx0 Qtl QanR Qaa1 QaoV QakN QOb QCd QagT QamH Qao8 Qaql Q3m QaqK Q28 QvB QzE Qq3 Qty QJ6 QDr QsL QLM QG1 QBh QLm QKQ QLB Q4H QXM QXj QI7 Q3S QFq QI9 QapB Qaqj Qaqk QNj QMu QN9 QHU Qatn Qate QRY QQg QRl QCt QNJ QI8 Qwx Qxw QA0 QBs Qui QDX Qato Qap7 Qaho Q3j Qarp Qat0 Q98 QawT QjB QCy QjN Qkj QFx QVs Qyu Q3v Qwd Qjn QY3 Qaxz Qaxb Qaxc QayD Q2l Qaxw Q4B Qavg Qau3 QlV Qr2 Qax9 Qax8 QaxA Q2E Qazs QVx Q36 QQZ Q7E QlC QMH QNe QanZ Qaoi Qaoj Qxz Qw2 QafE Q7N Q4F QafF Qafl QanL Qafa QaeB Qaj2 Qan7 QanM Qam2 Qzw Qanr Qzt Qanq Qzs Qanp QyK Qai1 Qan8 QaaO Q7r Q8w QaiL QalI Qalf Qaly Qamz Qale Qajx Qam3 QaaV QafG Q5v Qah3 QaaF QagA Qan9 Qahw Qak0 Qalg Qam4 Qais Qah2 Q8z QalJ Qaoa Qaj3 QaAF QZs QZC Qaj1 Qxm Qarw QPy QM3 QMG QAf QhJ QQ8 QKw Qabt QxG QPe Q9X QaaS Q5T QiN QZc QOm QBZ Q6Q Q9W Qnl Q4K QdY Q1m Qn5 Q97 QB0 QC6 QO6 Q3B QXt QadB Qaai QacF Qacl QZ4 QXv QVj Q8t QadE QKo Q7H QY0 Q7o Qaaj Qaak Qaal Q9U QaaP QQs Qacq QacL Qac9 Qado QadD QLP Q41 QBE Q1F Q1O QUB QaeM QE6 QFU QLO QJR QFV QNL Q33 Q4C QDH Q8Z QEv QSU QEA Qadk QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm Q0Q QagO QL9 QaaB Q7b Qaeu Q2O Qahq Qahj Qahk QagP QtE Qahr QYb QW2 QZg QWv QJh QAV QrW QXa Q9V QHN Qy7 QHM QO2 Qxx QpM QMk QMC Q8x Q2q QLr QHv QkY QG0 QD7 Qmq Qex QJZ QfX Qxv Qp0 QqF QtV Qut QqD QpK QNK QUS QzF Q9w QTx QCx Qaag QOU Q6d Qab0 QabA QabK QabL Q6q QzR Qmj Qid Qqs Qv6 Qj3 Qri QAe Qsy QtN QAX QBi QnL QAx Qqi QsY QCu QBP QAR QoL QtZ QAM QBJ QBD Qe0 QD4 Qzh QEV QFn QFg Qwg QFh QjR Qgx QzG QoB QkZ QCS Qpd QCe Qy8 QEI QK6 QH1 QLI Q29 QNx QDb Q0M Qtk QuJ QqE QDs Qxn Qpc QKC Qyj Q3I QBx Qyt Qkz QkE Qyp Qod Qq6 Q4z QW6 QXA QvA QkM Q5A QpT Q5z Q6B QPo QUo Qdn Q4G Q7i QUz QxP Qb6 Qf2 QFm Qdx Qu6 QA7 Qrp Q6b QaeG QU4 Q77 QiG Qr7 Qfb QAz Qvj MessageFields QL6 QVC QJp QJY QOd QU5 QA2 QJg QJo Qae3 QZd QAI Q37 QHo QRg QQQ QI4 QGu QSC QMz QBq QOG QMD QyP QHr Qafh Qyh QTM QUc Qafi Q9q Q9r QLs Q9x QQl QUY Qac3 QacE QsS Qagj QQt QeJ Qt3 QHg QHm QGN QJx QIS QlM QXb QZL QZY Qaf1 QPC Qx9 QVa QBw Qahs QahY QBL Qaib QaiI Qajt Qajg Qaju Qajv Qajw QTW QCr QEB QR0 QKR Qabg Qajp Qakb Qagf QaiM QagB QyW QVD QUN QGC Qpu QN4 QHe QLN QakW QGv QakX QFR Qah7 QJq QXi Qkw QO4 QEU Q0x Q2M QZI QOX Q2k QNq Q3c Q1i QXC QXk QBa QvX Qrd QwK QH6 Qun Qs4 QBM QBN QFP QHl QkS Qyd QHG QJ5 QAA QwQ Qq1 Qv5 QrV QDt QZo QLG Q15 QIe QJm Q2X QRS Qmo Q3s QXZ Q3i QwF QZf Q3C QXO QLw QSA QBm QKd Q1k QO3 QQX Qma QT2 QUi QQ4 QUr QQY QzD QAj QsG QAB QuE Q7Q QoJ Qp2 QWo QXP QyZ Qpf QOf Qaij Qaqi QYk QT7 QahF QR5 Q9y QTh Qr1 QxF Qamb Qam0 Qtj QabO QapL QabQ QapJ QWy QV2 QRe QapM Q8r QaqT QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QqM Qjz Q9B Q3t QaoF QKb QK7 Qkh Qy9 QE7 QxQ Q2a Qxu Qke Qp1 QYm Q5E QrT Qwh QuN QLx QVS QFj Qjf Qsg Que QVG QuH Q2Q QSV QxX QyH QWY QQy Qrq QoH Qm7 Qhk Q5u Qsb QpV QsK QeR QfY QnA QkW QVO Qi7 Qfq QjY Qj9 QZO QEZ QJt QUJ QLW Q2D Q5F Q5H Qor Qzy QPf QZP Qzr QRc QMB QVb Q5Z QaoQ Q8c QUt QaoP Qajm Qaru Qwe Q1C QCJ QarS Qyf QHd QGL QYs QMl QYW QZb QA5 QyS Q0d Qft QmN QOk QLi Qyc Qns QZ0 Q4i Qqv QT8 QQk QUP QUX QFs QfU QEM Q0v Qaau QMt Qn4 QOO QYN QsF QAg QnG Qabx QU9 QpO QkX Qhz QzA Q7j Qamm Q7q QTF Qary QaoO Qar8 QalS Qaqx Ql4 Q7W Q58 Q2p Qab5 Qaip QafQ QafR Qs9 QJ8 Qap2 Qaps Qada Q8i QadU QTz Q9E Qf7 Qm4 QKc QalU QOg Qams QTV QarV QarW Qarx Qacw QQ9 Qpb Qvk QTm Qai0 QaqU Qapt QarX QapI QalV Qafz Q6g Q45 Qb9 QGm QaqC QafS Q6i QakJ QaeU Q8N QalH Q2r QP7 QlB Q42 QPx Q7K Q0R Q69 Qqw QIp Qni Qaay Q9z QNA Qgn QWX Q4V Q9e Qaaz QaaA QaaQ Q44 Q79 Q43 Qfc Qre Qm3 QEw QmC QGF QqQ Qv8 Q68 QBO Qo9 Qic Q9Q Q6u QZe Q4M Q8U QOC Qov.

Import QOv Q9S Qaa2 Q63 Q6E QAo Q9T Q7a Q8J QMn Qis QRa QaaT QQv QPa QS7 QDK QBk QoF QRb QDh Qlb QiB Qf1 QGj QjF QcP Qkt QfF QiY Qer Qjg Qi6 QjP QdX Qh9 QsM QoK QsI RunInvCont Qnv QsP QhS QrS QCY QzX QDI QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf QvL Qxk QfT Qzq QfI QCb QA8 QBp QBK Qww Qtg Qt2 QtD Qs1 Qss Qrv QxU Ql8 QBt QCG QpR QCl QBU QhG Qvc Qt4 QBB QFz QDg QFE Qse Qw3 QBn QCi QCV QFi Qdr QgZ Qrm QnN Qoe Qks Qmn Qyg Quv Qwn Qs6 Qwt QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1 QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP QDY QE8 QD1 Qi9 QzB QFu QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qht Qe4 Qkb QE9 QC0 Qrw Qym QAp QrB QoD QBX QC5 Qrc QqY Qx8 QBj QsQ QAn QAY QuB QBv QF4 QgJ QtX QF5 Qm8 QFA QuF Qij QF2 QGD QGR QGA QHI QIl QHb QHQ QHS QIm QHT QID Qmv QIN QHR QIk QIw Qmh QHE QHD QIj QiX QiZ QbP Qj4 QGz QeS QmZ QhP Qhp Qll Qio Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1 Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx QGE QGM QGY QkI QGQ QHn QIx QH2 QIL QhL QfD Qc2 QcQ QmU Qf0 QhD Qne QpF QpQ Qi3 Qm6 QkP QrY Qq2 QzS Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi QJb QI2 QId Qx4 QxL QIE QIM QHp QGS QoM QIF QhZ Qwm QtR QJc QH3 QHh QGq QGd QFD QEL QFS QrR QnH QDR QzV Qzp QGc Qwi QH0 QhQ QmR QxH Qoy QAq QEG QHC QH9 Qu8 QvO Qvn QC9 QHc QiM QJd Qud Qlm QtH Qq8 QyO QBI QBV QBW QB4 QBC QBu QJi Qw0 Qwb QvF QsU QEg QJr QI3 Qpw Qn3 Qp3 QIO QDe QED QIG QJG Qwc QGt Qnp QAP QEh QFa QFI QlG QtL QCg Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect QJH QJs QHO Qny QpA Quq Qso QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa QJk QGX QtW QFF QJj Qyq QI1 QIt QJI QyI QJA QJJ QH5 QJT QDo QJU QJK QkK QnO Qra QlN QkN Qo2 QyX Qik Qdl QjK QbY QnW Qqa QCL QJL QFB QEK Qy3 QGT QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr QLV QG5 QLn QFG QIv QIc QIT QGZ Qu7 QCQ Qcd QKl QH4 Qie QD5 QGf QCw QzJ QLc QuG QBY QLk QxW QFy QwO Ql2 QLJ QEF QMV QEb QJB QDl QFW Qoi QLb QMO QNh QNz QJ7 QHP QGG Qx2 QF7 QMm QNU QFN QNc Qli QLt QNd QNV QG4 QrK QNl QkQ QnD Qjo QOB QN2 QNN QNE Qr3 Qsj QOD QzN QJl QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8 Qv2 QR7 Q6D QQO QQm Qbv Qc5 Qd1 QeL QOL Qbo QgR QGr QAC QjE Q4s Qjt Qgb Qd6 QG7 QbV QdE Qit Qiy QfZ Qkr Qa2 QdG Q9c Qn9 Qk9 QG9 QsO Q7k Qfi Qzz QacY Qnr Qabd QcE QcJ QCz Q6X QUq QacK QabP Qom SiteEm Qqo Qrf Qiq QjC Qj5 QlF QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF QrQ Qrr QrL Ql1 CoreSites3 QaX QpD QdP Qq9 Qln Qw6 Qw9 QnV QmX Qh7 QvK QAN Qpj Qhn Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn Qacs Qzo QOn QP1 QuS QoZ Qa3 QadS QcK QcZ QYc QIK QadG Qae5 Qaev Qaew QadF QaeN Qaex QBT QwM QacM QaeO QFK Qqk Qabj Qabk Qm5 QxN QP2 Qae6 QBc Qacr QmL QGO Qeg QGs Qqe Qup Qr9 Qkl Qch QcR QsD QOI QO5 QgW QyG QC3 Qfo QdC Qqj Q7L Qbg Qbr QOE QIP Q4O Q5R Qae4 QabN QafA QZz QafB Qaey QaeP Q1S Qxa QoX Qdy QrO Qsd Qld QQK QA3 Qadt QmV Qs8 Qoj QJM QJD Qou QvJ QKk QlA QnT QjZ QbD QKa QdQ QxT QvP Qgg QEy QML QbF Qow Qbw QbU QpY QCC Qkc QQ2 QB2 QagI Qky Qdu QbN QeO Qok QiT Qek Qox QyE QLA QaY QM0 Qoc QIh QX9 Qkp Qpp QtS Qj6 QAU Qags QwA QagY QOw QYE QpN Qyl Qjq QxC QLE Qvf Qro QPt Qu9 QPg Q2P QDF Qya Q2N QakU Qjb QRN Q8A Qarz Qasm Qia Qq7 QgS Qjp Qar7 QcW QzZ Qasi Qpa Qap QpG Qgw QarR Q7s QNG QZr QYT Qux Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU QkG QdW Qsu Qtz QeG QkT QoE QiU Qcl Qn1 Qet QlK QsB QmS QhH QkD QtK QkO Qkm QvT QuX Qwo Qys Qxs Qsc Qwz QxO QxA Qv4 Qyw Qyx Qyz QtC Qto Qvp Quy Qve Qvo Qvt QuW Qug Qvi QqP Qvh Qvs Qbp QoI QcL QnJ Qqx Ql3 QdN Qb8 Qk5 Qel QjM QjI QoT QmK QdS QhE Qcf QdO Qon Qru Qnq Qtv Qqd Qrs QtP Qj2 Qsr Qgf Quf Qpx Qca Qkf Qlg Qpz Qnz QlJ Qgt Qvb QpE QoW QvQ Qq5 QpU Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN QtF Qga Qji Qk7 QyQ QyR QFr Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT Qam5 QP6 QCk QN6 QaqA QaqV Qarg QalK QAD QkB QNB Q3w QuD Qjw Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm QapO Q6I QasF QPn QPF Qam1 QbQ QqV QPM Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QcC QvV Qgd Qur QtQ QtY QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi QPZ Qsa QO0 QvD QyL Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 Qnh QMf Qep Qano Qcc Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq Qy4 QmO Qul QoQ Qi0 Qum BBCopy Qgj QuQ QnE Qxc Quh Qk6 QhR QiF QbE Quc Qtw QxV Qw1 QxR Qsp QwU QuK QuZ QxY Qc6 Qlc Qmk Qy6 QyM Qzk QwV QwJ QwE QwG QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1 QTu QLS.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.

Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qax3 Qaw9 Qaws QVe Qafj QahM QJO QpB Qtp QJe Qaxa Q2j QLf QpZ Qo4 Qqh QZ3 Qagm QadW QSO Q9I Qalw Q5Y QGI Qan6 Qms Qaok QiK QNW Qzg Qap8 Qarh QZE Qcx Q7x Qaxy QUw Qps QXr Qasb Q7f Q8j QMw QaFs QaB5 QaBr Qlo QiW QC4 Q0z QT3 Qei Q0p QKU Qtn QZA Q0A QSj Q0B QNs QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qxe Qsw QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Q25 Qim Qbd Qby Qa0 QaU QaB Qb4 Qgh QKt QeH QF3 QQf QY1 Qdf QZT QZM QqA QTb Q0C QWJ QMv Q0D Qsf Q0e QZk QQH Q09 QWb QV9 QZ5 QLU Q1x Q08 QhV Q1Q QW0 QeC Qwp QrZ Qb0 Qam Qcw QaN QaW Qey QdT Qpv QPr Qbs Qc0 Qbi Qej Qdm Qly QaL QtO Qb7 QmI Qc1 QdD QjX Qav QCp QcV QbX QaI Qge QaD Qck Qh0 QXe Qn7 Qp5 QbI Qdj QKS Qba Qos Qb5 Qbn QiO QvC QqG QaS Qcu Qt6 Q1R Q2f Qlj Qbk Q0V Qem Qrk QOJ QYL Q0W QeE Qjc Qdc QX3 QhA Q17 QfS QPu QP9 Q1J QVy QOj QPA QYA Q3x Q3W Q4l QEm QsX Q4y QiI Qmu QjS Qrg QhW QVh QaDW QLR QZN QaQ QaE QvY Qavn QatM QET QOo Qaqa Q3X QRL Qapi Qvq Qab7 QaM7 QaGk Qapv Qec QOa QafC QaQb Q9R.
Import panProps.
Import QVY QAO QW5 QjG QNX QTK QU0 QdU QqU Qes QcX QDz Qn2 QeU QgC QjO Qd2 QFd QM8 QWD QuV Qnw Quo Qjj QdJ QnS QMy QAQ QzT QU8 QT5 Qzi QMP QbA QUv QWq QWr Qcb QKM QTL QHk QUW QlH QVL QUj QQD QQT QUE QSl QTY QRO QE4 QVV QWf QP8 QK0 Qbm QbW QaG QT0 QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm Q3d QPO QYS QYJ Qva Qc4 Qaf7 QahN QVX Q7e QIg QaqZ Qae Qcm Qab Qmd Qac4 Qasn Qap9 Qajk QZu QaqD Qar9 QacQ Q7c QRj Qrh QasE QWs QaT QME QaoR QabC QZl Qmr Q0S Qaj4 QuY Qf3 Qbl QNI QgA QsT Qgp Qyn QBG Q46 Qbx QMQ QLT QdM QZ QUD Q6w Qy0 Q6v QPz QBr Qa4 Qus QF9 QaR QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY Qi4 QaO Qbb Q6H QAS QeW QLg QqJ Qlq QNu QUF QKL QSF QzP Qax QaDa.

Import QxM QaGG Q1K Qbn6 QaXh QaPm Qaro Qg6 QtA Qag2 QaZe Qau QiH Qbod Qboe Qavo Qad9 QbEA Qbaf Qajl Q5X QaeJ QX6 Qajy Qk1 QaPz QtG QUZ Qdh Qlz QaOh.
Import QC7.OpusSystemCutRun.
Import QC7.OpusSystemCutLate.
Import QC7.OpusSystemCutExtTarget.
Import QC7.OpusSystemCutEntry.
Import QwV QwJ QwG QwE Qmk QYS QYJ QaAG Qgp QlH QahN QBG Qa18 Q7N QafE Qix Qyn Qeu QaE1 QaO Qa3o Q4F Qa5 Q3V QaR QiS Qdp QbE Qi4 QaXd QaVz QafF Qafl Qafa QaeB Qab QaqX QdM Qyo QY Qx6 QhO QuY QZl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qcb QNj Q7Z QaGE Q6h QaA QcH Qn8 QbM Qew Qas Qcj QT QU QdI Qb7 Qdh Qau QbC Qan QZ Qbj QaE Qaj QaN Qej Qvv QET Qb4 QQ QbZ QaQ Qa6 Qcs Qcy QQA Qai QcO QeG Qaf QJ Qac Qqh QeW QaT1 Qa1p Q7r QLg QOa QD3 QmO QAS Qec QkL Qlr Qlv QcU QcP Qcx Qcl Qft QcY Qaa QN Qaq Qar QG Qbh Qaz QaeJ Qrk QUZ QfG Qcg Qapv QbJ Qlz QcC Qsw QaDa Q1K Qab7 Q5X Qae QVX QaoG QIg QPO QZu Qta QqZ QgK QAt Qb9 QaJq QaVA Qa2a Qahu Qc6 QaWl QaR7 QaND QaTo QqJ Qxh Q8B Qlq Qmr Qye Qad Qa3p Qa2b QRj QEd Qf3 Qg6 Qn2 QKL QsT Qaaa QaQO QaP9 QaJr Qaxd QazO QazP Qa4I Qa3s QhW Qo7 QgA QLT QCo Qa4J QaZ Qbz QbR Qb2 QbH Qahh Qih QlT Qic QaQM Qa4K QaGk QbEg QaM7 Qa2c Qaqa QOo Qbaf QaOh.
Import QC7.OpusSystemCutRun.
Import QC7.OpusSystemCutLate.
Import QC7.OpusSystemCutBind.
Import QbsJ.OpusSystemCutAreaPublication.
Import QbBj.OpusSystemCutLaterReady.
Import QaRp.OpusSystemCutHistoryDriverTables.
Import QaRp.OpusSystemCutHistoryLaunchHeap.
Import QaZ.
Import panLang.
Import Qad7 QB8 QCo QeB Qa5p QbtY QanY Qxh Qa5D QfR.
Import QaRp.OpusSystemCutFirstScan.
Import QaRp.OpusSystemCutFirstSeed.
Import QaRp.OpusSystemCutFirstMark.
Import QC7.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qbaf Qa7H QdcB QdcC QdRm.
 
Lemma YjoP input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yb3 start(lower+1) ->Ygd start(lower+1+1) ->lower+1+1<=clock inc ->YdCQ start inc ->
exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out /\reached Yaq out body sys /\
reached body sys YeX inc /\Qbaf.Yd09 start sys out inc inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b & first & sys & Rb & First & After & Rs & Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(YaH _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2 & P2).
assert(Late:YkN body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YdS4 sys inc _(proj1 Ms)Late).
destruct(YeDS input ctxt s0 k(lower+1)D U2 P2(YAv input ctxt s0 k(lower+1)D U P Seeds)Txs
sys b first Rs ltac:(lia)Rb First After Target)as(bo & arr & pl & rows & n & bs & cell & Places & State).
destruct Places as(b1 & Rb1 & Pl & _ & _ & _ & Low & _ & KeyLo & _).
pose proof(YfZ start b b1(proj1 M)Rb Rb1)as <-.
pose proof State as((Cat & Cache & Link & Seed & Order) & Arch & Addr).
assert(Hist:reached YaW b body sys).
{ destruct Target as(target & Target);destruct(Y9o input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2 & B2 & Path & _).
pose proof(YfZ start b b2(proj1 M)Rb B2)as <-;exact Path. }
destruct(YIv start sys bs arr M(Yad _ _ _ D)Rs Cache)as(v & prev & hp & H & Al & _).
pose proof(Arch hp H Al)as Archive.
assert(Miss:YDI sys)
by exact(Ycqz input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(QaRp.OpusSystemCutFacts.Yg1F input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)
as(o & inc2 & packet & Root & To & Seen2 & Name2 & Scan).
pose proof(YGy sys inc inc2(proj1 Ms)Seen Seen2)as <-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma YhH7 input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yb3 start(lower+1) ->lower+1+1<=clock inc ->YcIn start inc ->
exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out /\reached Yaq out body sys /\
reached body sys YeX inc /\YbhM start sys out inc packet bs pl rows n bo arr /\QaBI.Ywa inc bs.
Proof.
intros D start U P Seeds Time(b & sys & Rb & Entry & Hist & Rs & Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaH _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yl sys=Yl b)by(destruct Entry as(vs & bd & ls & rt & _ & _ & ->);reflexivity).
assert(Late:YkN body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(YaEI input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)
as(bo & arr & pl & rows & n & bs & cell & _ & PlB & _ & CellFit & CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qb7.YyQ b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdZ start sys bs arr).
{ change(YdZ start(Yl sys)bs arr);rewrite Fr.
exact(YaTq input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct(YbIo input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2 & f2 & bo2 & B2 & R2 & _ & (bs2 & _ & _ & _ & _ & _ & Bs2 & _ & _ & Lo & _) & _).
pose proof(YfZ start b b2(proj1 M)Rb B2)as <-.
pose proof(Yam _ _(proj1 Qc8.block_pointer_after_init)YaW b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_ & Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as <-;exact Lo. }
assert(Ready:Yalz start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(YfZ start b b2(proj1 M)Rb B2)as <-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(YbUg input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_ & Seed & Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:YDI sys).
{ apply(YcpD input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(YfZ start b b1(proj1 M)Rb B1)as <-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,YaA sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b0 & hp & ws & bs0 & bo0 & item & At0 & _ & H & Hi & Bs0 & Early & Work & CacheB & _).
pose proof(YfZ start b b0(proj1 M)Rb At0)as <-.
rewrite Bs in Bs0;injection Bs0 as <-.
intros w q Live c l Seg;change(YaA(Yl sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h & P1 & _ & _ & _ & W & (_ & Ptr) & _ & _ & R).
change(Yay b h q)in R.
destruct CacheB as(W0 & (_ & Ptr0) & _ & _ & R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as <-.
assert(Eq:q=item).
{ refine(Ya6 b h hp q item(YaO _ _ _ R)(YaO _ _ _ R0)_).
change(Yj b ws 32=Word(Yv q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:YrC sys bs).
{ destruct(YajB input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1 & f1 & hdr & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & B1 & _ & F1 & _ & _ & (_ & Bs1 & _) & _ & _ & Init & _).
pose proof(YfZ start b b1(proj1 M)Rb B1)as <-.
rewrite Bs in Bs1;injection Bs1 as <-.
change(YrC(Yl sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(Yb1m input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1 & f1 & bs1 & pl1 & rows1 & n1 & bo1 & arr1 & lo & buf & hp & B1 & _ & F1 & _ & _ & _ & _ & _ & _ & Slab & Buf & _ & LoLow & _).
pose proof(YfZ start b b1(proj1 M)Rb B1)as <-.
assert(SlabSys:forall key,FLOOKUP(globals sys)Ybz=Some(ValWord key) ->initialized_builder_tables sys lo key Yvp).
{ intros key K;change(FLOOKUP(globals(Yl sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as <-.
change(initialized_builder_tables(Yl sys)lo buf Yvp);rewrite Fr,<-F1;exact Slab. }
destruct(YgtT input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(o & inc2 & packet & Ro & To & Seen2 & _ & Scan).
pose proof(YGy sys inc inc2(proj1 Ms)Seen Seen2)as <-.
destruct(YiM8 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(inc3 & Seen3 & Outer).
pose proof(YGy sys inc inc3(proj1 Ms)Seen Seen3)as <-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen(conj Scan Outer)))).
Qed.
End QdRn.

Module QdRo.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import QVY.







Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qn2 QeU QgC QjO Qd2 QFd.
Import QM8.







Import QWD.

Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QUv.
Import QWq QWr Qcb.
Import QKM.
Import QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QRO QE4 QVV QWf.
Import QP8 QK0 Qbm QbW QaG.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qgp Qyn.
Import QBG.
Import Q46.

Import QMQ.
Import QdM QZ.

Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QaO Qbb.
Import Q6H QAS QeW.
Import QPO QYS QYJ QuY Qva Qc4 QRF QUD Qaf7 QahN QVX QLT QqJ QLg Q7e QIg Qi4 QtA Qar Qbx.
Import QaqZ Qae Qcm Qab Qmd Qac4 Qf3 Qasn Qap9 Qajk QSF QsT QZu QaqD Qar9 QacQ Q7c QRj QSk Qrh.
Import QasE QWs QaT QME QaoR QabC QZl Qfn QKL Qlq Qmr Q0S Qaj4.

Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QuY Qf3 Qbl QNI QqJ QLT QgA QsT.

Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import QVY.







Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qn2 QeU QgC QjO Qd2 QFd.
Import QM8.







Import QWD.

Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QUv.
Import QWq QWr Qcb.
Import QKM.
Import QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QRO QE4 QVV QWf.
Import QP8 QK0 Qbm QbW QaG.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qgp Qyn.
Import QBG.
Import Q46.

Import QMQ.
Import QdM QZ.

Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QaO Qbb.
Import Q6H QAS QeW.
Import QPO QYS QYJ QuY Qva Qc4 QRF QUD Qaf7 QahN QVX QLT QqJ QLg Q7e QIg Qi4 QtA Qar Qbx.
Import QaqZ Qae Qcm Qab Qmd Qac4 Qf3 Qasn Qap9 Qajk QSF QsT QZu QaqD Qar9 QacQ Q7c QRj QSk Qrh.
Import QasE QWs QaT QME QaoR QabC QZl Qfn QKL Qlq Qmr Q0S Qaj4.

Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QuY Qf3 Qbl QNI QqJ QLT QgA QsT.

Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QLT QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QqJ Qlq QNu QUF.
Import QKL QSF QzP Qax QaDa QaGG.

Import QxM.
Import QaGG Q1K Qbn6 QaXh QaPm Qaro Qg6 QtA.
Import Qag2 QaZe Qau QiH Qad9 Qavo Qbod Qboe Qajl.
Import Qa55 QcnH Qcza.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem Ylts input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v
z0 h0 previous prior oldOwn oldTx:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YeX en ->
reached Ybk en YbG b ->Yl b=Yl en ->evaluate(YbG,b)=(None,final) ->lower<=clock final ->
reached Ybk en(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->YdZ start sys bs arr ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->
Yq5 tailfin en tx packet ->
Yso(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
YaA sys v prev ->
(forall w0 i w q,YaA sys w0 i ->YaA en w q ->Yo6 tx i q) ->
(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix) /\Yat(YV ix)prev) ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
let Q:=Ynq z0 h0 bs prior in
Yhn z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->
(forall b k,Yyc bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->
Ys0 z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->
account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->Yb0 Q z0 en ->
(forall c l,Q c l ->w2n buf+64<=w2n c /\YdE en dir(Yin c l) /\
forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->forall p k,YV ix p k ->YS c l p k) ->
(forall b final,reached Ybk en YbG b ->
Yl b=Yl en ->evaluate(YbG,b)=(None,final) ->
YeL b bs arr /\YbT b tx /\
YUC sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->
(forall b q c len,Yl b=Yl en ->target_clear sys bs tx arr q ->YV q c len ->
YZ b bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=len))) ->
exists extra H Old,Y2d s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor
Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q
Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys Ybk en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:Yba start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
 
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k R Piece);lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c /\exists q,target_clear sys bs tx arr q /\YV q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q & Iq & _ & Rq & _ & Seg).
exists q;split;[|exact Seg].
exact(YQ6 z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->YdE b dir(Yin c l)).
{ intros c l J;exact(YY3 en b dir(Yin c l)Frame(proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat ReadsB). }
destruct(YbhP input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator
OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words QClear ReadsAll
(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece)
(fun c l J=>match QClear c l J with conj _(ex_intro _ q(conj Cl Seg))=>
YZ5 b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs(Owned0 b q c l Frame Cl Seg)(ReadsB c l J)end))as(Finished0 & _).
pose proof(YbuT b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(Yn _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n YF)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(YdM z0 en b bs tx Frame(Ycb z0 sys en bs tx ZSys SysEn)). }
assert(Ks:Yb0 Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
exact(YgRv start b final s z0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YF))
h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)
ltac:(change(w2n YF)with 2701132496 in *;lia)Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners
(eq_trans(YbN _ _ _ _ SysS)Dom0)(eq_trans(QNI.reached_byte_order _ _ _ _ SysS)Byte0)
Fs Ks(fun c l J=>proj1(QSeg c l J))).
Qed.
End QdRo.

Module QdRp.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import QVY.







Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qn2 QeU QgC QjO Qd2 QFd.
Import QM8.







Import QWD.

Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QUv.
Import QWq QWr Qcb.
Import QKM.
Import QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QRO QE4 QVV QWf.
Import QP8 QK0 Qbm QbW QaG.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qgp Qyn.
Import QBG.
Import Q46.

Import QMQ.
Import QdM QZ.

Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QaO Qbb.
Import Q6H QAS QeW.
Import QPO QYS QYJ QuY Qva Qc4 QRF QUD Qaf7 QahN QVX QLT QqJ QLg Q7e QIg Qi4 QtA Qar Qbx.
Import QaqZ Qae Qcm Qab Qmd Qac4 Qf3 Qasn Qap9 Qajk QSF QsT QZu QaqD Qar9 QacQ Q7c QRj QSk Qrh.
Import QasE QWs QaT QME QaoR QabC QZl Qfn QKL Qlq Qmr Q0S Qaj4.

Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QuY Qf3 Qbl QNI QqJ QLT QgA QsT.

Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import QVY.







Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qn2 QeU QgC QjO Qd2 QFd.
Import QM8.







Import QWD.

Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QUv.
Import QWq QWr Qcb.
Import QKM.
Import QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QRO QE4 QVV QWf.
Import QP8 QK0 Qbm QbW QaG.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qgp Qyn.
Import QBG.
Import Q46.

Import QMQ.
Import QdM QZ.

Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QaO Qbb.
Import Q6H QAS QeW.
Import QPO QYS QYJ QuY Qva Qc4 QRF QUD Qaf7 QahN QVX QLT QqJ QLg Q7e QIg Qi4 QtA Qar Qbx.
Import QaqZ Qae Qcm Qab Qmd Qac4 Qf3 Qasn Qap9 Qajk QSF QsT QZu QaqD Qar9 QacQ Q7c QRj QSk Qrh.
Import QasE QWs QaT QME QaoR QabC QZl Qfn QKL Qlq Qmr Q0S Qaj4.

Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QuY Qf3 Qbl QNI QqJ QLT QgA QsT.

Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QLT QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QqJ Qlq QNu QUF.
Import QKL QSF QzP Qax QaDa QaGG.

Import QxM.
Import QaGG Q1K Qbn6 QaXh QaPm Qaro Qg6 QtA.
Import Qag2 QaZe Qau QiH Qad9 Qavo Qbod Qboe Qajl.
Import Qbaf Qa55 QcnH Qcza.
Import QdRo.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem Yk1l input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq o ->reached Yaq o body sys ->
reached body sys YeX inc ->Yd09 start sys o inc inc packet bs pl rows n bo arr ->
reached Ybk inc YbG b ->Yl b=Yl inc ->evaluate(YbG,b)=(None,final) ->lower<=clock final ->
reached Ybk inc(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->
exists tx extra H Old,Y2d s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Build Frame Run Late Site Fe.
destruct Facts as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & z0 & h0 & previous & prior & oldOwn & oldTx & Facts).
cbv zeta in Facts.
destruct Facts as(F0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32 & F33 & F34 & F35 & F36 & F37 & F38 & F39 & F40 & F41 & F42 & F43 & F44 & F45 & F46 & F47 & F48 & F49 & F50 & F51 & F52 & F53).
exists tx;refine(Ylts input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx
D(Yad _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F50 F51 F52 F53).
Qed.
End QdRp.

Module QdRq.
Import Qag2.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QaA QfR Qbb Qas Qyv QNj QbC QEb Qagz Qa9 Qx6 Qzi Qes Qix QaR QPz Qaz QsV QwS QqW Qad.
Import QRF QaC9 Qa0n QSk QMQ QaO Qaq QY Qar QajG QtA QaG QrX QaTi Qr3 Qcb QbW Qi4 QD3 Quz QahL QQ QG QJ QtB Qeu Qac Qa4 QN QT.
Import Qa1m Qayq.
Import HostMemory.
Import QZU QwY Qvu QalG QHF QEO QaFr Qn8 QGa QabC.
Import QSf Q2c QLg Qa8 QD3 QjH QG Qaa QcX Qcn QbJ.
Import QSx QWs QsT Qaaa QuY Qo7 Qf3 QcH QNI Qx6 Qac QhO.
Import QVz QVQ QVR QhX QfR.
Import QaZe QaT3 Qajk QaPm Qaro Qg6 QtA QzP Qaz Qcg QqW.
Import QfG.
Import Qa2c Q1K QaGG QqZ QxM Qew Qmd Qah QbM Qaf Qab Qae.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import QVY.







Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qn2 QeU QgC QjO Qd2 QFd.
Import QM8.







Import QWD.

Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QUv.
Import QWq QWr Qcb.
Import QKM.
Import QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QRO QE4 QVV QWf.
Import QP8 QK0 Qbm QbW QaG.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qgp Qyn.
Import QBG.
Import Q46.

Import QMQ.
Import QdM QZ.

Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QaO Qbb.
Import Q6H QAS QeW.
Import QPO QYS QYJ QuY Qva Qc4 QRF QUD Qaf7 QahN QVX QLT QqJ QLg Q7e QIg Qi4 QtA Qar Qbx.
Import QaqZ Qae Qcm Qab Qmd Qac4 Qf3 Qasn Qap9 Qajk QSF QsT QZu QaqD Qar9 QacQ Q7c QRj QSk Qrh.
Import QasE QWs QaT QME QaoR QabC QZl Qfn QKL Qlq Qmr Q0S Qaj4.

Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QuY Qf3 Qbl QNI QqJ QLT QgA QsT.

Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QLT QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QqJ Qlq QNu QUF.
Import QKL QSF QzP Qax QaDa QaGG.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QaA QfR Qbb Qas Qyv QY QT QNj QbC QEb Qr3 Qagz QMQ QtA Qa9 QbW Qx6 Qzi Qes Qix QaG QaR QN QPz Qar Qaz QsV QwS QrX QajG QqW Qad Qeu Qcb.
Import Qap9 Qajk.
Import QbTK QbZO Qcmn QcNm.
Import QahL QazM QaBI QcD QBr QaqZ.
Open Scope N_scope.

Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QxM.
Import Q1K QaGG Qcmo QqZ.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import QVY.







Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qn2 QeU QgC QjO Qd2 QFd.
Import QM8.







Import QWD.

Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QUv.
Import QWq QWr Qcb.
Import QKM.
Import QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QRO QE4 QVV QWf.
Import QP8 QK0 Qbm QbW QaG.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qgp Qyn.
Import QBG.
Import Q46.

Import QMQ.
Import QdM QZ.

Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QaO Qbb.
Import Q6H QAS QeW.
Import QPO QYS QYJ QuY Qva Qc4 QRF QUD Qaf7 QahN QVX QLT QqJ QLg Q7e QIg Qi4 QtA Qar Qbx.
Import QaqZ Qae Qcm Qab Qmd Qac4 Qf3 Qasn Qap9 Qajk QSF QsT QZu QaqD Qar9 QacQ Q7c QRj QSk Qrh.
Import QWs QaT QME QaoR QabC QZl Qfn QKL Qlq Qmr Q0S Qaj4.

Import Q0u.
Import QasE QqZ Q8z Qnw QLR.
Import Qa55 QbKD Qaaa.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YiNk(initial b final s:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 old:
mapped initial ->reached QG.entry_call initial YbG b ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->
YbT b tx ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
YacL b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(fun _ _=>False) ->
Yl s=Yl final ->
reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
List.Forall2(YaP b bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay b h0 r) ->
QaBI.Ywa b bs ->
exists extra H Old,Y2d s bs tx arr extra H Old.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf BufTx Fields MsgP PacketStop
(mid & last & rv & hp0 & outer & sources & Rm & Ws & Dir & Floor & Pair & Late & Tail & Exit & _ & KeptQ & Seen & WarmMid & Kept)
En At Rows Ready Empty.
pose proof(eq_trans En Exit)as Fs.
destruct(YbTV b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo _
Kept WarmMid MsgP PacketStop)
as(X & ws1 & item & hp & origin & registry & regions & parts & records & zones & st & ix & Loop & Work & R & Peers & Heads & WX &
Name1 & Data & Hp & Cat & Group & Accounts & Private & NameS & WidthS & CatS & NameI & ReadyI & RtE & AwayW & ByPacket & LowReads & WReads & Layout &
Protected & Based & TxWords & Stable & KeptW & Snap & HighBuf).
set(E:=Yacc last hp dir registry regions X packet st ix(Ydr arr)item parts zones)in *.
assert(SouE:forall r,List.In r sources ->Yas r=32 ->Yat E r).
{ intros r I Wd c l p k J Seg;apply(AwayW c l J p k);right;exists r;exact(conj I(conj Wd Seg)). }
pose proof Kept as(((X1 & _ & _ & _ & _ & (St & Marks) & _) & _) & _).
assert(Whole:account_snapshot b s bs tx).
{ refine(YdM b last s bs tx Fs(Ycb b mid last bs tx Seen _)).
exact(conj(YaR2 mid last bs tx sources ltac:(pose proof(w2n_lt arr);lia)St)Marks). }
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(Yz6 _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br & Ib & (_ & Field) & _).
destruct(proj1 Whole spec J b h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl))as(Final & KeepBr).
assert(EmptyS:QaBI.Ywa s bs).
{ intros bw Cw;change(record_offset spec)with 32 in Final,Field;rewrite Final in Cw;injection Cw as <-.
pose proof(Empty _ Field)as Zero;unfold QcD.Yd5,Yj in *.
rewrite(KeepBr(Yv br)88(Yv br+n2w 56)%w);[exact Zero|left;split;reflexivity|].
pose proof(Yc1 b h0 br _ _(Ready br Ib)(or_introl(conj eq_refl eq_refl)))as(_ & Top).
pose proof(w2n_lt h0);unfold YA;rewrite Yq by lia;lia. }
destruct(Yaaw mid last s bs tx sources Fs Stable)as(h1 & os & fs & Bl & Tr & Rd & Ap & _).
pose proof(Y3y last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Fs Loop)as Post.
pose proof(proj1(proj1 Post))as(hp2 & os2 & fs2 & warm & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:YbT s tx).
{ apply(Yhg b s tx Fields).
intros sp I;pose proof(YBv sp I).
transitivity(Yj last tx(record_offset sp));[exact(f_equal(fun x=>Yj x tx(record_offset sp))Fs)|].
unfold Yj;apply TxWords;unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
set(none:=fun(_:word 64)(_:N)=>False).
assert(ClearN:YcRZ s bs tx none).
{ split;[intros h b0 k _[] |intros h o f _ _ _ _ r _ b0 k c l[]]. }
destruct(YfEA mid s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X none none
(proj1 Post)(YyA last s bs tx buf arr msg owns X Fs Work)
(Yaaw mid last s bs tx sources Fs Stable)(YUe last s bs bo buf _ Fs Peers)
Order Front Small Before Fit OB OT K L ltac:(lia) (Ypa last s bs _ Fs Based)FieldsE
(YRe last s hp0 sources X Fs R)Floor Pair ClearN(fun r _ _ c l p k J _=>match J with end)
(fun c l J=>match J with end))as(hpT & oldT & others & Top & Members).
{ intros h o O D r I b0 k c l[]. }
assert(Same:(fun c l=>merge_protected bs tx none c l \/none c l)=merge_protected bs tx none).
{ apply functional_extensionality;intro c;apply functional_extensionality;intro l;apply propositional_extensionality;unfold none;tauto. }
rewrite Same in Top.
pose proof Top as(_ & _ & _ & _ & _ & RowsT & _ & ReadyT & _).
destruct(Yz6 _ _ _ RowsT spec(in_or_app _ _ _(or_introl J)))as(bt & It & (_ & FieldT) & _).
change(Yj s bs 32=panSem.Word(Yv bt))in FieldT.
pose proof(EmptyS _ FieldT)as ZeroT.
exists none,0,none.
refine(Yg28 initial s hpT bs tx arr oldT others hp0 outer sources none 0 none M At Top
(YKW mid s tx hp0 outer sources Dir(YCo mid last s tx Fs Snap)Ts)
Members _(fun _ _=>N.le_0_l _)_ Floor FieldsE).
- intros bw Cw;rewrite FieldT in Cw;injection Cw as <-;split.
+ exact(proj1(YclR s hpT bt _ _(ReadyT bt It)ZeroT)).
+ intros r Ir Er;refine(proj2(YclR s hpT r(n2w 0)(fun _=>True)(ReadyT r Ir)_));rewrite Er;exact ZeroT.
- intros bw Cw;rewrite FieldT in Cw;injection Cw as <-.
exact(proj1(YclR s hpT bt _ _(ReadyT bt It)ZeroT)).
Qed.
End QdRq.

Module QdRr.
 
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QVY.


Import QAO.

Import QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.

Import QDz Qn2 QeU QgC QjO Qd2 QFd.
Import QM8.



Import QWD.

Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QUv.
Import QWq QWr Qcb.
Import QKM.
Import QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.
Import QRO QE4 QVV QWf.
Import QP8 QK0 Qbm QbW QaG.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import QPO QYS QYJ Qva Qc4 Qaf7 QahN QVX Q7e QIg.
Import QaqZ Qae Qcm Qab Qmd Qac4 Qasn Qap9 Qajk QZu QaqD Qar9 QacQ Q7c QRj Qrh.
Import QasE QWs QaT QME QaoR QabC QZl Qmr Q0S Qaj4.
Import QuY Qf3 Qbl QNI QgA QsT.
Import Qgp Qyn.
Import QBG.
Import Q46.

Import Qbx QMQ.
Import QLT QdM QZ.
Import QUD.
Import Q6w.
Import Qy0.
Import Q6v QPz.
Import QBr.
Import Qa4.

Import Qus QF9 QaR.
Import QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY QtA Qi4 QaO Qbb.
Import Q6H QAS QeW.
Import QLg QqJ Qlq QNu QUF.
Import QKL QSF QzP Qax QaDa QaGG.

Import QxM.
Import QaGG Q1K Qbn6 QaXh QaPm Qaro Qg6 QtA.
Import Qag2 QaZe QiH Qad9 Qavo Qbod Qajl.
Import Qboe Qa55 QdRq Qa7H Qau.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
 
Theorem YiMF input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YeX en ->
reached Ybk en YbG b ->Yl b=Yl en ->evaluate(YbG,b)=(None,final) ->lower<=clock final ->
reached Ybk en(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->YdZ start sys bs arr ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->
Yq5 tailfin en tx packet ->
Yso(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
YaA sys v prev ->
(forall w0 i w q,YaA sys w0 i ->YaA en w q ->Yo6 tx i q) ->
(forall h,Yo sys h ->w2n h<=w2n tx) ->
(forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix) /\Yat(YV ix)prev) ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
let Q:=fun(_:word 64)(_:N)=>False in
QaBI.Ywa en bs ->
(forall b final,reached Ybk en YbG b ->
Yl b=Yl en ->evaluate(YbG,b)=(None,final) ->
YeL b bs arr /\YbT b tx /\
YUC sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->
exists extra H Old,Y2d s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor
Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q
OuterEmpty Builder.
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys Ybk en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:Yba start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
 
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k R Piece);lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(ReadsAll:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YbhP input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator
OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words(fun c l(J:Q c l)=>match J with end)ReadsAll
(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)
(fun c l(J:Q c l)=>match J with end))as(Finished0 & _).
pose proof(YbuT b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(proj1 Ord)as BsKey.
assert(EmptyB:QaBI.Ywa b bs)by exact(QaBI.YaTw en b bs Frame OuterEmpty).
assert(OldRows:exists h0 old,List.Forall2(YaP b bs)(block_rows++[YaC])old /\forall r,List.In r old ->Yay b h0 r).
{ pose proof Input as(_ & h0 & _ & _ & _ & old & fresh & _ & _ & _ & BlO & _ & _ & StrongO & _).
exists h0,old;split;[exact BlO|intros r Ir;exact(StrongO r(List.in_or_app _ _ _(or_introl Ir))(or_introl Ir))]. }
destruct OldRows as(h0 & old & RowsO & ReadyO).
exact(YiNk start b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YF))h0 old
M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf Hi Fields FitPacket Size Finished Fe Rs RowsO ReadyO EmptyB).
Qed.
Theorem YjRq input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq o ->reached Yaq o body sys ->
reached body sys YeX inc ->YbhM start sys o inc packet bs pl rows n bo arr ->QaBI.Ywa inc bs ->
reached Ybk inc YbG b ->Yl b=Yl inc ->evaluate(YbG,b)=(None,final) ->lower<=clock final ->
reached Ybk inc(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->
exists tx extra H Old,Y2d s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Outer Build Frame Run Late Site Fe.
destruct Facts as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(F0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32 & F33 & F34 & F35 & F36 & F37 & F38 & F39 & F40 & F41).
exists tx;refine(YiMF input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v
D(Yad _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 Outer(fun b1 _ S1 E1 _=>F41 b1 S1 E1)).
Qed.
End QdRr.

Module QcPN.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.

Import Qec Qk1 Qai Qcx Qcg QbJ Qwr Qaf.
Import QC7.OpusSystemCutLater.
Import Qa83 QdRl QbiT QdRn QdRp QdRr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Theorem Yluu input ctxt s0 k lower sys(s:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yb3 start(lower+1) ->Ygd start(lower+1+1) ->
reached QG.entry_call start sys_body sys ->reached sys_body sys merge_program s ->lower+1+1<=clock s ->
exists bs tx arr extra H Old,Y2d s bs tx arr extra H Old.
Proof.
intros D start U P Seeds Txs Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YltO sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & final & Seen & Build & Frame & Run & Site & Fe & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(YaH _ _ _ _ Build)as T3.
assert(Late:lower+1+1<=clock inc)by lia.
destruct(Yert input ctxt s0 k(lower+1)inc D U P(Yn _ _ _ _ _ _ Root Seen)ltac:(lia))as[First|Later].
- destruct(YhH7 input ctxt s0 k lower inc D U P Seeds Late First)as(sys1 & out & packet & bs & pl & rows & n & bo & arr & Ro & To & Se & Facts & Outer).
destruct(YjRq input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Outer Build Frame Run ltac:(lia)Site Fe)as(tx & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
- destruct(YjoP input ctxt s0 k lower inc D U P Seeds Txs Late Later)as(sys1 & out & packet & bs & pl & rows & n & bo & arr & Ro & To & Se & Facts).
destruct(Yk1l input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Build Frame Run ltac:(lia)Site Fe)as(tx & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YhfH:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->
exists bs tx arr extra H Old,Y2d s bs tx arr extra H Old).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys s Root At.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
destruct(Yluu input ctxt s0(k+2)0(YhN 2 sys) (YhN 2 s)D U1 P1 Seeds Txs
(You 2 _ _ _ _ Root) (You 2 _ _ _ _ At) (N.le_add_l _ _))as(bs & tx & arr & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact(Ye5E 2 s _ _ _ _ _ _ Seed).
Qed.
Theorem YltQ:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->
Qdx.YbV s merge_program Y50).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh YhfH)).
intros input ctxt s0 k(Facts & Seeds)sys s Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Seeds sys s Root At)as(bs & tx & arr & extra & H & Old & hp & old & others & Src & bw & ow & T & F & _).
exact(Ygoz(set_clock k s0)s hp _ bs tx arr old others Src bw ow M(Yn _ _ _ _ _ _ Root At)T F).
Qed.
End Facts.
End QcPN.

Module QbQI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import Qayc.
Import QasG.
Import QaUa Qbfh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_tail_cut:
forallb(cut_entry YayT tail_mark YwL)(functions guestAst)=true /\
Ye0 YayT tail_mark YwL sys_body=true /\
Ye0 YayT tail_mark YwL YbX=false /\
YeS YayT sys_body=[YeX;YeX].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_tail_rest:exists q,YeX=Seq Ybk q /\excludes_site tail_mark YwL q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Local Opaque YbX YsH Ydw excludes_site YeX.
Local Ltac YhH H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(Yajh _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Yfcv {F}(sys st:state 64 F):
code sys=Yi ->reached sys_body sys YbX st ->
exists inc b first z,reached sys_body sys YeX inc /\reached Ybk inc YbG b /\
Yl b=Yl inc /\reached YbG b(While outer_guard Ydw)first /\Yl first=Yl b /\
evaluate(While outer_guard Ydw,first)=(None,z) /\reached YbG b YbX z /\st=z.
Proof.
intros C R;destruct sys_tail_cut as(Closed & Root & Bad & Only);destruct tail_site_marks as(_ & N1 & N2).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeX)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct sys_tail_rest as(q0 & Shape0 & X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[Path1|(t0 & Et0 & Later0)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(Ycth t0 st q0(YcY5 _ _ _ Ci Et0)X0 Later0). }
clear Path;rename Path1 into Path.
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(YbX=Ybk)in E;rewrite <-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=Yi)by exact Ci.
destruct tail_incorporation_split as(q & Sq & Xq).
assert(Enter:reached Ybk inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybk inc YbG b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(Ycth t st q(YcY5 _ _ _ Cb Et)Xq Later). }
destruct(YTf _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(YbX=YbG)in E;rewrite <-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached YbG b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
YhH In4 Enter2. YhH In4 Enter2. YhH In4 Enter2. YhH In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(Ycth _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(Yhg4 z st(YcY5 _ _ _ Cf Ez)In5).
Qed.
End QbQI.

Module QbEN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Definition outer_ready {F}(z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yaj z tx 32 out /\Yaj z out 24 c /\w2n c<=2097152.
Lemma YjZV(z:S)bs tx msg fence first owns:YZ z bs tx msg fence first owns ->outer_ready z.
Proof.
intros(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
destruct(Yz6 _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(Yaj z tx 32(Yv r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(YcaY z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(Yv r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Lemma YjWT {F}(c:N)(z:state 64 F):outer_ready(YhN c z) ->outer_ready z.
Proof. exact(fun H=>H). Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:Yb3 start(lower+1).
Hypothesis Txs:Ygd start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem YcC8 sys0 inc(b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YeX inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(Ydca input ctxt s0 k lower inc D U P Seeds Txs(Yn _ _ _ _ _ _ Root Route)Time)
as(sys & out & packet & bs & pl & rows & n & bo & arr & _ & _ & _ & (tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts)).
cbv zeta in Facts.
do 41(let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_ & _ & initialX & _ & _ & _ & _ & _ & _ & Input).
exact(YgxF b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem YltS sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YbX z ->lower+1+1<=clock z ->outer_ready z.
Proof.
intros Root0 At Time.
pose proof(Yad _ _ _ D)as Base.
destruct(Yfcv sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3.
destruct(Ydca input ctxt s0 k lower inc D U P Seeds Txs(Yn _ _ _ _ _ _ Root0 Route)ltac:(lia))
as(sys & out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys Ybk inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)
as(tx & msg & fence & first & h0 & outer & sources & _ & (owns & Tabs) & _).
exact(YjZV z1 bs tx msg fence first owns Tabs).
Qed.
End At.
Theorem YluH:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
(forall inc(b:S),reached sys_body sys YeX inc ->reached Ybk inc YbG b ->Yl b=Yl inc ->accounts_at b) /\
(forall z,reached sys_body sys YbX z ->outer_ready z) /\
(forall st,reached sys_body sys YgD st ->Y9R st(strlit "inner")inner_limit)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
split;[|split].
- intros inc b Route Build Frame.
exact(Yd8c 2 b(YcC8 input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 inc)(YhN 2 b)
(You 2 _ _ _ _ Root)(You 2 _ _ _ _ Route)(You 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(YjWT 2 z(YltS input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 z)
(You 2 _ _ _ _ Root)(You 2 _ _ _ _ At)(N.le_add_l _ _))).
- intros st At.
exact(Ylsj input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 st)
(You 2 _ _ _ _ Root)(You 2 _ _ _ _ At)(N.le_add_l _ _)).
Qed.
Definition system_tail:N:=tail_cost YaEy 2097152 inner_limit.
Lemma YluI m:m<=2097152 ->tail_cost YaEy m inner_limit<=system_tail.
Proof. intro L;unfold system_tail,tail_cost;pose proof(N.mul_le_mono_l m 2097152(YI outer_loop+row_cost YaEy inner_limit)L);lia. Qed.
Definition system_builder_literal:N:=Eval vm_compute in YL3 system_tail.
Lemma system_builder_literal_eq:YL3 system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->Yga C s p b ->Yga C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A & B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
Ych YaEw sys_body sys(Yh guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YluH YdZW))).
intros input ctxt s0 k(Facts & Tables & Rate)sys Root s At Ms Hs.
change(reached sys_body sys Yro s)in At;change(Yga YaEw s Yro system_builder_literal).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer & Inner).
destruct(Ydb1 sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Az.
destruct(Outer z Az)as(tx & out & c & Ts & Slot & Cell & Le).
refine(paid_more YaEw z _ _ _(YluI(w2n c)Le)_).
refine(Ydcq YaEw z YaEy tx out c inner_limit Mz Hz _ Ts Slot Cell _).
- exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Root Az)Rate).
- intros st Rs;exact(Inner st(Yn _ _ _ _ _ _ Az Rs)).
Qed.
End QbEN.

Module QbVf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Import QbEN.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Example system_builder_fits:system_builder_literal<=QbkB.Yd0S.
Proof. vm_compute;discriminate. Qed.
Theorem Yfcx:QbkB.Ycco.
Proof.
refine(Yb9 _ _ _ system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YPG YaEw Q0K.YCL s _ _ _ _ Ms Hs(paid_more YaEw s _ _ _ system_builder_fits(H sys Root s At Ms Hs))).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
End QbVf.

Module QbQJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q0K Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaSb QcL Qaw QdC QaRr Qax.
Import QbkB Qa3C Qa4S.
Import Qbmp QdcL Qbon QdcM QdcO Qbx5.
Import Qa1 QJv Qgl QhM QkJ Qa2v QcPN QbVf QjV.
 
Theorem YhQO:builder_paid.
Proof. exact(YlAD Ydh Yf7). Qed.
Theorem Ydb9:YaSb.
Proof.
refine(Yb9 _ _ _(YltQ Ydh Yf7)).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Definition Yebg:N:=101152278653741003748579600718163.
Definition Yfjv:N:=801063258182661370876543165029.
Definition Yjkl(block:N):prices:=
replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced Yeun
PayloadTrie trie_price)Header payload_price)Block block)Attempt Yebg)
AccessList Yk28)Withdrawals Yfjv)
AccessCheck YfB3)StateRoot paid_root_price)
SystemCall system_price)Requests requests_price)Transactions YlBB.


 


Definition value_at(ph:phase):N:=Yjkl 0 ph.






 
End QbQJ.

Module Qbx6.
Import NArith Lia.
Local Open Scope N_scope.

 
Definition YUs(a d base q r:N) :=
r<d /\ a/base = d*q+r.

Lemma Yclu a d base hi :
hi < d -> a/base = hi -> YUs a d base 0 hi.
Proof. unfold YUs. intros;rewrite N.mul_0_r;auto. Qed.

Lemma YepD a d b radix q r digit k rem :
b<>0 -> radix<>0 ->
YUs a d(b*radix)q r ->
digit = (a/b)mod radix ->
radix*r+digit = d*k+rem -> rem < d ->
YUs a d b(radix*q+k)rem.
Proof.
intros B R[_ H] -> V L. split;[exact L|].
rewrite <- N.Div0.div_div in H.
pose proof(N.div_mod(a/b)radix R)as D. rewrite H in D. nia.
Qed.

Lemma division_bit a d b q r bit :
b<>0 -> YUs a d(b*2)q r -> bit=(a/b)mod 2 ->
let t:=2*r+bit in
if d<=?t then YUs a d b(2*q+1) (t-d)
else YUs a d b(2*q)t.
Proof.
intros B P E t.
assert(T:t<2*d).
{ unfold t. destruct P. rewrite E. pose proof(N.mod_lt(a/b)2 ltac:(lia)). lia. }
destruct(d<=?t)eqn:C.
- apply N.leb_le in C. apply(YepD a d b 2 q r bit _ _ B ltac:(lia)P E);unfold t in *;lia.
- apply N.leb_gt in C. rewrite <- (N.add_0_r(2*q)).
apply(YepD a d b 2 q r bit _ _ B ltac:(lia)P E);unfold t in *;lia.
Qed.

Lemma YfRy a d q r :
YUs a d 1 q r -> a/d=q /\ a mod d=r.
Proof.
intros[R H]. rewrite N.div_1_r in H.
split;symmetry;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.

 
Definition estimate(base hi lo top next q r:N) :=
hi = q*top+r /\ hi*base+lo < (q+1)*(top*base+next).

Lemma YiDl base hi lo top next q r :
lo<base -> hi=q*top+r -> r<top -> estimate base hi lo top next q r.
Proof.
intros L H R. split;[exact H|].
assert(T:hi+1 <= (q+1)*top)by nia.
pose proof(N.mul_le_mono_r _ _ base T). nia.
Qed.

Lemma YiDf base hi lo top next r :
hi=(base-1)*top+r -> hi*base+lo < base*(top*base+next) ->
estimate base hi lo top next(base-1)r.
Proof. unfold estimate. intros. split;[assumption|]. replace(base-1+1)with base by nia. assumption. Qed.

Lemma YiDg base hi lo top next q r :
estimate base hi lo top next q r -> r*base+lo<q*next ->
estimate base hi lo top next(q-1) (r+top).
Proof.
intros[E H]G. assert(0<q)by nia.
split;[nia|]. rewrite N.sub_add by lia. rewrite E. nia.
Qed.

Lemma YiDh base hi lo top next q r :
next<base -> q<base -> estimate base hi lo top next q r ->
(base<=r \/ q*next<=r*base+lo) ->
(hi*base+lo)/(top*base+next) = q.
Proof.
intros Nxt Q[E H]F.
assert(A:q*next<=r*base+lo)by(destruct F;nia).
assert(B:q*(top*base+next)<=hi*base+lo)by(rewrite E;nia).
symmetry. apply N.div_unique with(r:=hi*base+lo-q*(top*base+next));nia.
Qed.
End Qbx6.

Module Qb0u.
Import NArith Lia.
Import Qbx6.
Local Open Scope N_scope.

 
Definition trial(b hi lo t v q r:N) :=
estimate b hi lo t v q r /\ q<b /\ r<2*b.

Lemma YlCV b hi lo t v :
0<b -> t<b -> v<b -> hi<b*t+v -> lo<b -> b*t<=hi ->
trial b hi lo t v(b-1) (hi-(b-1)*t).
Proof.
intros. split;[apply YiDf|split];nia.
Qed.

Lemma Yhj9 b hi lo t v q r :
t<b -> lo<b -> hi<b*t -> YUs hi t 1 q r ->
trial b hi lo t v q r.
Proof.
intros T L H[R E]. rewrite N.div_1_r in E.
split;[apply YiDl;nia|split;nia].
Qed.

Lemma YlCX b hi lo t v q r :
t<b -> r<b -> r*b+lo<q*v -> trial b hi lo t v q r ->
q<>0 /\ trial b hi lo t v(q-1) (r+t).
Proof.
intros T R H[E[Q B]]. split;[nia|]. split;[apply YiDg;assumption|split;lia].
Qed.

Lemma YlCU b hi lo t v q r :
v<b -> trial b hi lo t v q r ->
(b<=r \/ q*v<=r*b+lo) ->
let x:=hi*b+lo in let d:=t*b+v in
YUs x d 1 q(x-q*d).
Proof.
intros V[E[Q R]]End x d.
assert(D:0<d)by(unfold d;destruct E;nia).
assert(K:x/d=q)by exact(YiDh _ _ _ _ _ _ _ V Q E End).
pose proof(N.div_mod x d ltac:(lia))as A. rewrite K in A.
pose proof(N.mod_lt x d ltac:(lia)).
unfold YUs. rewrite N.div_1_r, (N.mul_comm q d). replace(x-d*q)with(x mod d);[auto|]. rewrite A at 2. rewrite N.add_comm,N.add_sub. reflexivity.
Qed.

 
Definition borrow(b u p k out next:N) :=
out<b /\ u+next*b=out+p+k.
Lemma Ylqp b x y z u v q a c k h :
0<b -> z<b -> u<b -> v<b ->
borrow b x(q*u)0 a k -> borrow b y(q*v)k c h ->
YUs((z*b+y)*b+x) (v*b+u)1 q( (z*b+y)*b+x-q*(v*b+u) ) ->
z=h /\ YUs((z*b+y)*b+x) (v*b+u)1 q(c*b+a).
Proof.
intros B Z U V[A K] [C H] [R E]. rewrite N.div_1_r in E.
assert(F:(z*b+y)*b+x+h*b*b=q*(v*b+u)+c*b+a+z*b*b).
{ pose proof(f_equal(fun n=>n*b)H)as M. cbv beta in M. nia. }
assert(P:c*b+a<b*b)by nia.
assert(L:h<=z).
{ destruct(N.le_gt_cases h z);[assumption|].
assert((z+1)*(b*b)<=h*(b*b))by(apply N.mul_le_mono_r;lia). nia. }
assert(Bound:v*b+u<b*b)by nia.
assert(G:z<=h).
{ destruct(N.le_gt_cases z h);[assumption|].
assert((h+1)*(b*b)<=z*(b*b))by(apply N.mul_le_mono_r;lia). nia. }
assert(z=h)by lia. subst z. split;[reflexivity|]. unfold YUs. rewrite N.div_1_r. split;nia.
Qed.
End Qb0u.

Module QcPO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import QaBR Qb0u.
Open Scope N_scope.

Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Lemma word_hi(w:word 64): w2n w/B < B.
Proof. apply N.Div0.div_lt_upper_bound. exact(w2n_lt w). Qed.
Lemma shr_hi(w:word 64):w2n(word_lsr w 32)=w2n w/B.
Proof.
rewrite word_lsr_n2w_div,w2n_n2w. apply N.mod_small.
change(w2n w/B<W). pose proof(word_hi w). lia.
Qed.
Lemma Ye77(w:word 64):
w2n(word_asr w 32)=
if 9223372036854775808<=?w2n w then(W-B)+w2n w/B else w2n w/B.
Proof.
unfold word_asr. rewrite word_msb_w2n. change(INT_MIN 64)with 9223372036854775808.
destruct(9223372036854775808<=?w2n w);[|apply shr_hi].
unfold word_or. rewrite shr_hi.
change(w2n(n2w(N.lor((B-1)*2^32) (w2n w/B)):word 64)=(W-B)+w2n w/B).
rewrite N.lor_comm,pack_lanes by apply word_hi.
rewrite w2n_n2w. change(dimword 64)with W. change((B-1)*2^32)with(W-B).
rewrite N.mod_small;[lia|pose proof(word_hi w);lia].
Qed.
Lemma Yd0v(x y:word 64):
w2n(x-y)%w+w2n y=w2n x \/ w2n(x-y)%w+w2n y=w2n x+W.
Proof.
assert(A:w2n(x-y)%w<W)by exact(w2n_lt(x-y)%w).
assert(C:w2n y<W)by exact(w2n_lt y).
pose proof(f_equal w2n(WORD_SUB_ADD x y))as E.
unfold word_add in E. rewrite w2n_n2w in E. change(dimword 64)with W in E.
destruct(N.lt_ge_cases(w2n(x-y)%w+w2n y)W)as[L|L].
- left. rewrite N.mod_small in E by exact L. exact E.
- right. rewrite N.Div0.mod_eq in E.
assert((w2n(x-y)%w+w2n y)/W=1).
{ symmetry. apply N.div_unique with(r:=w2n(x-y)%w+w2n y-W);lia. }
rewrite H in E. lia.
Qed.
Lemma YhNs(x k p y:word 64)q :
w2n x<B -> w2n k<=q -> q<B -> w2n p<=q*(B-1) -> w2n y=w2n p mod B ->
let t:=(x-k-y)%w in let next:=(word_lsr p 32-word_asr t 32)%w in
borrow B(w2n x) (w2n p) (w2n k) (w2n t mod B) (w2n next) /\ w2n next<=q.
Proof.
intros X K Q P Y t next.
assert(T:w2n t<W)by exact(w2n_lt t).
assert(A:w2n(x-k)%w<W)by exact(w2n_lt(x-k)%w).
assert(Nw:w2n next<W)by exact(w2n_lt next).
assert(L:w2n y<B)by(rewrite Y;apply N.mod_lt;lia).
assert(S:w2n t+w2n k+w2n y=w2n x \/ w2n t+w2n k+w2n y=w2n x+W).
{ pose proof(Yd0v x k). pose proof(Yd0v(x-k)%w y). unfold t in *. lia. }
pose proof(Yd0v(word_lsr p 32) (word_asr t 32))as E.
fold next in E. rewrite shr_hi,Ye77 in E.
pose proof(N.div_mod(w2n p)B ltac:(lia))as DP.
pose proof(N.div_mod(w2n t)B ltac:(lia))as DT.
pose proof(N.mod_lt(w2n t)B ltac:(lia))as MT.
pose proof(word_hi p)as HP.
assert(F:w2n x+w2n next*B=w2n t mod B+w2n p+w2n k).
{ destruct(N.leb_spec 9223372036854775808(w2n t));destruct S;lia. }
unfold borrow. split;[auto|lia].
Qed.
End QcPO.

Module QdcP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import backend_common.
Import panLang.
Import panSem.
Import Ast.
Import Qb9K QaOs QcPO.
Open Scope N_scope.
Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Definition lo32(x:word 64):=(x && n2w 4294967295)%w.
Lemma Yf5f x:
w2n x=B*w2n(word_lsr x 32)+w2n(lo32 x) /\ w2n(lo32 x)<B /\ w2n(word_lsr x 32)<B.
Proof.
rewrite shr_hi. unfold lo32,word_and. change(w2n(n2w 4294967295:word 64))with(N.ones 32).
rewrite N.land_ones,w2n_n2w. change(dimword 64)with W. change(2^32)with B.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate))as L.
rewrite(N.mod_small _ W)by lia. split;[apply N.div_mod;discriminate|split;[exact L|apply word_hi]].
Qed.
Lemma YdDW(x y:word 64):w2n x<B -> w2n y<B -> w2n(x*y)%w=w2n x*w2n y.
Proof.
intros. unfold word_mul. rewrite w2n_n2w. apply N.mod_small. change(dimword 64)with W. nia.
Qed.
Lemma Ylbh(x:word 64):
w2n(word_lsl x 32)+W*w2n(word_lsr x 32)=B*w2n x.
Proof.
rewrite shr_hi. change(w2n(n2w(w2n x*B):word 64)+W*(w2n x/B)=B*w2n x).
rewrite w2n_n2w. change(dimword 64)with W.
pose proof(N.div_mod(w2n x)B ltac:(discriminate)).
pose proof(N.mod_lt(w2n x)B ltac:(discriminate)).
replace(w2n x*B)with(B*(w2n x mod B)+(w2n x/B)*W)by lia.
rewrite N.Div0.mod_add,N.mod_small by lia. lia.
Qed.
Lemma Yegl(a b r k:word 64):
word_add_carry a b(n2w 0)=(r,k) ->
w2n k<=1 /\ w2n r+W*w2n k=w2n a+w2n b.
Proof.
intros E. pose proof(Ybnd a b(n2w 0)r k ltac:(vm_compute;discriminate)E)as H.
change(w2n(n2w 0:word 64))with 0 in H. rewrite N.add_0_r in H. exact H.
Qed.
Lemma Ydud(x y:word 64):w2n x+w2n y<W -> w2n(x+y)%w=w2n x+w2n y.
Proof. intros. unfold word_add. rewrite w2n_n2w. apply N.mod_small. assumption. Qed.
Theorem Ycwr a b:
w2n(fst(YZ6 a b))+W*w2n(snd(YZ6 a b))=w2n a*w2n b.
Proof.
destruct(Yf5f a)as(A&AL&AH). destruct(Yf5f b)as(C&BL&BH).
unfold YZ6. cbv zeta. fold(lo32 a) (lo32 b).
destruct(word_add_carry(lo32 a*word_lsr b 32)%w(word_lsr a 32*lo32 b)%w(n2w 0))as[m k]eqn:M. cbv beta iota delta[fst snd].
destruct(word_add_carry(lo32 a*lo32 b)%w(word_lsl m 32) (n2w 0))as[l e]eqn:L. cbv beta iota delta[fst snd].
destruct(Yegl _ _ _ _ M)as[K Mid].
destruct(Yegl _ _ _ _ L)as[E Low].
rewrite(YdDW _ _ AL BH),(YdDW _ _ AH BL)in Mid. rewrite(YdDW _ _ AL BL)in Low.
pose proof(Ylbh m)as P.
assert(Sk:w2n(word_lsl k 32)=w2n k*B).
{ change(w2n(n2w(w2n k*B):word 64)=w2n k*B).
rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with W;lia]. }
assert(Val:w2n l+W*(w2n(word_lsr a 32)*w2n(word_lsr b 32)+
(w2n(word_lsr m 32)+(w2n k*B+w2n e)))=w2n a*w2n b).
{ rewrite A,C. nia. }
assert(X:w2n a<W)by exact(w2n_lt a).
assert(Y:w2n b<W)by exact(w2n_lt b).
rewrite(proj1 WORD_ADD_0).
assert(S1:w2n(word_lsl k 32+e)%w=w2n k*B+w2n e).
{ rewrite Ydud,Sk by(rewrite Sk;lia). reflexivity. }
assert(S2:w2n(word_lsr m 32+(word_lsl k 32+e))%w=w2n(word_lsr m 32)+(w2n k*B+w2n e)).
{ rewrite Ydud,S1 by(rewrite S1,shr_hi;pose proof(word_hi m);lia). reflexivity. }
rewrite Ydud;rewrite S2,(YdDW _ _ AH BH);[exact Val|].
assert(w2n a*w2n b<W*W)by nia. lia.
Qed.
End QdcP.

Module Qb6z.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0 Qb9K QdcP.
Definition prod2(a b:word 64):=panSem.RStruct[ValWord(fst(YZ6 a b));ValWord(snd(YZ6 a b))].
Definition prod4(a b:word 64):=panSem.RStruct[ValWord(fst(YZ6 a b));ValWord(snd(YZ6 a b));zw;zw].
Lemma Yf46 {F} (s t:state 64 F)pc ls sh a w v :
lookup_code Yi(strlit "mul64x64") [ValWord a;ValWord w]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=prod2 a w.
Proof.
unfold lookup_code;rewrite YcYr;destruct(_ && _)%bool;[intros[= <- <- <-]|discriminate].
apply(YfUV _ _ a w);unfold Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord w));
repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YjKQ {F} (s t:state 64 F)a w v :
code s=Yi -> FLOOKUP(locals s) (strlit "a")=Some(word256 a) ->
FLOOKUP(locals s) (strlit "b")=Some(word256 w) ->
evaluate(Yh guestFn_u256_mul,s)=(Some(panSem.Return v),t) -> v=prod4 a w.
Proof.
intros C A B E;unfold Yh in E;cbn[guestFn_u256_mul body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(If ?g ?p _,_)] =>
assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite A,B;reflexivity);
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E;
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;
destruct(evaluate(p,s))as[[res|]u]eqn:U end.
- injection E as -> _;destruct(YdSK _ _ _ _ _ _ _ _ U)as(vs & pc & ls & sh & value & z & q & args & L & calc & R).
cbn[extra.OPT_MMAP eval]in args;rewrite A,B in args;injection args as <-.
rewrite C in L;pose proof(Yf46(dec_clock s)z _ _ _ a w value L calc)as ->.
apply YbOt in R;cbn[eval extra.OPT_MMAP set_var set_locals locals]in R;rewrite FLOOKUP_UPDATE in R;injection R as <-;reflexivity.
- destruct(Yhj _ _ _ _ _ _ _ U)as(vs & pc & ls & sh & value & z & q & args & L & calc & R & _).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;match type of R with context[eval ?st ?expr]=>destruct(eval st expr)end;[match type of R with context[if ?c then _ else _]=>destruct c end|];discriminate.
Qed.

Theorem Ylfj {F} (s t:state 64 F)a b v :
code s=Yi ->
FLOOKUP(locals s) (strlit "a")=Some(word256 a) ->
FLOOKUP(locals s) (strlit "b")=Some(word256 b) ->
evaluate(Yh guestFn_u256_mul,s)=(Some(panSem.Return v),t) ->
w2n a*w2n b<18446744073709551616 -> v=word256(n2w(w2n a*w2n b)).
Proof.
intros C A B E L. rewrite(YjKQ _ _ _ _ _ C A B E).
pose proof(Ycwr a b)as P.
assert(Z:snd(YZ6 a b)=n2w 0).
{ apply word_eq_w2n. change(w2n(n2w 0:word 64))with 0. lia. }
assert(X:fst(YZ6 a b)=n2w(w2n a*w2n b)).
{ apply word_eq_w2n. rewrite Z in P. change(w2n(n2w 0:word 64))with 0 in P.
rewrite w2n_n2w,N.mod_small by exact L. lia. }
unfold prod4. rewrite X,Z. reflexivity.
Qed.
End Qb6z.

Module Qbvf.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0 Qcph Qb9K QdcP Qb6z.
Import backend_common.
Local Opaque Yi evaluate.
Local Abbreviation W := (18446744073709551616%N).
Definition Yxa(a b c d:word 64):=w2n a+W*(w2n b+W*(w2n c+W*w2n d)).
Definition Y39(a b c d:word 64):=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d].
Lemma YjKD {F} dst sh a b p(s t:state 64 F)out x y :
evaluate(DecCall dst sh(strlit "mul64x64") [a;b]p,s)=(Some(panSem.Return out),t) ->
code s=Yi ->eval s a=Some(ValWord x) ->eval s b=Some(ValWord y) ->
exists z u:state 64 F,code z=Yi /\ evaluate(p,set_var dst(prod2 x y) (set_locals(locals s)z))=(Some(panSem.Return out),u).
Proof.
intros E C A B;destruct(YdSK _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & u & args & L & calc & R).
cbn[extra.OPT_MMAP]in args;rewrite A,B in args;injection args as <-.
rewrite C in L;pose proof(Yf46(dec_clock s)z _ _ _ x y _ L calc)as ->.
exists z,u;split;[rewrite(evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Definition YgG8(v:panSem.v 64)n :=
exists a b c d e f g h,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\
Yxa a b c d+W*W*W*W*Yxa e f g h=n.
Lemma YkhQ a : prod2 a(n2w 0)=zero128.
Proof.
pose proof(Ycwr a(n2w 0))as H. change(w2n(n2w 0:word 64))with 0 in H.
assert(L:fst(YZ6 a(n2w 0))=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
assert(R:snd(YZ6 a(n2w 0))=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
unfold prod2. rewrite L,R. reflexivity.
Qed.
Local Opaque YZ6 word_add_carry.
Lemma YgGG(a b:word 64)v :
pan_primop AddCarry[ValWord a;ValWord b;ValWord(n2w 0)]=Some v ->
exists r k,v=panSem.RStruct[ValWord r;ValWord k] /\ w2n k<=1 /\
w2n r+W*w2n k=w2n a+w2n b.
Proof.
intro Q. change((let '(r,k):=word_add_carry a b(n2w 0)in Some(panSem.RStruct[ValWord r;ValWord k]))=Some v)in Q.
destruct(word_add_carry a b(n2w 0))as[r k]eqn:K. injection Q as <-.
exists r,k. split;[reflexivity|exact(Yegl _ _ _ _ K)].
Qed.
Lemma YkgQ(a:word 64)v :
pan_primop AddCarry[ValWord a;ValWord(n2w 0);ValWord(n2w 0)]=Some v ->
v=panSem.RStruct[ValWord a;ValWord(n2w 0)].
Proof.
intros P. destruct(YgGG _ _ _ P)as(r&k&->&K&L).
change(w2n(n2w 0:word 64))with 0 in L.
assert(w2n a<W)by exact(w2n_lt a).
assert(r=a)by(apply word_eq_w2n;lia).
assert(k=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
subst;reflexivity.
Qed.
Lemma YiTA {F} (s t:state 64 F)a b c d w v :
code s=Yi -> FLOOKUP(locals s) (strlit "a")=Some(Y39 a b c d) ->
FLOOKUP(locals s) (strlit "b")=Some(word256 w) ->
evaluate(Yh guestFn_u256_mul_full,s)=(Some(panSem.Return v),t) ->
YgG8 v(Yxa a b c d*w2n w).
Proof.
intros C A B E;unfold Yh in E;cbn[guestFn_u256_mul_full body]in E.
Ltac read_operand A B :=
cbn[eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;
repeat match goal with |- context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x|change q with y]end;
first[rewrite A|rewrite B];reflexivity.
Ltac launch_mul A B E :=
let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in
let D:=fresh "D" in
edestruct(YjKD _ _ _ _ _ _ _ _ _ _ E ltac:(cbn[set_var set_locals code];assumption)
ltac:(read_operand A B)ltac:(read_operand A B))as(z & u & Cz & D);clear E;rename D into E.
do 16 launch_mul A B E.
rewrite !YkhQ in E.
Ltac fullstep E :=
let D:=fresh "Rhs" in let E':=fresh "E'" in let P:=fresh "P" in
lazymatch type of E with
| evaluate(Dec _ _ _ _,_)=_ =>
destruct(returned_decl _ _ _ _ _ _ _ E)as(? & ? & D & E' & _);clear E;rename E' into E;injection D as <-
| evaluate(Seq(Assign _ _ _)_,_)=_ =>
destruct(Yfol _ _ _ _ _ _ E)as(? & D & E');clear E;rename E' into E;injection D as <-
| evaluate(Seq(Primitive _ _ _)_,_)=_ =>
destruct(Yc6i _ _ _ _ _ _ _ E)as(? & ? & D & P & E');clear E;rename E' into E;injection D as <-;
first[apply YkgQ in P;subst | let K:=fresh "Carry" in let S:=fresh "Sum" in destruct(YgGG _ _ _ P)as(?&?&->&K&S);clear P]
end.
repeat fullstep E.
apply YbOt in E;injection E as <-.
repeat rewrite(proj1 WORD_ADD_0)in *.
repeat rewrite(proj2 WORD_ADD_0)in *.
do 8 eexists. split;[reflexivity|].
repeat match goal with H:context[w2n(?p+?q)%w] |- _ =>
rewrite(Ydud p q)in H by lia end.
pose proof(Ycwr a w)as A0. pose proof(Ycwr b w)as A1.
pose proof(Ycwr c w)as A2. pose proof(Ycwr d w)as A3.
unfold Yxa. change(w2n(n2w 0:word 64))with 0.
rewrite !N.mul_add_distr_r. repeat rewrite <-N.mul_assoc. lia.
Qed.
End Qbvf.

Module Qa0D.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm Qbx6.
Import QaBR.

Lemma YhKm h lo i :
i<32 -> (h*2^32+lo)/2^i mod 2 = lo/2^i mod 2.
Proof.
intros I. replace(h*2^32+lo)with(lo+(h*2^(31-i)*2)*2^i).
2:{ replace(h*2^(31-i)*2*2^i)with(h*2^(31-i+1+i))
by(rewrite !N.pow_add_r;change(2^1)with 2;ring).
replace(31-i+1+i)with 32 by lia. lia. }
rewrite N.div_add by(apply N.pow_nonzero;lia).
rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma joined_value(lo r u v:word 64)i :
i<32 -> w2n r<2^32 ->
wordLang.word_sh ast.Lsl r(w2n(n2w 1:word 64))=Some u ->
wordLang.word_sh ast.Lsr lo(w2n(n2w i:word 64))=Some v ->
w2n(word_or u(word_or(word_and v(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0))) =
2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change(Some(word_lsl r 1)=Some u)in S. injection S as <-.
rewrite small_word in T by(unfold wrap;lia). unfold wordLang.word_sh in T.
replace(dimindex 64<=?i)with false in T by(symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change(Some(word_lsr lo i)=Some v)in T. injection T as <-.
replace(word_and(n2w 1) (word_1comp(n2w 0:word 64)))with(n2w 1:word 64)by(vm_compute;reflexivity).
assert(A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(Ymv lo)].
assert(2^i<>0)by(apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt(w2n lo/2^i)2 ltac:(lia))as B.
rewrite <- (n2w_w2n r)at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change(w2n(n2w 0:word 64))with 0.
change(w2n(n2w 1:word 64))with(N.ones 1).
change(dimindex 64-1<?1)with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change(2^1)with 2. repeat(rewrite(small_word(w2n lo / 2^i mod 2))by(unfold wrap in *;lia)). rewrite(small_word(w2n r * 2))by(unfold wrap in *;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in *;lia). lia.
Qed.
Lemma q_push i q t :
0<i -> i<=32 -> q*2^i<2^32 ->
wordLang.word_sh ast.Lsl(n2w 1:word 64) (w2n(n2w(i-1):word 64))=Some t ->
word_or(n2w(q*2^i)) (word_or t(n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by(unfold wrap;lia).
apply YaWE in S;[subst t|lia]. rewrite word_lsl_n2w.
change(dimindex 64-1)with 63. destruct(N.ltb_spec 63(i-1));[lia|].
assert(A:2^(i-1)<2^i)by(apply N.pow_lt_mono_r;lia).
assert(B:2^i<=2^32)by(apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in *;lia).
rewrite n2w_w2n,small_word by(unfold wrap in *;lia). rewrite N.lor_comm. rewrite(pack_lanes _ q _ A).
replace(q*2^i)with(q*(2*2^(i-1)))by(rewrite <-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity).
f_equal;ring.
Qed.
Definition Yepz(vs:list(panSem.v 64)) (_:world) :=
exists h l d,vs=[ValWord h;ValWord l;ValWord d] /\ w2n h<w2n d /\ w2n l<2^32 /\ w2n d<2^32.
Definition YbX5(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=
exists h l d q r,vs=[ValWord h;ValWord l;ValWord d] /\ v=panSem.RStruct[ValWord q;ValWord r] /\
w'=w /\ YUs(w2n h*2^32+w2n l) (w2n d)1(w2n q) (w2n r).
Definition Ykdr(lo d h:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,
i<=32 /\ YUs(w2n h*2^32+w2n lo) (w2n d) (2^i)q(w2n r) /\ q*2^i<2^32 /\
l=[(strlit "i",ValWord(n2w i));(strlit "r",ValWord r);(strlit "q",ValWord(n2w(q*2^i)));(strlit "hi",ValWord h);(strlit "lo",ValWord lo);(strlit "d",ValWord d)] /\u=w /\ a+100*i<=3300.
Theorem YfRl F:@spec_ok F(strlit "div64by32") (tracked Yepz 4000 YbX5).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YfRj eq_refl).
intros vs w kx kr Sh((h&lo&d&->&H&L&D)&Hx&Hr). clear Sh.
unfold guestFn_div64by32;open_step;walk;try(apply Hx;unfold after in *;lia).
apply(YfE(Ykdr lo d h w)).
{ exists 32,0,h;split;[lia|]. split.
- apply Yclu;[exact H|]. symmetry. apply N.div_unique with(r:=w2n lo);nia.
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a(i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YbqP by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
all: assert(I:i-1<32)by lia;
pose proof(joined_value lo r w0 w1(i-1)I ltac:(pose proof(proj1 P);lia)Sh Sh0)as J;
remember(word_or w0(word_or(word_and w1(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0)))as t;
assert(Pow:2^i=2^(i-1)*2)by
(rewrite N.mul_comm,<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity);
pose proof P as P';rewrite Pow in P';
pose proof(division_bit _ _ _ _ _ _(N.pow_nonzero 2(i-1)ltac:(lia))P' (eq_sym(YhKm(w2n h) (w2n lo)_ I)))as V;
cbv zeta in V;rewrite <- J in V.
+ apply Yv4 in H1. cbn[word_cmp]in H1. rewrite YqS in H1.
apply Bool.negb_true_iff,N.ltb_ge in H1.
rewrite(proj2(N.leb_le _ _)H1)in V.
rewrite(q_push i q w2 H0 Le Low Sh1).
exists(i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
* assert(U:q<2^(32-i)).
{ apply N.mul_lt_mono_pos_r with(p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite <-N.pow_add_r. replace(32-i+i)with 32 by lia. exact Low. }
assert(W:2^32=2^(32-i)*2^i)by(rewrite <-N.pow_add_r;f_equal;lia).
pose proof(N.mul_le_mono_r _ _(2^i) (ltac:(lia):q+1<=2^(32-i))). nia.
* split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
+ apply YAx in H1. cbn[word_cmp]in H1. rewrite YqS in H1.
apply Bool.negb_false_iff,N.ltb_lt in H1.
rewrite(proj2(N.leb_gt _ _)H1)in V.
exists(i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace(2*q*2^(i-1))with(q*2^i)by(rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
- apply YAx in G. rewrite Qa0C.small_less in G by lia.
apply N.ltb_ge in G. assert(i=0)by lia. subst i.
split;[apply Hx;unfold after in *;lia|]. apply Hr;[unfold after in *;lia|].
exists h,lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in *;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End Qa0D.

Module QaNd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx Qbx6 Qa0D.
Definition radix32:N:=2^32.
Definition limb(a i:N) := a/radix32^i mod radix32.
Lemma Yaj5 a i:limb a i<radix32.
Proof. unfold limb. apply N.mod_lt;discriminate. Qed.

Lemma YeVo a d i q r c s :
YUs a d(radix32^(i+1))q r ->
YUs(r*radix32+limb a i)d 1 c s ->
YUs a d(radix32^i) (radix32*q+c)s /\ limb(a/d)i=c.
Proof.
intros P S. assert(C:c<radix32).
{ destruct P as[R _]. destruct S as[_ H]. rewrite N.div_1_r in H.
pose proof(Yaj5 a i). nia. }
rewrite N.pow_add_r,N.pow_1_r in P.
assert(Next:YUs a d(radix32^i) (radix32*q+c)s).
{ apply(YepD a d(radix32^i)radix32 q r(limb a i));try exact P;try reflexivity.
- apply N.pow_nonzero;discriminate.
- discriminate.
- destruct S as[_ E]. rewrite N.div_1_r in E. rewrite N.mul_comm. exact E.
- exact(proj1 S). }
split;[exact Next|]. destruct Next as[L E].
assert(Q:a/radix32^i/d=radix32*q+c)by(symmetry;apply N.div_unique with(r:=s);assumption).
unfold limb. rewrite N.Div0.div_div,(N.mul_comm d),<-N.Div0.div_div,Q.
rewrite N.add_comm,(N.mul_comm radix32),N.Div0.mod_add,N.mod_small by exact C. reflexivity.
Qed.

Definition cell(p:word 64) (i:N) := (p+n2w i*n2w 8)%w.
Definition YLj(w:world)p a low high :=
forall i,low<=i -> i<high -> w2n(YiT w p i)=limb a i.
Definition Yivc(p q:word 64) :=
forall i j,i<8 -> j<8 -> cell p i<>cell q j.
Definition Ye8c a d(vs:list(panSem.v 64)) (w:world) :=
exists q r u m v,vs=[ValWord q;ValWord r;ValWord u;ValWord(n2w m);ValWord v;ValWord(n2w 1)] /\
m<=8 /\ a<radix32^m /\ 0<d /\ d<radix32 /\ w2n(YgV w v)=d /\ YLj w u a 0 m /\
YLj w q 0 m 8 /\ Yivc q u /\ (forall i,i<8 -> r<>cell q i).
Definition Ya0c a d(vs:list(panSem.v 64)) (w0:world) (_:panSem.v 64) (w:world) :=
wg w=wg w0 /\
exists q tail,vs=ValWord q::tail /\ YLj w q(a/d)0 8.
Definition Yg7t(w0:world)E a d q u m(l:env) (w:world) (cost:N) :=
wg w=wg w0 /\ exists j c k,j<=m /\ YUs a d(radix32^j)c(w2n k) /\
YLj w q(a/d)j 8 /\ YLj w u a 0 j /\
l=upd(strlit "j") (ValWord(n2w j)) (upd(strlit "k") (ValWord k)E) /\ cost+4100*j<=80000.
Definition short_table:specs:=[(strlit "div64by32",tracked Yepz 4000 YbX5)].
Lemma Yg6V F:@specs_ok F short_table.
Proof. apply specs_cons;[apply YfRl|apply specs_nil]. Qed.
Theorem single_spec F a d:@spec_ok F(strlit "divmnu") (tracked(Ye8c a d)YSb(Ya0c a d)).
Proof.
apply(body_ok F short_table 40 _ _ _ _ _(Yg6V F)YcrO eq_refl).
intros vs w kx kr Sh((q&r&u&m&v&->&M&A&D&B&V&U&Q&Sep&Out)&Hx&Hr). clear Sh.
unfold guestFn_divmnu,short_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
2:{ discriminate First. }
lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(YfE(Yg7t w l a d q u m))end.
{ split;[reflexivity|]. exists m,0,(n2w 0). split;[lia|]. split.
- apply Yclu;[exact D|apply N.div_small;exact A].
- split.
+ intros i I J. rewrite Q by lia. unfold limb.
assert(L:a/d<radix32^i).
{ apply N.Div0.div_lt_upper_bound.
assert(radix32^m<=radix32^i)by(apply N.pow_le_mono_r;[discriminate|lia]). nia. }
rewrite N.div_small by(pose proof(N.pow_nonzero radix32 i ltac:(discriminate));lia).
rewrite N.div_small by exact L. reflexivity.
+ split;[exact U|]. split;[reflexivity|unfold after;lia]. }
intros l w1 cost(Glob&j&c&k&Le&P&T&Read&->&Pay);enter Hx.
- apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
+ do 3 eexists. split;[reflexivity|]. rewrite V. split;[exact(proj1 P)|].
split;[change(w2n(YiT w1 u(j-1))<radix32);rewrite Read by lia;apply Yaj5|exact B].
+ match goal with X:YbX5 _ _ _ _ |- _ =>
destruct X as(h1&l1&d1&q1&r1&Eq&Ret&W&QR);
injection Eq as E1 E2 E3;subst h1 l1 d1;injection Ret as E4;subst l;subst w'
end.
rewrite V in QR. change(YUs(w2n k*radix32+w2n(YiT w1 u(j-1)))d 1(w2n q1) (w2n r1))in QR.
rewrite Read in QR by lia.
assert(J:j-1+1=j)by lia.
destruct(YeVo a d(j-1)c(w2n k)_ _ ltac:(rewrite J;exact P)QR)as[Next Val].
lwalk;fin Hx.
split;[exact Glob|]. exists(j-1),(radix32*c+w2n q1),r1. split;[lia|]. split;[exact Next|]. split.
* intros i I Y. rewrite Ybqt by lia. destruct(N.eqb_spec(j-1)i);[subst i;symmetry;exact Val|apply T;lia].
* split.
-- intros i I Y. rewrite <- Read by lia. unfold YiT,YgV,stored;cbn[wm].
destruct(decide _)as[X|X];[exfalso;exact(Sep(j-1)i ltac:(lia)ltac:(lia)X)|reflexivity].
-- split;[reflexivity|unfold after in *;lia].
- apply YAx in G. cbn[word_cmp]in G. rewrite YqS in G.
rewrite small_word in G by(unfold wrap;lia). rewrite small_word in G by(unfold wrap;lia).
apply N.ltb_ge in G. assert(j=0)by lia. subst j.
lwalk;fin Hx. apply Hr;[unfold after,YSb,round_price in *;lia|].
split;[exact Glob|]. exists q. eexists. split;[reflexivity|]. intros i I Y. rewrite <-T by lia.
unfold YiT,YgV,stored;cbn[wm]. destruct(decide _)as[X|X];[exfalso;exact(Out i Y X)|reflexivity].
Qed.
End QaNd.

Module Qczc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QaNd Qbvf.
Lemma Yj5p(a:word 64)b :
(w2n a+wrap*b)/wrap=b.
Proof. rewrite N.mul_comm,N.div_add by(unfold wrap;discriminate).
rewrite N.div_small by apply Ymv. reflexivity. Qed.
Lemma Yj5b(a:word 64)b i:
limb(w2n a+wrap*b) (2+i)=limb b i.
Proof. unfold limb. rewrite N.pow_add_r,<-N.Div0.div_div.
change(radix32^2)with wrap;rewrite Yj5p;reflexivity. Qed.
Lemma pair_low(a:word 64)b:limb(w2n a+wrap*b)0=w2n a mod radix32.
Proof.
unfold limb;rewrite N.pow_0_r,N.div_1_r.
change wrap with(radix32*radix32);rewrite <-N.mul_assoc,(N.mul_comm radix32(radix32*b)),N.Div0.mod_add;reflexivity.
Qed.
Lemma pair_high(a:word 64)b:limb(w2n a+wrap*b)1=w2n a/radix32.
Proof.
unfold limb;rewrite N.pow_1_r. change wrap with(radix32*radix32).
rewrite <-N.mul_assoc,(N.mul_comm radix32(radix32*b)),N.div_add by discriminate.
rewrite(N.mul_comm radix32 b),N.Div0.mod_add,N.mod_small by apply Yeyr. reflexivity.
Qed.
Definition YcPI(vs:list(panSem.v 64)) (w:world) (_:panSem.v 64) (w':world):Prop:=
forall p a b c d,vs=[ValWord p;Y39 a b c d] ->
wg w'=wg w /\ YLj w' p(Yxa a b c d)0 8 /\
forall x,(forall i,i<8 ->cell p i<>x) ->YgV w' x=YgV w x.
Theorem Yduf F:@spec_ok F(strlit "u256_to_digits") (tracked YbiP 200 YcPI).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YcwQ eq_refl).
intros vs w kx kr Sh(Few & Hx & Hr).
destruct vs as[|[[p]|?|? ?] [|x[|? ?]]];try discriminate Sh;try contradiction Few;clear Sh.
cbn[YbiP four]in Few.
destruct x as[?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]]|? ?];try contradiction Few;clear Few.
unfold guestFn_u256_to_digits;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after in *;lia|].
repeat match goal with H:ordinaryDomain _ |- _=>clear H end.
repeat match goal with H:wordLang.word_sh ast.Lsr _ _=Some _ |- _=>apply YgXC in H end.
intros p' a' b' c' d' E;unfold Y39 in E;injection E as <- <- <- <- <-;split;[reflexivity|].
match goal with |-context[YLj ?W p]=>match W with context[stored(stored(stored(stored(stored(stored(stored(stored w p ?c0)_ ?c1)_ ?c2)_ ?c3)_ ?c4)_ ?c5)_ ?c6)_ ?c7]=>pose proof(YfSF w p c0 c1 c2 c3 c4 c5 c6 c7)as At end end.
cbv zeta in At;destruct At as(A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
split.
- intros j _ Hj;assert(j=0\/j=1\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7)as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]by lia.
all:rewrite ?A0,?A1,?A2,?A3,?A4,?A5,?A6,?A7,?YbJP.
all:unfold Yxa;change 18446744073709551616 with wrap.
all:try match goal with H:w2n ?x=_ |-w2n ?x=_=>rewrite H end.
all:repeat match goal with |- _=limb(w2n ?x+wrap*?y) ?i=>
let j:=eval compute in(i-2)in change(limb(w2n x+wrap*y)i)with(limb(w2n x+wrap*y) (2+j));rewrite(Yj5b x y j)end.
all:try rewrite pair_low;try rewrite pair_high;try reflexivity.
+ unfold limb;rewrite N.pow_0_r,N.div_1_r;reflexivity.
+ unfold limb;rewrite N.pow_1_r,N.mod_small by apply Yeyr;reflexivity.
- intros x Sep.
assert(S: p<>x /\ (p+n2w 8)%w<>x /\ (p+n2w 16)%w<>x /\ (p+n2w 24)%w<>x /\ (p+n2w 32)%w<>x /\ (p+n2w 40)%w<>x /\ (p+n2w 48)%w<>x /\ (p+n2w 56)%w<>x).
{ repeat split;[specialize(Sep 0 eq_refl)|specialize(Sep 1 eq_refl)|specialize(Sep 2 eq_refl)|specialize(Sep 3 eq_refl)|specialize(Sep 4 eq_refl)|specialize(Sep 5 eq_refl)|specialize(Sep 6 eq_refl)|specialize(Sep 7 eq_refl)];
unfold cell in Sep;rewrite word_mul_n2w in Sep;cbn[N.mul Pos.mul]in Sep;try rewrite(proj1 WORD_ADD_0)in Sep;exact Sep. }
destruct S as(S0&S1&S2&S3&S4&S5&S6&S7).
unfold YgV,stored;cbn[wm];repeat(destruct(decide _);[contradiction|]);reflexivity.
Qed.
End Qczc.

Module QdcQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QaNd.
Definition YbGp(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world):Prop:=match vs with
[panSem.Val(Word p);panSem.Val(Word n)]=>w'=w /\exists r,v=ValWord(n2w r) /\r<=w2n n /\(forall j,r<=j ->j<w2n n ->YiT w p j=n2w 0) /\(0<r ->YiT w p(r-1)<>n2w 0)|_=>False end.
Theorem YfU2 F:@spec_ok F(strlit "digits_len") (tracked word_pair 1000 YbGp).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YeEU eq_refl).
intros vs w kx kr Sh(Few & Hx & Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite <-(n2w_w2n n)in *;rewrite small_word in * by apply Ymv;set(m:=w2n n)in *;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[YbGp]in Hr;rewrite Vm in Hr.
apply(YfE(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i & Le & -> & -> & Zero & Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YbqP by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
+ apply Hr;[unfold after in *;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[exact Zero|intros _;apply Yv4 in H1;cbn[word_cmp]in H1;exact(YdH3 _ H1)]]]]].
+ exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in *;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_ |- _=>apply YAx in H1;exact(Yd6G _ H1)end.
- assert(i=0)as -> by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YAx in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after in *;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[exact Zero|lia]]]]].
Qed.

Lemma Yiyw a m r : a<radix32^m ->r<=m ->
(forall j,r<=j ->j<m ->limb a j=0) ->a<radix32^r.
Proof.
revert r;induction m using N.peano_ind;intros r A R Z.
- assert(r=0)by lia;subst;exact A.
- destruct(N.eq_dec r(N.succ m))as[->|D];[exact A|].
apply IHm;[|lia|intros;apply Z;lia].
specialize(Z m ltac:(lia)ltac:(lia));unfold limb in Z.
rewrite N.mod_small in Z by(apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|rewrite N.pow_succ_r',N.mul_comm in A;exact A]).
pose proof(N.div_mod a(radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
pose proof(N.mod_lt a(radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
rewrite Z,N.mul_0_r in *;lia.
Qed.
Lemma YcXK w p a m r:
a<radix32^m ->YLj w p a 0 m ->r<=m ->
(forall j,r<=j ->j<m ->YiT w p j=n2w 0) ->
(0<r ->YiT w p(r-1)<>n2w 0) ->
a<radix32^r /\ (0<r ->radix32^(r-1)<=a).
Proof.
intros A D R Z T;split.
- eapply Yiyw;[exact A|exact R|]. intros j L U.
rewrite <-(D j ltac:(lia)U),Z by assumption;reflexivity.
- intro P;destruct(N.le_gt_cases(radix32^(r-1))a)as[L|L];[exact L|].
exfalso;apply T;[exact P|]. apply word_eq_w2n;rewrite D by lia.
unfold limb;rewrite N.div_small by lia;reflexivity.
Qed.
Lemma YfRE w p d r :
0<d -> d<2^34 ->YLj w p d 0 8 ->r<=8 ->
(forall j,r<=j ->j<8 ->YiT w p j=n2w 0) ->
(0<r ->YiT w p(r-1)<>n2w 0) ->
(r=1 /\ d<radix32) \/ (r=2 /\ radix32<=d /\ 1<=limb d 1<=3).
Proof.
intros P B D R Z T.
destruct(YcXK w p d 8 r ltac:(change(d<2^256);lia)D R Z T)as[U L].
assert(0<r)by(destruct(N.eq_dec r 0)as[->|];[change(d<1)in U;lia|lia]).
specialize(L H).
assert(r<=2).
{ destruct(N.le_gt_cases r 2);[assumption|].
assert(radix32^2<=radix32^(r-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
change(2^64<=radix32^(r-1))in H1;lia. }
destruct(N.eq_dec r 1)as[->|];[left;split;[reflexivity|exact U]|].
assert(r=2)by lia;subst r;right;split;[reflexivity|].
change(radix32<=d)in L;split;[exact L|].
unfold limb;rewrite N.pow_1_r.
assert(d/radix32<4)by(apply N.div_lt_upper_bound;[discriminate|exact B]).
rewrite N.mod_small by(unfold radix32 in *;lia).
split;[apply N.div_le_lower_bound;[discriminate|rewrite N.mul_1_r;exact L]|lia].
Qed.
End QdcQ.

Module QaSc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QaNd.
Definition area(base:word 64) (off:N):=(base+n2w off)%w.
Lemma Yamn base x y i j :
x+8*i<1024 -> y+8*j<1024 ->x+8*i<>y+8*j ->
cell(area base x)i<>cell(area base y)j.
Proof.
intros A B H E. unfold cell,area in E.
rewrite !word_mul_n2w,<-!WORD_ADD_ASSOC,!word_add_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Lemma Y9m w p i c q j:cell p i<>cell q j ->
YiT(stored w(cell p i)c)q j=YiT w q j.
Proof.
unfold YiT,YgV,stored,cell;cbn[wm]. intro D;destruct(decide _);[contradiction|reflexivity].
Qed.
Definition YepA base w a d:=
wg w(strlit "u256_ws")=Some(ValWord base) /\
YLj w(area base 424)a 0 8 /\ YLj w(area base 560)d 0 8.
Definition cleared base w a d m:=YepA base w a d /\ YLj w(area base 216)0 0 m.
Lemma YfEe base w a d i:i<16 ->cleared base w a d i ->
cleared base(stored w(cell(area base 216)i) (n2w 0))a d(i+1).
Proof.
intros I((G&U&V)&Q);split.
- split;[exact G|];split;intros j L B;rewrite Y9m by(apply Yamn;lia);auto.
- intros j L B;unfold cell;rewrite Ybqt by lia.
destruct(N.eqb_spec i j);[|apply Q;lia].
unfold limb;rewrite N.Div0.div_0_l;reflexivity.
Qed.
Lemma YfEn base w a d i:i<8 ->cleared base w a d 16 ->
cleared base(stored w(cell(area base 352)i) (n2w 0))a d 16.
Proof.
intros I((G&U&V)&Q);split;[split;[exact G|split]|];intros j L B;rewrite Y9m by(apply Yamn;lia);auto.
Qed.
Definition Yepx base m n :=[ValWord(area base 216);ValWord(area base 352);
ValWord(area base 424);ValWord(n2w m);ValWord(area base 560);ValWord(n2w n)].
Definition YcF6 a d n(vs:list(panSem.v 64))w:=
exists base m,vs=Yepx base m n /\ cleared base w a d 16 /\
m<=8 /\ n<=m /\ a<radix32^m /\ 0<d /\ d<2^34 /\
((n=1 /\ d<radix32) \/ (n=2 /\ radix32<=d /\ 1<=limb d 1<=3)).
Lemma YhsD a d vs w:YcF6 a d 1 vs w -> Ye8c a d vs w.
Proof.
intros(base&m&->&((G&U&V)&Q)&M&L&A&D&B&[(E&S)|(E&_) ]);[|discriminate].
exists(area base 216),(area base 352),(area base 424),m,(area base 560).
split;[reflexivity|]. split;[exact M|]. split;[exact A|]. split;[exact D|]. split;[exact S|].
split.
- specialize(V 0 ltac:(lia)eq_refl);unfold YiT,limb in V.
rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0),N.pow_0_r,N.div_1_r,N.mod_small in V by exact S;exact V.
- split;[intros j J K;apply U;lia|]. split;[intros j J K;apply Q;lia|].
split;[intros i j I J;apply Yamn;lia|].
intros i I;pose proof(Yamn base 352 216 0 i ltac:(lia)ltac:(lia)ltac:(lia))as X.
unfold cell in X;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in X;exact X.
Qed.
Import QUx.
Definition ws_any a d(vs:list(panSem.v 64))w:=exists n,YcF6 a d n vs w.
Theorem ws_cases F a d :
@spec_ok F(strlit "divmnu") (tracked(YcF6 a d 2)YSb(Ya0c a d)) ->
@spec_ok F(strlit "divmnu") (tracked(ws_any a d)YSb(Ya0c a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh((n&X)&Hx&Hr).
assert(n=1 \/ n=2)by(destruct X as(?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as[->| ->].
- exact(single_spec F a d ps body sh Decl s w vs kx kr M W L Sh(conj(YhsD _ _ _ _ X) (conj Hx Hr))).
- exact(Two ps body sh Decl s w vs kx kr M W L Sh(conj X(conj Hx Hr))).
Qed.
End QaSc.

Module Qa4V.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ QaNd Qbvf Qczc QdcQ QaSc QaF0 Q0v.
Definition keep_read:=tracked(fun _ _=>True)100(fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F(strlit "digits_to_u256")keep_read.
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil Ycd9 eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked YbiP 200 YcPI);
(strlit "digits_len",tracked word_pair 1000 YbGp);
(strlit "divmnu",tracked(ws_any a d)YSb(Ya0c a d));
(strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F(strlit "divmnu") (tracked(YcF6 a d 2)YSb(Ya0c a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F(exact_calls a d).
Proof.
intro T;apply specs_cons;[apply Yduf|apply specs_cons;[apply YfU2|apply specs_cons;[apply ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d(vs:list(panSem.v 64))w:=
vs=[ValWord(area base 424);ValWord(n2w 8);word256(n2w d)] /\
wg w(strlit "u256_ws")=Some(ValWord base) /\ YLj w(area base 424)a 0 8 /\
a<2^256 /\ 0<d /\ d<2^34 /\ d<=a.
Definition exact_result base a d(_:list(panSem.v 64)) (w:world) (_:panSem.v 64)w':=
wg w' (strlit "u256_ws")=Some(ValWord base) /\ YLj w' (area base 216) (a/d)0 8.
Definition clear_state E base a d n target(l:env) (w:world) (k:N):Prop:=
exists i,i<=n /\ l=upd(strlit "i") (ValWord(n2w i))E /\ k+60*(n-i)<=target /\
cleared base w a d(if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d ->
@spec_ok F(strlit "digits_divmod") (tracked(exact_args base a d)YaqX(exact_result base a d)).
Proof.
intro T;apply(body_ok F(exact_calls a d)40 _ _ _ _ _(exact_calls_ok F a d T)Yclw eq_refl).
intros vs w kx kr Sh((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn[Yh body].
lwalk;fin2 Hx.
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as <-;injection H0 as <-;injection H1 as <-.
destruct(H3(area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0)eq_refl)as(GG&VV&Frame).
assert(E:Yxa(n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold Yxa;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:YLj w' (area base 424)a 0 8).
{ intros j L U. unfold YiT. rewrite Frame;[apply Read;lia|intros i I;apply Yamn;lia]. }
match goal with X:YbGp _ w' _ ?u,Y:YbGp _ ?u _ _ |- _=>
destruct Y as(->&m&Em&M&Zm&Tm);destruct X as(->&n&En&N&Zn&Tn);injection Em as ->;injection En as -> end.
change(w2n(n2w 8:word 64))with 8 in *.
destruct(YcXK _ _ a 8 m A UU M Zm Tm)as(Ma&_).
destruct(YcXK _ _ d 8 n ltac:(change(d<2^256);lia)VV N Zn Tn)as(_&Nd).
pose proof(YfRE _ _ d n D B VV N Zn Tn)as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with |- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(YfE(clear_state l base a d 16 5000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0)in U;lia]. }
intros l u e(i&Li&->&Pay&Cl);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply YfEe;assumption]]]. }
apply YAx in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16)by lia;subst i.
clear G;lwalk;fin2 Hx.
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0 |- _=>apply more_up in L;unfold wrap;lia end. }
match goal with |- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(YfE(clear_state l base a d 8 8000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply YfEn;assumption]]]. }
clear G;lwalk;fin2 Hx.
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,YaqX,YSb,round_price in *;lia|].
subst w'1.
match goal with Y:Ya0c _ _ _ _ _ _ |- _=>destruct Y as(Keep&q&tail&Eq&Ans);injection Eq as <- _ end.
split;[rewrite Keep;exact(proj1(proj1 Cl'))|exact Ans].
Qed.
End Qa4V.

Module QcnK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbvf QaF0 Q0v.
Definition YaPi a b c d x(vs:list(panSem.v 64)) (_:world) :=
vs=[Y39 a b c d;word256 x].
Definition YcXq a b c d(x:word 64) (_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=
w'=w /\ ((v=ValWord(n2w 1) /\ Yxa a b c d<w2n x) \/
(v=ValWord(n2w 0) /\ w2n x<=Yxa a b c d)).
Lemma Yi4c a b c d(x:word 64):
(b<>n2w 0 \/ c<>n2w 0 \/ d<>n2w 0) ->w2n x<=Yxa a b c d.
Proof.
intros H. pose proof(Ymv x)as L. unfold wrap in L.
assert(P:forall z:word 64,z<>n2w 0 ->0<w2n z).
{ intros z Z;destruct(N.eq_dec(w2n z)0)as[E|];[exfalso;apply Z;rewrite <- (n2w_w2n z),E;reflexivity|lia]. }
unfold Yxa;destruct H as[N|[N|N]];apply P in N;lia.
Qed.
Lemma YgmA F a b c d x:@spec_ok F(strlit "u256_lt")
(tracked(YaPi a b c d x)100(YcXq a b c d x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YcXp eq_refl).
intros vs w kx kr Sh(->&Hx&Hr);clear Sh.
unfold guestFn_u256_lt,Y39,word256,zw;cbn[Yh body];lwalk;try(apply Hx;unfold after;lia).
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:repeat match goal with
| E:(if word_cmp NotEqual ?t _ then _ else _)<>_ |- _=>apply Yv4 in E;apply YdH3 in E
| E:(if word_cmp NotEqual ?t _ then _ else _)=_ |- _=>apply YAx in E;apply Yd6G in E;subst t
| E:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply Yv4 in E;cbn[word_cmp]in E;rewrite YqS in E;apply N.ltb_lt in E
| E:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply YAx in E;cbn[word_cmp]in E;rewrite YqS in E;apply N.ltb_ge in E
end.
all:try solve[match goal with E:w2n ?y<w2n _ |- _=>change(w2n y<0)in E;lia end].
all:try solve[right;split;[reflexivity|apply Yi4c;auto]].
all:change(Yxa a(n2w 0) (n2w 0) (n2w 0))with(w2n a+0);rewrite N.add_0_r;first[left;split;[reflexivity|assumption]|right;split;[reflexivity|assumption]].
Qed.
End QcnK.

Module QcPP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ QaNd Qbvf QaBR.
Lemma Yjkj(x y:word 64): w2n x<radix32 -> w2n y<radix32 ->
w2n(word_or x(word_or(word_lsl y 32) (n2w 0)))=w2n x+w2n y*radix32.
Proof.
intros A B. rewrite <- (n2w_w2n y)at 1;rewrite word_lsl_n2w. change(dimindex 64-1)with 63.
cbn[N.ltb N.compare Pos.compare Pos.compare_cont].
unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,n2w_w2n. change(2^32)with radix32.
rewrite(small_word(w2n y*radix32))by(unfold wrap,radix32 in *;lia).
unfold radix32;rewrite pack_lanes by exact A. rewrite small_word by(unfold wrap,radix32 in *;lia).
reflexivity.
Qed.
Lemma YdDU a i:a/radix32^i=limb a i+radix32*(a/radix32^(i+1)).
Proof.
unfold limb;rewrite N.pow_add_r,N.pow_1_r,<-N.Div0.div_div.
rewrite N.add_comm. apply N.div_mod;discriminate.
Qed.
Lemma Yizt a: a<2^256 ->
a=(limb a 0+limb a 1*radix32)+wrap*((limb a 2+limb a 3*radix32)+
wrap*((limb a 4+limb a 5*radix32)+wrap*(limb a 6+limb a 7*radix32))).
Proof.
intros B. pose proof(YdDU a 0)as E.
rewrite N.pow_0_r,N.div_1_r in E.
do 7(cbn[N.add Pos.add Pos.succ Pos.add_carry]in E;rewrite(YdDU a _)in E).
cbn[N.add Pos.add Pos.succ Pos.add_carry]in E.
rewrite N.div_small in E by exact B. unfold wrap,radix32 in *;lia.
Qed.
Definition read_args a(vs:list(panSem.v 64))w :=exists p,vs=[ValWord p] /\ YLj w p a 0 8 /\ a<2^256.
Definition read_result a(_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=
w'=w /\ exists b c d e,v=Y39 b c d e /\ Yxa b c d e=a.
Lemma YdBK a w p i:YLj w p a 0 8 ->i+1<8 ->
w2n(word_or(YiT w p i) (word_or(word_lsl(YiT w p(i+1))32) (n2w 0)))=
limb a i+limb a(i+1)*radix32.
Proof.
intros D U. rewrite Yjkj;rewrite !D by lia;try apply Yaj5;reflexivity.
Qed.
Lemma YgMQ F a:@spec_ok F(strlit "digits_to_u256") (tracked(read_args a)100(read_result a)).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil Ycd9 eq_refl).
intros vs w kx kr Sh((p&->&D&B)&Hx&Hr);clear Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|].
unfold read_result;split;[reflexivity|]. do 4 eexists;split;[reflexivity|].
repeat match goal with H:wordLang.word_sh ast.Lsl _ _=Some ?y |- _=>apply YaWE in H;[subst y|reflexivity]end.
pose proof(YdBK a w p 0 D eq_refl)as L0.
pose proof(YdBK a w p 2 D eq_refl)as L2.
pose proof(YdBK a w p 4 D eq_refl)as L4.
pose proof(YdBK a w p 6 D eq_refl)as L6.
unfold YiT in L0,L2,L4,L6.
rewrite !word_mul_n2w in L0,L2,L4,L6.
cbn[N.add Pos.add Pos.succ Pos.add_carry N.mul Pos.mul]in L0,L2,L4,L6.
rewrite(proj1 WORD_ADD_0)in L0.
change(w2n(n2w 32:word 64))with 32.
unfold Yxa;rewrite L0,L2,L4,L6;symmetry;exact(Yizt a B).
Qed.
End QcPP.

Module QdcR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm Qbx6 QaBR.

Lemma joined_value(lo r u v:word 64)i :
i<64 -> w2n r<2^63 ->
wordLang.word_sh ast.Lsl r(w2n(n2w 1:word 64))=Some u ->
wordLang.word_sh ast.Lsr lo(w2n(n2w i:word 64))=Some v ->
w2n(word_or u(word_or(word_and v(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0))) =
2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change(Some(word_lsl r 1)=Some u)in S. injection S as <-.
rewrite small_word in T by(unfold wrap;lia). unfold wordLang.word_sh in T.
replace(dimindex 64<=?i)with false in T by(symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change(Some(word_lsr lo i)=Some v)in T. injection T as <-.
replace(word_and(n2w 1) (word_1comp(n2w 0:word 64)))with(n2w 1:word 64)by(vm_compute;reflexivity).
assert(A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(Ymv lo)].
assert(2^i<>0)by(apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt(w2n lo/2^i)2 ltac:(lia))as B.
rewrite <- (n2w_w2n r)at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change(w2n(n2w 0:word 64))with 0.
change(w2n(n2w 1:word 64))with(N.ones 1).
change(dimindex 64-1<?1)with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change(2^1)with 2. repeat(rewrite(small_word(w2n lo / 2^i mod 2))by(unfold wrap in *;lia)). rewrite(small_word(w2n r * 2))by(unfold wrap in *;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in *;lia). lia.
Qed.
Lemma q_push i q t :
0<i -> i<=64 -> q*2^i<2^64 ->
wordLang.word_sh ast.Lsl(n2w 1:word 64) (w2n(n2w(i-1):word 64))=Some t ->
word_or(n2w(q*2^i)) (word_or t(n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by(unfold wrap;lia).
apply YaWE in S;[subst t|lia]. rewrite word_lsl_n2w.
change(dimindex 64-1)with 63. destruct(N.ltb_spec 63(i-1));[lia|].
assert(A:2^(i-1)<2^i)by(apply N.pow_lt_mono_r;lia).
assert(B:2^i<=2^64)by(apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in *;lia).
rewrite n2w_w2n,small_word by(unfold wrap in *;lia). rewrite N.lor_comm. rewrite(pack_lanes _ q _ A).
replace(q*2^i)with(q*(2*2^(i-1)))by(rewrite <-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity).
f_equal;ring.
Qed.

Definition Ye9c(vs:list(panSem.v 64)) (_:world) :=
exists x d,vs=[ValWord x;ValWord d] /\ 0<w2n d /\ w2n d<=2^63.
Definition Yc90(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=
exists x d q r,vs=[ValWord x;ValWord d] /\ v=panSem.RStruct[ValWord q;ValWord r] /\
w'=w /\ YUs(w2n x) (w2n d)1(w2n q) (w2n r).
Definition Ylfb(x d:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,
i<=64 /\ YUs(w2n x) (w2n d) (2^i)q(w2n r) /\ q*2^i<2^64 /\
l=[(strlit "i",ValWord(n2w i));(strlit "r",ValWord r);(strlit "q",ValWord(n2w(q*2^i)));(strlit "a",ValWord x);(strlit "b",ValWord d)] /\u=w /\ a+100*i<=6500.
Theorem Yg8E F:@spec_ok F(strlit "udivmod") (tracked Ye9c 7000 Yc90).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil QavZ.Ye89 eq_refl).
intros vs w kx kr Sh((lo&d&->&H&D)&Hx&Hr). clear Sh.
unfold guestFn_udivmod;open_step;walk;try(apply Hx;unfold after in *;lia).
{ apply Yv4 in H0. cbn[word_cmp]in H0. apply bool_decide_spec in H0. subst d. change(0<0)in H. lia. }
{ match goal with X:context[word_cmp Lower _ _] |- _ => apply Yv4 in X;cbn[word_cmp]in X;rewrite YqS in X;apply N.ltb_lt in X end.
apply Hr;[unfold after;lia|]. exists lo,d,(n2w 0),lo. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. apply Yclu;[assumption|apply N.div_1_r]. }
apply(YfE(Ylfb lo d w)).
{ exists 64,0,(n2w 0). split;[lia|]. split.
- apply Yclu;[exact H|]. apply N.div_small. exact(Ymv lo).
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a(i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(Pos:0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YbqP by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
all: match goal with X:context[word_cmp NotLower _ _] |- _ => rename X into Cond end.
all: assert(I:i-1<64)by lia;
pose proof(joined_value lo r w0 w1(i-1)I ltac:(pose proof(proj1 P);lia)Sh Sh0)as J;
remember(word_or w0(word_or(word_and w1(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0)))as t;
assert(Pow:2^i=2^(i-1)*2)by
(rewrite N.mul_comm,<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity);
pose proof P as P';rewrite Pow in P';
pose proof(division_bit _ _ _ _ _ _(N.pow_nonzero 2(i-1)ltac:(lia))P' (eq_refl : (w2n lo/2^(i-1))mod 2=(w2n lo/2^(i-1))mod 2))as V;
cbv zeta in V;rewrite <- J in V.
+ apply Yv4 in Cond. cbn[word_cmp]in Cond. rewrite YqS in Cond.
apply Bool.negb_true_iff,N.ltb_ge in Cond.
rewrite(proj2(N.leb_le _ _)Cond)in V.
rewrite(q_push i q w2 Pos Le Low Sh1).
exists(i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
* assert(U:q<2^(64-i)).
{ apply N.mul_lt_mono_pos_r with(p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite <-N.pow_add_r. replace(64-i+i)with 64 by lia. exact Low. }
assert(W:2^64=2^(64-i)*2^i)by(rewrite <-N.pow_add_r;f_equal;lia).
pose proof(N.mul_le_mono_r _ _(2^i) (ltac:(lia):q+1<=2^(64-i))). nia.
* split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
+ apply YAx in Cond. cbn[word_cmp]in Cond. rewrite YqS in Cond.
apply Bool.negb_false_iff,N.ltb_lt in Cond.
rewrite(proj2(N.leb_gt _ _)Cond)in V.
exists(i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace(2*q*2^(i-1))with(q*2^i)by(rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
- apply YAx in G. rewrite Qa0C.small_less in G by lia.
apply N.ltb_ge in G. assert(i=0)by lia. subst i.
split;[apply Hx;unfold after in *;lia|]. apply Hr;[unfold after in *;lia|].
exists lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in *;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End QdcR.

Module Qb6A.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QUx QSm QaF0 Qfe Q0v Qbvf.
Lemma YcZO(a b:word 64):word_or a b=n2w 0 <-> a=n2w 0 /\ b=n2w 0.
Proof.
split;[|intros[-> ->];reflexivity].
intro E;apply(f_equal w2n)in E;unfold word_or in E;change(w2n(n2w 0:word 64))with 0 in E.
rewrite small_word in E by(apply(Ya6N _ _ 64 eq_refl);[exact(w2n_lt a)|exact(w2n_lt b)]).
apply N.lor_eq_0_iff in E as[A B];split;[rewrite <- (n2w_w2n a),A|rewrite <- (n2w_w2n b),B];reflexivity.
Qed.
Lemma YdIO(a b c d:word 64):
word_or a(word_or b(word_or c(word_or d(n2w 0))))=n2w 0 <-> Yxa a b c d=0.
Proof.
rewrite !YcZO. unfold Yxa.
split;[intros(->&->&->&->&_);reflexivity|].
intro H;repeat split;apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia.
Qed.
Definition Ydw1(vs:list(panSem.v 64)) (_:world)v(_:world) := forall x,vs=[ValWord x] ->v=word256 x.
Definition YbZD :=tracked(fun _ _=>True)100 Ydw1.
Lemma from_spec F:@spec_ok F(strlit "u256_from_word")YbZD.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil Yf10 eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[x]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_u256_from_word;open_step;walk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|intros y E;injection E as <-;reflexivity].
Qed.
Definition Yceo(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) := forall a b c d,vs=[Y39 a b c d] ->
exists z,v=ValWord z /\ (z=n2w 0 <-> Yxa a b c d<>0).
Definition Ycen:=tracked(fun _ _=>True)100 Yceo.
Lemma Yfk2 F:@spec_ok F(strlit "u256_is_zero")Ycen.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YeB9 eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[|xs|] [|? ?]];try discriminate Sh.
destruct xs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_u256_is_zero;open_step;lwalk;try(apply Hx;unfold after in *;lia).
assert(O:wordLang.word_op Or[a;b;c;d]=Some(word_or a(word_or b(word_or c(word_or d(n2w 0))))))by reflexivity.
rewrite O;lwalk;try(apply Hx;unfold after in *;lia).
all:apply Hr;[unfold after;lia|intros x y u v E;unfold Y39 in E;injection E as <- <- <- <-;eexists;split;[reflexivity|]].
all:rewrite <-YdIO;cbn[word_cmp]in H.
all:destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z|assert(NZ:word_or a(word_or b(word_or c(word_or d(n2w 0))))<>n2w 0)by(intro Y;match type of Z with ?b=false => assert(b=true)by(apply bool_decide_spec;exact Y)end;congruence)].
all:assert(Nz:(n2w 1:word 64)<>n2w 0)by(intro Y;apply(f_equal w2n)in Y;discriminate);intuition congruence.
Qed.
End Qb6A.

Module QdRs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ QaNd Qbvf Qczc QcPP QaSc Qa4V QcnK QdcR Qbx6 QaF0 Q0v Qb6A.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,
tracked(exact_args base a d)YaqX(exact_result base a d)vs w kx kr.
Definition both_calls a b c d x:specs:=[
(strlit "u256_lt",tracked(YaPi a b c d x)100(YcXq a b c d x));
(strlit "udivmod",tracked Ye9c 7000 Yc90);
(strlit "u256_to_digits",tracked YbiP 200 YcPI);
(strlit "digits_divmod",flex_digits(Yxa a b c d) (w2n x));
(strlit "digits_to_u256",tracked(read_args(Yxa a b c d/w2n x))100(read_result(Yxa a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F(Yxa a b c d) (w2n x) ->
@specs_ok F(both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply YgmA|apply specs_cons;[apply Yg8E|apply specs_cons;[apply Yduf|apply specs_cons;[|apply specs_cons;[apply YgMQ|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh(base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n(_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=
exists a b c d r s t u,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ Yxa a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal(n2w _) (n2w 1)then _ else _)=_ |- _=>discriminate H | H:(if word_cmp Equal(n2w 0) (n2w 1)then _ else _)<>_ |- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with |- _ /\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F(Yxa a b c d) (w2n x) ->
@spec_ok F(strlit "u256_divmod") (tracked(YaPi a b c d x)Yaio(result_pair(Yxa a b c d/w2n x))).
Proof.
intros P B T;apply(body_ok F(both_calls a b c d x)40 _ _ _ _ _(both_calls_ok F a b c d x T)YbUX eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold YaPi in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,Y39,word256,zw;cbn[Yh body];together;fin3 Hx.
{ apply Yv4 in H;cbn[word_cmp]in H;apply bool_decide_spec in H.
apply YcZO in H as[X _];subst x;change(0<0)in P;lia. }
{ reflexivity. }
match goal with Y:YcXq _ _ _ _ _ _ _ _ _ |- _=>destruct Y as(->&[(->&L)|(->&L)])end.
- unfold ValWord;together;fin3 Hx.
apply Hr;[unfold after,Yaio,YaqX,YSb,round_price in *;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;fin3 Hx.
+ exists a,x;split;[reflexivity|split;[exact P|lia]].
+ match goal with Y:Yc90 _ _ _ _ |- _=>destruct Y as(aa&xx&q&r&Eq&->&_&QR);injection Eq as <- <- end.
match goal with E:(if word_cmp Equal(word_or _ _)_ then _ else _)<>_ |- _=>
apply Yv4 in E;cbn[word_cmp]in E;apply bool_decide_spec in E;
rewrite !YcZO in E;destruct E as(->&->&->&_)end.
together;apply Hr;[unfold after,Yaio,YaqX,YSb,round_price in *;lia|].
do 8 eexists;split;[reflexivity|].
change(w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(YfRy _ _ _ _ QR)).
+ destruct v as[[base]|?|? ?];cbv beta iota;together;fin3 Hx.
destruct(H6(area base 424)a b c d eq_refl)as(GG&DD&_).
assert(Lim:Yxa a b c d<2^256).
{ clear;pose proof(Ymv a);pose proof(Ymv b);pose proof(Ymv c);pose proof(Ymv d);unfold Yxa,wrap in *;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;fin3 Hx|]. intros r u cost C(GU&Q);together;fin3 Hx.
match goal with Y:wg u _=Some ?z |- _=>is_var z;rewrite GU in Y;injection Y as <- end. unfold ValWord;cbv beta iota.
together;fin3 Hx.
{ exists(area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize(Yxa a b c d);intros y;nia. }
destruct H9 as(_&e&f&g&h&->&Ans).
destruct(quad_words r(eq_sym H7))as(r1&r2&r3&r4&->).
unfold Y39;cbv beta iota;together;fin3 Hx.
apply Hr;[unfold after,Yaio,YaqX,YSb,round_price in *;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End QdRs.

Module QcdZ.
Import NArith Lia.
Local Open Scope N_scope.

 
Definition YblT(n d i a:N) :=
1 <= i /\ i <= 1284 /\ a < 2^256 /\
(a = 0 \/ (0 < d /\
((514*d <= n /\ i <= 256 /\ 2^(i-1) <= a) \/
(n < 514*d /\ a*2^(i-1028) < 2^256)))).

Lemma YfdV n d a :
a < 2^256 -> (d=0 -> a=0) -> YblT n d 1 a.
Proof.
intros A Z. unfold YblT. split;[lia|]. split;[lia|]. split;[exact A|].
destruct(N.eq_dec a 0);[now left|]. right. split;[lia|].
destruct(N.le_gt_cases(514*d)n).
- left. change(514*d<=n /\ 1<=256 /\ 1<=a). lia.
- right. change(n<514*d /\ a*1<2^256). lia.
Qed.

Lemma Yd1U n d i a :
YblT n d i a -> a<>0 -> i<=1283 /\ 0<d.
Proof.
intros(_&I&_&[Z|[D[[_[J _]]|[_ A]]]])H;try lia.
assert(i<>1284);[intro E;subst i;change(a * 2^256 < 2^256)in A;lia|lia].
Qed.

Lemma YfdU n d i a b :
YblT n d i a -> a<>0 -> b<2^256 ->
b = (a*n)/(i*d) -> YblT n d(i+1)b.
Proof.
intros W H B E. destruct(Yd1U _ _ _ _ W H)as[I D].
destruct W as(Lo&_&_&[Z|[_[[L[J G]]|[L G]]]]);[contradiction| |].
- assert(Q:2*a<=b).
{ rewrite E. apply N.div_le_lower_bound;[nia|].
assert(T:2*(i*d)<=n)by nia. pose proof(N.mul_le_mono_l _ _ a T). nia. }
assert(P:2^((i+1)-1)<=b).
{ replace(i+1-1)with(N.succ(i-1))by lia.
rewrite N.pow_succ_r';lia. }
assert(i<>256).
{ intro T;subst i. change(2^256<=b)in P. lia. }
unfold YblT. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. left. repeat split;lia.
- unfold YblT. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. right. split;[exact L|].
destruct(N.le_gt_cases 1028 i)as[J|J].
+ assert(Q:(i*d)*b<=a*n)by(rewrite E;apply N.Div0.mul_div_le).
assert(T:2*n<i*d)by nia.
assert(R:2*b<=a).
{ destruct(N.eq_dec b 0);[lia|].
pose proof(proj1(N.mul_lt_mono_pos_l b _ _ ltac:(lia))T). nia. }
replace(i+1-1028)with(N.succ(i-1028))by lia.
rewrite N.pow_succ_r'. nia.
+ replace(i+1-1028)with 0 by lia. rewrite N.pow_0_r,N.mul_1_r. exact B.
Qed.
End QcdZ.

Module QcnL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbfg QaF0 Qfe Q0v Qbvf Qb6z QcdZ.
Definition YbeP(f:mlstring) := match YaFu f with Some n=>n|None=>0 end.
Lemma priced_return F f ps body sh(G:list(panSem.v 64)->Prop) (P:list(panSem.v 64)->panSem.v 64->Prop) :
YmF f ps body sh -> YaFu f=Some(YbeP f) ->
(forall(s t:state 64 F)vs v,code s=Yi ->
locals s=FEMPTY |++ ZIP(map fst ps,vs) ->
List.map snd ps=List.map(shape_of(a:=64))vs -> G vs ->
evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) ->
@spec_ok F f(tracked(fun vs _=>G vs) (YbeP f) (fun vs _ v _=>P vs v)).
Proof.
intros D C R ps' body' sh' D' s w vs kx kr M W L Sh(A & Hx & Hr)r t k E Nt K.
unfold YmF in D;rewrite D in D';injection D' as <- <- <-.
pose proof(@YaMl F _ _ _ _ _ D C s r t k M E Nt K)as Le.
destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YNF|].
apply Hr;[exact Le|eapply R;[exact(proj1 M)|exact L|exact Sh|exact A|exact E]].
Qed.
Definition YduR(vs:list(panSem.v 64)) :=exists a b,vs=[word256 a;word256 b] /\ w2n a*w2n b<2^64.
Definition YbeG(vs:list(panSem.v 64))v :=forall a b,vs=[word256 a;word256 b] ->v=word256(n2w(w2n a*w2n b)).
Definition Ydw8(vs:list(panSem.v 64)) :=exists a b c d w,vs=[Y39 a b c d;word256 w].
Definition YbZI(vs:list(panSem.v 64))v :=forall a b c d w,vs=[Y39 a b c d;word256 w] ->
YgG8 v(Yxa a b c d*w2n w).
Definition Yaw2 f G P:=tracked(fun vs _=>G vs) (YbeP f) (fun vs _ v _=>P vs v).
Local Transparent Yi guestAst.
Lemma full_decl:YmF(strlit "u256_mul_full")YbUD(Yh guestFn_u256_mul_full) (Comb[One;One;One;One;One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Example mul_costs:YbeP(strlit "u256_mul")<=100000 /\ YbeP(strlit "u256_mul_full")<=100000.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque Yi guestAst.
Lemma YesO F:@spec_ok F(strlit "u256_mul") (Yaw2(strlit "u256_mul")YduR YbeG).
Proof.
refine(priced_return F _ _ _ _ _ _ YgG7 _ _);[vm_compute;reflexivity|].
intros s t vs v C L _(a&b&->&B)E x y Eq. unfold word256 in Eq. injection Eq as <- <-.
eapply Ylfj;[exact C| | |exact E|exact B];rewrite L;reflexivity.
Qed.
Lemma YevJ F:@spec_ok F(strlit "u256_mul_full") (Yaw2(strlit "u256_mul_full")Ydw8 YbZI).
Proof.
refine(priced_return F _ _ _ _ _ _ full_decl _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ _ E a b c d w ->. eapply YiTA;[exact C| | |exact E];rewrite L;reflexivity.
Qed.
End QcnL.

Module QdcS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbfg QaF0 Qfe Q0v Qbvf Qb6z QcdZ QcnL Qb6A Qkp.
Definition small_quotient(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=
forall a b c d x,vs=[Y39 a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->
exists e f g h,v=Y39 e f g h /\ Yxa e f g h=Yxa a b c d/w2n x.
Definition div_op:=tracked(fun _ _=>True)YaDk small_quotient.
Definition trap_op:=Yaw2(strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[
(strlit "u256_from_word",YbZD);
(strlit "u256_is_zero",Ycen);
(strlit "u256_mul",Yaw2(strlit "u256_mul")YduR YbeG);
(strlit "u256_mul_full",Yaw2(strlit "u256_mul_full")Ydw8 YbZI);
(strlit "u256_div",div_op);
(strlit "u256_add",Ygt 100000);
(strlit "trap_with",trap_op)].
Local Transparent Yi guestAst.
Lemma add_decl:YmF(strlit "u256_add")YbUD(Yh guestFn_u256_add) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma taylor_ops_ok F:@spec_ok F(strlit "u256_div")div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply Yfk2|].
apply specs_cons;[apply YesO|].
apply specs_cons;[apply YevJ|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply(fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ YLJ _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(YNE _ _ _ E).
Qed.
Example trap_price:YbeP(strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
End QdcS.

Module QdRt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbfg QaF0 Qfe Q0v Qbvf Qb6z QcdZ QcnL Qb6A QdcS.
Definition blob_inputs(vs:list(panSem.v 64)) (_:world) :=exists n,vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 6000000000000000(fun _ _ _ _=>True).
Local Transparent Yi guestAst.
Lemma exp_decl:YmF(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yh guestFn_taylor_exponential) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque YbeP YaDk.
Ltac pay_series := unfold after in *;try rewrite quotient_work_value in *;
repeat match goal with H: ?X |- _ => lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den := (n2w 11684671:word 64).
Lemma quad_limit a b c d:Yxa a b c d<2^256.
Proof.
pose proof(Ymv a);pose proof(Ymv b);pose proof(Ymv c);pose proof(Ymv d).
unfold Yxa,wrap in *;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->
0<i*11684671 /\ i*11684671<2^34 /\ w2n(n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den)with 11684671;lia.
Qed.
Definition series(n:word 64) (l:env) (_:world) (k:N):Prop:=
exists i out a b c d z,
l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord(n2w i));(strlit "out",out);
(strlit "acc",Y39 a b c d);(strlit "num",word256 n);(strlit "den",word256 den);
(strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\
(z=n2w 0 <-> Yxa a b c d<>0) /\
YblT(w2n n)11684671 i(Yxa a b c d) /\ k+4500000000000*(1284-i)<=5900000000000000.
Ltac from_eq:=match goal with H:Ydw1[Val(Word ?x)]_ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with |- _ /\ _=>split end].
Lemma blob_spec F:@spec_ok F(strlit "u256_div")div_op ->@spec_ok F(strlit "taylor_exponential")blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _(taylor_ops_ok F D)exp_decl eq_refl).
intros vs w kx kr Sh((n&->)&Hx&Hr);destruct n as[[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as[MC FC].
unfold guestFn_taylor_exponential,taylor_ops,YbZD,Ycen,Yaw2,trap_op,div_op,Yaw2;open_step;twalk;try(apply Hx;pay_series).
{ exists(n2w 1),den;split;reflexivity. }
match goal with H:YbeG _ ?v |- _=>specialize(H(n2w 1)den eq_refl);subst v end.
match goal with H:Yceo _ _ ?v _ |- _=>destruct(H den(n2w 0) (n2w 0) (n2w 0)eq_refl)as(z&->&Nz)end.
apply(YfE(series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply YfdV;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k(i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W)as Lo. pose proof(proj1(proj2 W))as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;rewrite ?quotient_work_value in *;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:Yxa a b c d<>0).
{ apply Nz;cbn[word_cmp]in G;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(Yd1U _ _ _ _ W A))as Step.
match goal with H:YbZI _ ?p |- _=>destruct(H a b c d n eq_refl)as(aa&bb&cc&dd&ee&ff&gg&hh&->&P)end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or[ee;ff;gg;hh]=Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0))))))by reflexivity.
change(wordLang.word_op Or[ee;ff;gg;hh])with(Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists(n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step)as(_&L&V). rewrite V. clear -L. exact(N.lt_trans _(2^34) (2^64)L eq_refl). }
assert(High:Yxa ee ff gg hh=0).
{ apply YdIO. cbn[word_cmp]in H4. destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;exact E.
- apply(f_equal w2n)in H4;discriminate. }
destruct(limb_factor i Lo Step)as(Pos&Lim&V).
match goal with H:YbeG _ ?x |- _=>specialize(H(n2w i)den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w(i*11684671):word 64)=i*11684671)by(clear -Lim;apply small_word;unfold wrap;lia).
match goal with H:small_quotient _ _ ?q _ |- _=>
destruct(H aa bb cc dd(n2w(i*11684671))eq_refl ltac:(rewrite Di;exact Pos)ltac:(rewrite Di;exact Lim))as(j&l&m&o&->&Q)end.
match goal with H:Yceo _ _ ?x _ |- _=>destruct(H j l m o eq_refl)as(nz&->&Z)end.
exists(i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply YfdU;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B3:k3<=_,B4:k4<=_,B5:k5<=_ |- _=>clear -Pay H H1 H5 MC FC Step B3 B4 B5 end.
unfold after in *;rewrite quotient_work_value in *;lia.
Qed.
Theorem blob_price F:@spec_ok F(strlit "u256_div")div_op ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof.
intros D.
refine(Yta F[(strlit "taylor_exponential",blob_op)]10 _[strlit "excess_blob_gas"]_ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as[|x[|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn[Yh body];twalk;unfold after in *;try lia.
exists x;reflexivity.
Qed.
End QdRt.

Module QdRu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QavZ Qbvf Qa4V QcnK QdRs QaF0 Qfe Q0v QdcS QdRt.
Definition needed_two F:=forall a d,a<2^256 -> 0<d -> d<2^34 -> two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F ->
@spec_ok F(strlit "u256_div") (tracked(YaPi a b c d x)YaDk small_quotient).
Proof.
intros P B Two.
apply(body_ok F[(strlit "u256_divmod",tracked(YaPi a b c d x)Yaio
(result_pair(Yxa a b c d/w2n x)))]20 _ _ _ _ _
(specs_cons _ _ _(both_value F a b c d x P B(Two _ _(quad_limit a b c d)P B))specs_nil)Ycxa eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold YaPi in E;subst vs;clear Sh.
unfold guestFn_u256_div,YbUD;cbn[Yh body];together;try(apply Hx;unfold after,YaDk in *;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _ |- _=>destruct Y as(aa&bb&cc&dd&r&s&t&u&->&A)end.
cbv beta iota;together;try(apply Hx;unfold after,YaDk in *;lia).
apply Hr;[unfold after,YaDk in *;lia|].
intros i j k' l y Y _ _;unfold Y39,word256 in Y;injection Y as <- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F(strlit "u256_div")div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh(_&Hx&Hr).
destruct(classical_dec(exists a b c d x,vs=[Y39 a b c d;word256 x] /\ 0<w2n x /\ w2n x<2^34))
as[(a&b&c&d&x&E&P&B)|Neg].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh(conj E(conj Hx Hr))).
- apply(YyI F _ _ _ _ _ Ycxa(Yb7z F)ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
intros a b c d x E P B;exfalso;apply Neg;exists a,b,c,d,x;auto.
Qed.
Theorem blob_from_two F:needed_two F ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End QdRu.

Module Qcd0.
Import Base Classical.
Import QaNd QaBR.
Open Scope N_scope.

Lemma Ye4C a b s : s<>0 -> b<>0 -> a*s/(b*s)=a/b.
Proof. intros. apply N.Div0.div_mul_cancel_r;assumption. Qed.

Lemma YgiA a i s :
s<=32 -> limb(a*2^s) (i+1) =
(limb a(i+1)*2^s+limb a i/2^(32-s))mod radix32.
Proof.
intros S.
assert(B:radix32=2^(32-s)*2^s).
{ rewrite <-N.pow_add_r. replace(32-s+s)with 32 by lia. reflexivity. }
unfold limb. rewrite N.pow_add_r,N.pow_1_r.
replace(a*2^s/(radix32^i*radix32))with(a/radix32^i/2^(32-s)).
2:{ rewrite N.Div0.div_div. rewrite B at 3. rewrite N.mul_assoc.
symmetry. apply Ye4C;[apply N.pow_nonzero;lia|apply N.neq_mul_0;split;apply N.pow_nonzero;discriminate]. }
rewrite <-N.Div0.div_div.
set(x:=a/radix32^i).
replace(x/2^(32-s))with(x mod radix32/2^(32-s)+x/radix32*2^s).
2:{ pose proof(N.div_mod x radix32 ltac:(discriminate))as E.
rewrite B in E at 1.
replace(2^(32-s)*2^s*(x/radix32)+x mod radix32)
with(x mod radix32+x/radix32*2^s*2^(32-s))in E by ring.
rewrite E at 3. rewrite N.div_add by(apply N.pow_nonzero;lia). reflexivity. }
rewrite N.add_comm. rewrite <-N.Div0.add_mod_idemp_l.
rewrite <- (N.Div0.add_mod_idemp_l(x/radix32 mod radix32*2^s)). rewrite N.Div0.mul_mod_idemp_l. reflexivity.
Qed.
Lemma YjsY a s :
limb(a*2^s)0=(limb a 0*2^s)mod radix32.
Proof. unfold limb. rewrite N.pow_0_r,!N.div_1_r,N.Div0.mul_mod_idemp_l. reflexivity. Qed.

Lemma YjPl a i s : s<=32 ->
N.land(N.lor(limb a(i+1)*2^s) (limb a i/2^(32-s))) (N.ones 32) = limb(a*2^s) (i+1).
Proof.
intros S. rewrite YgiA by exact S. rewrite N.land_ones,N.lor_comm,pack_lanes.
- rewrite N.add_comm. reflexivity.
- apply N.Div0.div_lt_upper_bound.
rewrite <-N.pow_add_r. replace(32-s+s)with 32 by lia. apply Yaj5.
Qed.
End Qcd0.

Module Qa6d.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx.
 


Definition YcBn(n s:N) : Prop := n<4 /\ 2^31<=n*2^s /\ n*2^s<2^32.
Theorem Ylbm F(n:N) (L:0<n) (U:n<=3) :
@spec_ok F(strlit "nlz32") (tracked(fun vs _=>vs=[ValWord(n2w n)])200
(fun _ w v w'=>w'=w /\ exists s,v=ValWord(n2w s) /\ YcBn n s /\ 30<=s /\ s<=31)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh(->&Hx&Hr). clear Sh.
assert(n=1 \/ n=2 \/ n=3)by lia.
destruct H as[-> | [-> | ->]];unfold guestFn_nlz32;open_step.
all: repeat first[solve[apply Hx;unfold after in *;lia] |
solve[match goal with X: _ <> n2w 0 |- _ => exfalso;apply X;vm_compute;reflexivity end] |
solve[match goal with X: _ = n2w 0 |- _ => vm_compute in X;discriminate X end] |
progress intros | progress values |
match goal with |- match wordLang.word_sh ?o ?a ?k with _=>_ end =>
let s:=eval vm_compute in(wordLang.word_sh o a k)in
change(wordLang.word_sh o a k)with s;cbv iota end |
open_step | match goal with |- _ /\ _=>split end].
all: apply Hr;[unfold after;lia|split;[reflexivity|]].
all: first[exists 31;split;[vm_compute;reflexivity|unfold YcBn;repeat split;vm_compute;congruence] |
exists 30;split;[vm_compute;reflexivity|unfold YcBn;repeat split;vm_compute;congruence]].
Qed.
End Qa6d.

Module QaWv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QaNd Qcd0.
Definition masked(x:word 64):=word_and x(word_and(n2w 4294967295) (word_1comp(n2w 0))).
Lemma YcBq(x:word 64)s:w2n x<radix32 ->s<=32 ->
w2n(word_lsl x s)=w2n x*2^s.
Proof.
intros X S;rewrite <- (n2w_w2n x)at 1;rewrite word_lsl_n2w.
change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 s);[lia|].
apply small_word. assert(2^s<=radix32)by(apply N.pow_le_mono_r;lia).
unfold radix32,wrap in *;nia.
Qed.
Lemma Yg6I(x:word 64)s:w2n(word_lsr x s)=w2n x/2^s.
Proof.
rewrite word_lsr_n2w_div;apply small_word;pose proof(Ymv x).
eapply N.le_lt_trans;[|exact H];apply N.div_le_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(N.pow_nonzero 2 s ltac:(discriminate));nia.
Qed.
Lemma YjPn a i s(x y:word 64):
w2n x=limb a(i+1) ->w2n y=limb a i ->s<=32 ->
w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s) (i+1).
Proof.
intros X Y S;unfold masked;rewrite YbJP,<-YjPl by exact S.
unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite small_word by(apply(Ya6N _ _ 64 eq_refl);[exact(Ymv _)|exact(Ymv _)]).
rewrite YcBq,Yg6I,X,Y,N.land_ones;[reflexivity|rewrite X;apply Yaj5|exact S].
Qed.
Lemma YdIc a s(x:word 64):
w2n x=limb a 0 ->s<=32 ->w2n(masked(word_lsl x s))=limb(a*2^s)0.
Proof.
intros X S;unfold masked;rewrite YbJP,YjsY,YcBq,X;
[reflexivity|rewrite X;apply Yaj5|exact S].
Qed.
Lemma YgsU a m s(x:word 64):
0<m ->a<radix32^m ->w2n x=limb a(m-1) ->s<=32 ->
w2n(word_lsr x(32-s))=limb(a*2^s)m.
Proof.
intros M A X S.
assert(Z:limb a m=0)by(unfold limb;rewrite N.div_small by exact A;reflexivity).
pose proof(YgiA a(m-1)s S)as E. replace(m-1+1)with m in E by lia.
rewrite E,Z,N.mul_0_l,N.add_0_l,Yg6I,X,N.mod_small;[reflexivity|].
apply N.div_lt_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(Yaj5 a(m-1));pose proof(N.pow_nonzero 2(32-s)ltac:(discriminate));nia.
Qed.
Import Qa6d.
Lemma YcZf d s: d<2^34 -> YcBn(limb d 1)s ->s<=31 ->
d*2^s<radix32^2 /\ 2^31<=limb(d*2^s)1.
Proof.
intros B(_&L&U)S.
assert(H:limb d 1=d/radix32).
{ unfold limb;rewrite N.pow_1_r,N.mod_small;[reflexivity|apply N.div_lt_upper_bound;[discriminate|unfold radix32;lia]]. }
assert(R:d mod radix32<radix32)by(apply N.mod_lt;discriminate).
assert(E:d=radix32*limb d 1+d mod radix32)by(rewrite H;apply N.div_mod;discriminate).
assert(A:d*2^s<radix32^2).
{ destruct(N.eq_dec s 31)as[->|Ne].
- change(2^31)with 2147483648 in *;unfold radix32 in *;lia.
- assert(K:2^s<=2^30)by(apply N.pow_le_mono_r;lia).
apply N.le_lt_trans with(m:=d*2^30);[apply N.mul_le_mono_l;exact K|unfold radix32;lia]. }
split;[exact A|].
unfold limb;rewrite N.pow_1_r,N.mod_small.
- apply N.div_le_lower_bound;[discriminate|].
apply N.le_trans with(m:=radix32*(limb d 1*2^s));[apply N.mul_le_mono_l;exact L|].
rewrite N.mul_assoc;apply N.mul_le_mono_r;lia.
- apply N.div_lt_upper_bound;[discriminate|exact A].
Qed.
End QaWv.

Module Qcd1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd Qb0u Qbx6 QaWv QaBR QcPO.
Lemma YbFF(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n(x*y)%w=w2n x*w2n y.
Proof.
intros X Y;rewrite <-(n2w_w2n x)at 1;rewrite <-(n2w_w2n y)at 1;rewrite word_mul_n2w.
apply small_word;unfold radix32,wrap in *;nia.
Qed.
Definition joined(x y:word 64):=word_or(word_lsl x 32) (word_or y(n2w 0)).
Lemma digit_join(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n(joined x y)=w2n x*radix32+w2n y.
Proof.
intros X Y. unfold joined,word_or. change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite YcBq by(try assumption;lia).
rewrite N.lor_comm,pack_lanes by exact Y.
rewrite small_word by(unfold radix32,wrap in *;nia);unfold radix32;lia.
Qed.
Definition Ya0Y hi(x t v q r:word 64):=
trial radix32 hi(w2n x) (w2n t) (w2n v) (w2n q) (w2n r).
Lemma Yfz5(x y z t v:word 64):
w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n t<radix32 ->w2n v<radix32 ->
w2n z*radix32+w2n y<radix32*w2n t+w2n v ->w2n t<=w2n z ->
Ya0Y(w2n z*radix32+w2n y)x t v(n2w 4294967295) (joined z y-n2w 4294967295*t)%w.
Proof.
intros X Y Z T V H G. unfold Ya0Y.
assert(P:w2n(n2w 4294967295:word 64)=radix32-1)by reflexivity.
assert(L:w2n(n2w 4294967295:word 64)<radix32)by reflexivity.
rewrite sub_value,digit_join,YbFF,P;try assumption.
- apply YlCV;unfold radix32 in *;lia.
- rewrite YbFF,digit_join,P by assumption;unfold radix32 in *;lia.
Qed.
Lemma YhaU(x k q v:word 64):
w2n x<radix32 -> w2n k<=w2n q ->w2n q<radix32 ->w2n v<radix32 ->
let p:=(q*v)%w in let t:=(x-k-masked p)%w in
let next:=(word_lsr p 32-word_asr t 32)%w in
borrow radix32(w2n x) (w2n q*w2n v) (w2n k) (w2n(masked t)) (w2n next) /\ w2n next<=w2n q.
Proof.
intros X K Q V p t next;unfold masked at 1;rewrite YbJP,<-YbFF by assumption.
apply(YhNs x k p(masked p) (w2n q));try assumption.
- unfold p;rewrite YbFF by assumption;apply N.mul_le_mono_l;unfold radix32 in *;lia.
- apply YbJP.
Qed.
Lemma Yhj8 hi x t v q r:
w2n x<radix32 ->w2n t<radix32 ->w2n v<radix32 ->
Ya0Y hi x t v q r ->w2n r<radix32 ->
w2n(joined r x)<w2n(q*v)%w ->
Ya0Y hi x t v(q-n2w 1)%w(r+t)%w /\ w2n(q-n2w 1)%w=w2n q-1.
Proof.
intros X T V H R C. pose proof(proj1(proj2 H))as Q.
rewrite digit_join,YbFF in C by assumption.
destruct(YlCX _ _ _ _ _ _ _ T R C H)as(P&Step).
assert(E:w2n(q-n2w 1)%w=w2n q-1)by(rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia).
split;[unfold Ya0Y;rewrite E,sum_value;[exact Step|unfold radix32,wrap in *;lia]|exact E].
Qed.
Definition YbYC hi(x t v q:word 64):=
let y:=hi*radix32+w2n x in let d:=w2n t*radix32+w2n v in
YUs y d 1(w2n q) (y-w2n q*d).
Lemma Yhka hi x t v q r:
w2n x<radix32 ->w2n v<radix32 ->
Ya0Y hi x t v q r ->
(radix32<=w2n r \/ (w2n r<radix32 /\ w2n(q*v)%w<=w2n(joined r x))) ->
YbYC hi x t v q.
Proof.
intros X V H C;apply(YlCU _ _ _ _ _ _ _ V H).
destruct C as[C|(R&C)];[left;exact C|right].
rewrite digit_join,YbFF in C by(try assumption;exact(proj1(proj2 H)));exact C.
Qed.
End Qcd1.

Module Qa7M.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QaNd QaSc.
Lemma YfWs p w a i m x:i<m -> m<=17 ->
YLj w p a(i+1)m ->w2n x=limb a i ->
YLj(stored w(cell p i)x)p a i m.
Proof.
intros L H A X j J K;unfold cell;rewrite Ybqt by lia.
destruct(N.eqb_spec i j)as[->|];[exact X|apply A;lia].
Qed.
Definition staged base w a d s i:=cleared base w a d 16 /\
YLj w(area base 144) (d*2^s)i 2.
Lemma YdYU base w a d s i x:i<2 ->staged base w a d s(i+1) ->
w2n x=limb(d*2^s)i ->
staged base(stored w(cell(area base 144)i)x)a d s i.
Proof.
intros I(((G&U&V)&Q)&T)X;split;[|apply YfWs;auto;lia].
split;[split;[exact G|split]|];intros j L B;rewrite Y9m by(apply Yamn;lia);auto.
Qed.
Definition YbKF base w a d s m i:=staged base w a d s 0 /\
YLj w(area base 0) (a*2^s)i(m+1).
Lemma Ydav base w a d s m i x:i<=m ->m<=8 ->YbKF base w a d s m(i+1) ->
w2n x=limb(a*2^s)i ->
YbKF base(stored w(cell(area base 0)i)x)a d s m i.
Proof.
intros I M((((G&U&V)&Q)&T)&A)X;split;[|apply YfWs;auto;lia].
split;[split;[split;[exact G|split]|]|];intros j L B;rewrite Y9m by(apply Yamn;lia);auto.
Qed.
Lemma YdHG(p:word 64):cell p 0=p.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yhaf base w a d s m x:m<=8 ->staged base w a d s 0 ->
w2n x=limb(a*2^s)m ->
YbKF base(stored w(cell(area base 0)m)x)a d s m m.
Proof.
intros M A X;apply Ydav;try assumption;[lia|split;[exact A|intros j J K;lia]].
Qed.
End Qa7M.

Module QaZr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Definition Ye7D(n:N):spec:=tracked(fun vs _=>vs=[ValWord(n2w n)])200
(fun _ w v w'=>w'=w /\ exists s,v=ValWord(n2w s) /\ YcBn n s /\ 30<=s /\ s<=31).
Definition Yaju d:specs:=[(strlit "nlz32",Ye7D(limb d 1));(strlit "div64by32",tracked Yepz 4000 YbX5)].
Lemma YfRR F d:1<=limb d 1<=3 ->@specs_ok F(Yaju d).
Proof. intro P;apply specs_cons;[apply Ylbm;lia|apply specs_cons;[apply YfRl|apply specs_nil]]. Qed.
Lemma YkSx(x y:word 64)s: s<=32 ->
wordLang.word_sh ast.Lsr x(w2n(n2w 32-n2w s:word 64)%w)=Some y ->
y=word_lsr x(32-s).
Proof.
intros S E. rewrite sub_value in E by(rewrite !small_word by(unfold wrap;lia);lia).
rewrite !small_word in E by(unfold wrap;lia).
unfold wordLang.word_sh in E;replace(dimindex 64 <=? 32-s)with false in E by(symmetry;apply N.leb_gt;change(32-s<64);lia).
rewrite Bool.andb_false_r in E;apply(f_equal(fun o=>match o with Some z=>z|None=>y end))in E;symmetry;exact E.
Qed.
Lemma YbhA i: i<wrap ->(if word_cmp Lower(n2w 0:word 64) (n2w i)then n2w 1 else n2w 0:word 64)=n2w 0 ->i=0.
Proof.
intros L G;apply YAx in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap in *;lia);lia.
Qed.
Ltac norm_shifts:=repeat match goal with
| H:wordLang.word_sh ast.Lsl _(w2n(n2w ?s))=Some ?z |- _=>rewrite small_word in H by(unfold wrap;lia);apply YaWE in H;[subst z|lia]
| H:wordLang.word_sh ast.Lsr _ _=Some ?z |- _=>apply YkSx in H;[subst z|lia]
end.
Lemma YdH4 a i s(x y:word 64):0<i -> w2n x=limb a i ->w2n y=limb a(i-1) ->s<=32 ->
w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s)i.
Proof. intros I X Y S;pose proof(YjPn a(i-1)s x y);replace(i-1+1)with i in H by lia;auto. Qed.
Definition YdH5 E top n(Inv:world->N->Prop) (l:env) (w:world)k:=
exists i,i<=n /\ l=upd(strlit "i") (ValWord(n2w i))E /\ k+100*i<=top /\ Inv w(i+1).
Definition Yavk : panLang.prog 64 * panLang.prog 64 :=
ltac:(let p:=eval cbv[Yh body guestFn_divmnu]in(Yh guestFn_divmnu)in
match p with context[Seq(While ?g(Seq ?a(Dec(strlit "ujn") ?sh ?x ?r))) ?t]=>
exact(While g(Seq a(Dec(strlit "ujn")sh x r)),t)end).
Definition Yaa8 base m s j i top low:env:=
[(strlit "vsec",ValWord low);(strlit "vtop",ValWord top);
(strlit "s",ValWord(n2w s));(strlit "vn",ValWord(area base 144));(strlit "un",ValWord(area base 0));
(strlit "j",ValWord(n2w j));(strlit "i",ValWord i);
(strlit "q",ValWord(area base 216));(strlit "r",ValWord(area base 352));(strlit "u",ValWord(area base 424));
(strlit "m",ValWord(n2w m));(strlit "v",ValWord(area base 560));(strlit "n",ValWord(n2w 2))].
Definition pair_ready base a d m s w:=
2<=m /\ m<=8 /\ a<radix32^m /\ 0<d /\ d<2^34 /\ YcBn(limb d 1)s /\ 30<=s /\ s<=31 /\ YbKF base w a d s m 0.
Definition pair_loop a d:=forall base m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w -> k<=6000 ->
(forall x,x<=YSb ->kx x) ->
(forall v u x,x<=YSb ->wg u=wg w ->YLj u(area base 216) (a/d)0 8 ->kr v u x) ->
goes(Yaju d)38(fst Yavk)
(Yaa8 base m s(m-2+1) (n2w 0) (YiT w(area base 144)1) (YiT w(area base 144)0))w k kx
(fun _ _=>kx)
(fun l u x=>kept(Yaju d)38(snd Yavk)l u x kx(fun _ _=>kx) (fun _ _=>kx)kr)kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1(limb d 1))as[L|L];[destruct(N.le_gt_cases(limb d 1)3)as[H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F(Yaju d)40 _ _ _ _ _(YfRR F d(conj L H))YcrO eq_refl).
intros vs w kx kr Sh((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as((G&U&V)&Q).
unfold guestFn_divmnu,Yaju,Ye7D,Yepx;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;fin Hx.
{ change([ValWord(YiT w(area base 560)1)]=[ValWord(n2w(limb d 1))]).
rewrite <-(V 1 ltac:(lia)eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as <-;injection H1 as <-.
match goal with Y:_=w /\ exists s,_ |- _=>destruct Y as(->&s&Eq&SC&SL&SU);injection Eq as -> end.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(YdH5 l 3000 1(fun z i=>wg z=wg w /\ staged base z a d s i)))end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,YepA;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1)with i by lia. apply YdYU;[lia|exact Inv|].
destruct Inv as(((_&_&V0)&_)&_).
apply YdH4;[lia|apply V0;lia|apply V0;lia|lia]. }
apply YbhA in G;[subst i|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(YdH5 l 5000(m-1) (fun z i=>wg z=wg w /\ YbKF base z a d s m i)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1)with m by lia.
match goal with |- YbKF _(stored ?v _ _)_ _ _ _ _=>assert(Y:staged base v a d s 0)end.
{
pose proof(YdYU base u a d s 0(masked(word_lsl(YgV u(area base 560))s))eq_refl Inv)as Z.
rewrite YdHG in Z. apply Z. apply YdIc;[|lia].
destruct Inv as(((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia)eq_refl);unfold YiT in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in V0;exact V0. }
apply Yhaf;[exact M|exact Y|].
apply YgsU;[lia|exact A|destruct Y as(((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1)with j by lia. apply Ydav;[lia|exact M|exact Inv'|].
destruct Inv' as((((_&UU&_)&_)&_)&_).
apply YdH4;[lia|apply UU;lia|apply UU;lia|lia]. }
apply YbhA in G;[subst j|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
rewrite(span_word m 2)by lia.
match goal with |- goes _ _ _ _ ?state ?cost _ _ _ _=>refine(Core base m s state cost kx kr _ _ Hx _)end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(Ydav base u' a d s m 0(masked(word_lsl(YgV u' (area base 424))s))ltac:(lia)M Inv')as Z.
rewrite YdHG in Z. apply Z;apply YdIc;[|lia].
destruct Inv' as((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia)eq_refl);unfold YiT in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+ rewrite Keep;exact Gu'.
+ exists(area base 216);eexists;split;[reflexivity|exact Ans].
Qed.
End QaZr.

Module QbVg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QaNd QaSc QcPP Qbx6 QaZr Qcd0 QaWv.
Definition value_at w p j:=w2n(YiT w p j).
Definition YaPY w p j:=value_at w p(j+1)*radix32+value_at w p j.
Definition YaQB base a d j(w:world):=
YLj w(area base 144)d 0 2 /\
YLj w(area base 0)a 0 j /\
YLj w(area base 216) (a/d)j 8 /\
value_at w(area base 0)j<radix32 /\ value_at w(area base 0) (j+1)<radix32 /\
exists q,YUs a d(radix32^j)q(YaPY w(area base 0)j).
Lemma Yd23 d:d<radix32^2 ->d=limb d 1*radix32+limb d 0.
Proof.
intros D. pose proof(YdDU d 0)as E. rewrite N.pow_0_r,N.div_1_r in E.
change(0+1)with 1 in E;rewrite(YdDU d 1),N.div_small in E by exact D.
rewrite N.mul_0_r,N.add_0_r,N.mul_comm,N.add_comm in E;exact E.
Qed.
Lemma YhpG base a d m s w:pair_ready base a d m s w ->
YaQB base(a*2^s) (d*2^s) (m-1)w.
Proof.
intros(N&M&A&D&B&SC&SL&SU&(((_&Q)&V)&U)).
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0)in L;lia. }
assert(S:2^s<>0)by(apply N.pow_nonzero;lia).
assert(H0:a*2^s<radix32^(m-1)*(d*2^s)).
{ rewrite N.mul_assoc. apply N.mul_lt_mono_pos_r;[lia|].
apply N.lt_le_trans with(m:=radix32^m);[exact A|].
replace m with(N.succ(m-1))at 1 by lia;rewrite N.pow_succ_r',N.mul_comm;apply N.mul_le_mono_l;exact R. }
assert(H:a*2^s/radix32^(m-1)<d*2^s)by(apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|exact H0]).
split;[exact V|]. split;[intros i I J;apply U;lia|]. split.
- intros i I J;rewrite Q by lia. unfold limb.
assert(Small:a*2^s/(d*2^s)<radix32^i).
{ apply N.div_lt_upper_bound;[nia|].
apply N.lt_le_trans with(m:=radix32^(m-1)*(d*2^s)).
- exact H0.
- rewrite(N.mul_comm(d*2^s));apply N.mul_le_mono_r;apply N.pow_le_mono_r;[discriminate|exact I]. }
rewrite N.Div0.div_0_l,N.div_small by exact Small;reflexivity.
- unfold YaPY,value_at. rewrite !U by lia.
split;[apply Yaj5|split;[apply Yaj5|]].
exists 0;apply Yclu;[|].
all:assert(E:a*2^s/radix32^(m-1)=limb(a*2^s) (m-1+1)*radix32+limb(a*2^s) (m-1)).
all:try(rewrite(Yd23 _(N.lt_trans _ _ _ H(proj1(YcZf d s B SC SU))))at 1;
unfold limb;rewrite N.pow_0_r,N.div_1_r,N.pow_1_r,N.Div0.div_div,N.pow_add_r,N.pow_1_r;reflexivity).
+ rewrite <-E;exact H.
Qed.
Lemma YlMX base a d j w w' q:
YaQB base a d(j+1)w ->
YLj w' (area base 144)d 0 2 ->
YLj w' (area base 0)a 0 j ->
YLj w' (area base 216) (a/d) (j+1)8 ->
value_at w' (area base 0)j<radix32 ->
value_at w' (area base 0) (j+1)<radix32 ->
value_at w' (area base 216)j=q ->
YUs(YaPY w(area base 0) (j+1)*radix32+value_at w(area base 0)j)
d 1 q(YaPY w' (area base 0)j) ->
YaQB base a d j w'.
Proof.
intros(_&U&_&_&_&p&P)V U' Q' X Y Z D.
unfold value_at in D. rewrite U in D by lia.
destruct(YeVo _ _ _ _ _ _ _ P D)as(Next&Val).
split;[exact V|split;[exact U'|split;[|split;[exact X|split;[exact Y|eexists;exact Next]]]]].
intros i I J. destruct(N.eq_dec i j)as[->|];[rewrite Val;exact Z|apply Q';lia].
Qed.
End QbVg.

Module QcnM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QaNd Qcd1 Qb0u Qbx6 QaWv.
Definition difference(x k q v:word 64):=(x-k-masked(q*v)%w)%w.
Definition YblQ x k q v:=masked(difference x k q v).
Definition YbKy(x k q v:word 64):=
(word_lsr(q*v)%w 32-word_asr(difference x k q v)32)%w.
Lemma YlDW(x y z u v q:word 64):
w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->
w2n u<radix32 ->w2n v<radix32 ->w2n q<radix32 ->
YbYC(w2n z*radix32+w2n y)x v u q ->
let a:=YblQ x(n2w 0)q u in
let k:=YbKy x(n2w 0)q u in
let c:=YblQ y k q v in
let h:=YbKy y k q v in
(z-h)%w=n2w 0 /\ w2n a<radix32 /\ w2n c<radix32 /\
YUs((w2n z*radix32+w2n y)*radix32+w2n x) (w2n v*radix32+w2n u)1
(w2n q) (w2n c*radix32+w2n a).
Proof.
intros X Y Z U V Q D a k c h.
destruct(YhaU x(n2w 0)q u X(N.le_0_l _)Q U)as[A K].
destruct(YhaU y k q v Y K Q V)as[C H].
destruct(Ylqp radix32 _ _ _ _ _ _ _ _ _ _ eq_refl Z U V A C D)as[E R].
split;[|split;[exact(proj1 A)|split;[exact(proj1 C)|exact R]]].
change(w2n z=w2n h)in E. apply word_eq_w2n in E. rewrite E. word_ring.
Qed.
End QcnM.

Module QdRv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd QaSc QaZr QbVg Qcd0.
Definition finish_state name E q(w0:world)x m0 n top(l:env) (w:world)k:=
exists i,m0<=i /\ i<=n /\ l=upd name(ValWord(n2w i))E /\ k+100*(n-i)<=top /\
wg w=wg w0 /\ YLj w q x 0 8.
Lemma finish_division base a d m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop)i t v:
2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->
YLj w(area base 216) (a*2^s/(d*2^s))0 8 ->
k<=17*round_price+8000 ->
(forall x,x<=YSb ->kx x) ->
(forall r u x,x<=YSb ->wg u=wg w ->YLj u(area base 216) (a/d)0 8 ->kr r u x) ->
kept(Yaju d)38(snd Yavk) (Yaa8 base m s 0 i t v)w k kx
(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite Ye4C in Q by(try apply N.pow_nonzero;lia).
unfold Yaju,Yaa8,Yavk;cbn[snd]. lwalk;fin Hx.
rewrite span_word by lia.
match goal with |-goes _ _(While _ _) ?e _ _ _ _ _ _=>
apply(YfE(finish_state(strlit "j")e(area base 216)w(a/d) (m-1)m(17*round_price+9000)))end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite Ybqt by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with(m:=radix32^m);[exact A|].
apply N.le_trans with(m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;fin Hx.
match goal with |-goes _ _(While _ _) ?e _ _ _ _ _ _=>
apply(YfE(finish_state(strlit "i")e(area base 216)w(a/d)0 2(17*round_price+11000)))end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite(Y9m u' (area base 352)j' _(area base 216)z)by(apply Yamn;lia). apply Qw';lia. }
clear G;lwalk;fin Hx;apply Hr;[unfold YSb,after;lia|exact Gw'|exact Qw'].
Qed.
End QdRv.

Module QcPQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd QaSc Qa4V QaZr QbVg Qcd0 QaWv QdRv.
Definition round_body:=match fst Yavk with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0(l:env) (w:world)k:=
exists j i,j<m /\ wg w=wg w0 /\
l=Yaa8 base m s j i(YiT w(area base 144)1) (YiT w(area base 144)0) /\
YaQB base(a*2^s) (d*2^s)j w /\ k+round_price*j<=17*round_price+7900.
Definition one_pair a d:=forall base m s w0 j i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->
YaQB base(a*2^s) (d*2^s)j w ->
k+round_price*j<=17*round_price+7900 ->
(forall x,x<=YSb ->kx x) ->
kept(Yaju d)37 round_body
(Yaa8 base m s j i(YiT w(area base 144)1) (YiT w(area base 144)0))
w(after k 4)kx kb(rounds base a d m s w0)kr.
Lemma all_pairs a d:one_pair a d ->pair_loop a d.
Proof.
intros Step base m s w k kx kr Ready K Hx Hr.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
unfold Yavk;cbn[fst snd].
apply(YfE(rounds base a d m s w)).
{ exists(m-2+1),(n2w 0);split;[lia|split;[reflexivity|split;[reflexivity|split]]].
- replace(m-2+1)with(m-1)by lia;exact(YhpG _ _ _ _ _ _ Ready).
- unfold round_price;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx(after k' 4));fin Hx|unfold Yaa8;reduce;split;intro G].
- apply more_left in G;[|unfold wrap;lia].
apply(Step base m s w j i u k' kx);assumption.
- apply YbhA in G;[subst j|unfold wrap;lia].
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0)in L;lia. }
destruct Win as(_&_&Q&_).
refine(finish_division base a d m s u(after k' 4)kx kr i(YiT u(area base 144)1) (YiT u(area base 144)0)N M D A R Q _ Hx _).
+ unfold after;lia.
+ intros r z t Le Keep Ans;apply Hr;[exact Le|rewrite Keep;exact Gu|exact Ans].
Qed.
Theorem two_from_round F a d:one_pair a d ->two_case F a d.
Proof. intro S;apply two_digits,all_pairs;exact S. Qed.
End QcPQ.

Module Qczd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QaNd Qcd1 Qb0u Qbx6 QaWv QaSc QbVg QcnM.
Definition YbiQ w p i x:=stored w(cell p i)x.
Definition YaSQ base w j a c q:=
let un:=area base 0 in let qp:=area base 216 in
YbiQ(YbiQ(YbiQ(YbiQ w un j a)un(j+1)c)qp j q)un(j+2) (n2w 0).
Lemma YbiT w p i j c:i<=16 ->j<=16 ->
YiT(YbiQ w p i c)p j=if i=?j then c else YiT w p j.
Proof. exact(Ybqt w p i j c). Qed.
Lemma YbiS w base x y i j c:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->
YiT(YbiQ w(area base x)i c) (area base y)j=YiT w(area base y)j.
Proof. intros;apply Y9m;apply Yamn;assumption. Qed.
Lemma YlSK base a d j w(lo hi q:word 64):
j<8 ->YaQB base a d(j+1)w ->
w2n lo<radix32 ->w2n hi<radix32 ->
YUs(YaPY w(area base 0) (j+1)*radix32+value_at w(area base 0)j)d 1(w2n q) (w2n hi*radix32+w2n lo) ->
YaQB base a d j(YaSQ base w j lo hi q).
Proof.
intros J Win L H D.
assert(E:forall i k,i<>k -> (i=?k)=false)by(intros;apply N.eqb_neq;assumption).
pose proof Win as(V&U&Q&_).
assert(A:value_at(YaSQ base w j lo hi q) (area base 0)j=w2n lo).
{ unfold YaSQ,value_at. rewrite YbiT by lia.
rewrite E,YbiS by lia.
rewrite !YbiT by lia. rewrite E,N.eqb_refl by lia;reflexivity. }
assert(C:value_at(YaSQ base w j lo hi q) (area base 0) (j+1)=w2n hi).
{ unfold YaSQ,value_at. rewrite YbiT by lia.
rewrite E,YbiS by lia.
rewrite YbiT,N.eqb_refl by lia;reflexivity. }
apply(YlMX _ _ _ _ _ _(w2n q)Win).
- intros i I Y;unfold YaSQ;rewrite !YbiS by lia;apply V;lia.
- intros i I Y;unfold YaSQ. rewrite YbiT by lia.
rewrite E,YbiS by lia.
rewrite !YbiT by lia. repeat rewrite E by lia. apply U;lia.
- intros i I Y;unfold YaSQ;rewrite YbiS,YbiT by lia.
rewrite E,!YbiS by lia;apply Q;lia.
- rewrite A;exact L.
- rewrite C;exact H.
- unfold YaSQ,value_at;rewrite YbiS,YbiT,N.eqb_refl by lia;reflexivity.
- unfold YaPY at 2;rewrite C,A;exact D.
Qed.
Lemma Yhsc base a d j w(q:word 64):
j<8 ->d<radix32^2 ->YaQB base a d(j+1)w ->
let un:=area base 0 in let vn:=area base 144 in
let x:=YiT w un j in let y:=YiT w un(j+1)in let z:=YiT w un(j+1+1)in
let u:=YiT w vn 0 in let v:=YiT w vn 1 in
w2n q<radix32 ->YbYC(YaPY w un(j+1))x v u q ->
let a0:=YblQ x(n2w 0)q u in
let k:=YbKy x(n2w 0)q u in
let c:=YblQ y k q v in
let h:=YbKy y k q v in
(z-h)%w=n2w 0 /\ YaQB base a d j(YaSQ base w j a0 c q) /\
YiT(YaSQ base w j a0 c q)vn 0=u /\ YiT(YaSQ base w j a0 c q)vn 1=v.
Proof.
intros J B Win un vn x y z u v Q E a0 k c h.
pose proof Win as(V&U&_&Y&Z&_).
assert(X:w2n x<radix32)by(unfold x,un;rewrite U by lia;apply Yaj5).
assert(A:w2n u=limb d 0)by(apply V;lia).
assert(C:w2n v=limb d 1)by(apply V;lia).
destruct(YlDW x y z u v q X Y Z ltac:(rewrite A;apply Yaj5)ltac:(rewrite C;apply Yaj5)Q E)as(T&L&H&D).
split;[exact T|]. split.
- apply YlSK;[exact J|exact Win|exact L|exact H|].
rewrite A,C,<-Yd23 in D by exact B;exact D.
- unfold YaSQ,vn;split;rewrite !YbiS by lia;reflexivity.
Qed.
End Qczd.

Module QdcT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd Qcd1 Qb0u Qbx6 QaWv QaSc QbVg QcnM QaZr QcPQ Qczd Qa0D.
Definition estimating E w0 hi x top low bound(l:env) (w:world)k:=
exists q r g,w=w0 /\ Ya0Y hi x top low q r /\
(g=false ->YbYC hi x top low q) /\
l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\
k+60*(w2n q+(if g then 1 else 0))<=bound.
Lemma ixs j:
(n2w j+n2w 2:word 64)%w=n2w(j+1+1) /\
(n2w j+n2w 2-n2w 1:word 64)%w=n2w(j+1) /\
(n2w j+n2w 2-n2w 2:word 64)%w=n2w j.
Proof.
rewrite <-!word_add_n2w. replace(n2w 2:word 64)with(n2w 1+n2w 1:word 64)%w by reflexivity.
repeat split;word_ring.
Qed.
Definition after_trial:panLang.prog 64:=
ltac:(let p:=eval cbv[round_body Yavk fst]in round_body in
match p with context[Dec(strlit "k") ?sh ?x ?r]=>exact(Dec(strlit "k")sh x r)end).
Definition estimated_env base m s h i w q r:env:=
[(strlit "again",ValWord(n2w 0));(strlit "rhat",ValWord r);
(strlit "qhat",ValWord q);(strlit "ujn2",ValWord(YiT w(area base 0)h));
(strlit "ujn1",ValWord(YiT w(area base 0) (h+1)));
(strlit "ujn",ValWord(YiT w(area base 0) (h+1+1)))]++
Yaa8 base m s h i(YiT w(area base 144)1) (YiT w(area base 144)0).
Definition discard_trial l:=drop_name(strlit "ujn") (drop_name(strlit "ujn1")
(drop_name(strlit "ujn2") (drop_name(strlit "qhat")
(drop_name(strlit "rhat") (drop_name(strlit "again")l))))).
Definition after_estimate a d:=forall base m s w0 h i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop)q r cost,
pair_ready base a d m s w0 ->h+1<m ->wg w=wg w0 ->
YaQB base(a*2^s) (d*2^s) (h+1)w ->
k+round_price*(h+1)<=17*round_price+7900 ->
(forall x,x<=YSb ->kx x) ->cost<=k+257698043000 ->w2n q<radix32 ->
YbYC(YaPY w(area base 0) (h+1)) (YiT w(area base 0)h)
(YiT w(area base 144)1) (YiT w(area base 144)0)q ->
kept(Yaju d)37 after_trial(estimated_env base m s h i w q r)
w(after cost 4)kx kb(fun l=>rounds base a d m s w0(discard_trial l))kr.
Theorem one_exact a d:after_estimate a d -> one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(YcZf d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in *;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YSb,round_price in *;lia).
remember(j-1)as h. assert(j=h+1)by lia;subst j;clear Heqh.
pose proof Win as(V&U&_&Y&Z&p&R).
set(x:=YiT w(area base 0)h).
set(y:=YiT w(area base 0) (h+1)).
set(z:=YiT w(area base 0) (h+1+1)).
set(t:=YiT w(area base 144)1).
set(v:=YiT w(area base 144)0).
change(w2n y<radix32)in Y. change(w2n z<radix32)in Z.
assert(X:w2n x<radix32)by(unfold x;rewrite U by lia;apply Yaj5).
assert(T:w2n t<radix32)by(unfold t;rewrite V by lia;apply Yaj5).
assert(VV:w2n v<radix32)by(unfold v;rewrite V by lia;apply Yaj5).
assert(Hi:w2n z*radix32+w2n y<radix32*w2n t+w2n v).
{ unfold t,v;rewrite !V by lia. rewrite(N.mul_comm radix32),<-Yd23 by exact Bound. exact(proj1 R). }
destruct(ixs h)as(Ix&Iy&Iz).
unfold round_body,Yavk,Yaju,Yaa8;cbn[fst].
lwalk;try solve[apply Hx';unfold after,round_price;lia].
all:replace(h+1-1)with h in * by lia;rewrite ?Ix,?Iy,?Iz in *;fold x y z t v in H2 |- *.
2,3:apply YAx in H2;cbn[word_cmp]in H2;rewrite YqS in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2(conj Y T))]. }
1:apply Yv4 in H2;cbn[word_cmp]in H2;rewrite YqS in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply YaWE in Sh;[subst w1|reflexivity].
2:match goal with H:YbX5 _ _ _ _ |- _=>destruct H as(u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as <- <- <-;injection Ret as E;try rewrite E end.
all:match goal with |-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(YfE(estimating e w(YaPY w(area base 0) (h+1))x t v(k+257698043000)))end.
1:{ exists(n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(Yfz5 x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
change(w2n(n2w 4294967295:word 64))with 4294967295;unfold after;lia. }
2:{ assert(QR':Ya0Y(YaPY w(area base 0) (h+1))x t v q0 r0).
{ apply Yhj9;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change(w2n z<w2n t)in H2;unfold radix32 in *;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(proj1(proj2 QR'))as Q;unfold radix32 in Q;unfold after;lia. }
all:intros env1 wm1 cost1(q&r&g&->&Tr&End&->&Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
1-6:repeat match goal with
| E:wordLang.word_sh ast.Lsl _ _=Some ?o |- _=>apply YaWE in E;[subst o|reflexivity]
| E:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply Yv4 in E;cbn[word_cmp]in E;rewrite YqS in E;apply N.ltb_lt in E
| E:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply YAx in E;cbn[word_cmp]in E;rewrite YqS in E;apply N.ltb_ge in E
end.
1,4:lazymatch goal with C:w2n _<w2n(?q*_)%w,R0:w2n ?r<w2n(n2w 4294967296) |- _=>
destruct(Yhj8 _ _ _ _ _ _ X T VV Tr R0 C)as(Tr'&Drop);assert(Nq:w2n q<>0)by(intro Eq;rewrite YbFF,Eq,N.mul_0_l in C by(try exact VV;exact(proj1(proj2 Tr)));lia);
exists(q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|rewrite Drop;unfold after;lia]]]]end.
1-4:match goal with T0:Ya0Y _ _ _ _ ?q ?r |- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply(Yhka _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _(proj1(proj2 Tr))End);lia.
Qed.
End QdcT.

Module QdRw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QSm QUx QaNd Qcd1 Qb0u Qbx6 QaWv QaSc QbVg QcnM QaZr QcPQ Qczd Qa0D QdcT.

Definition borrow_env base m s h w q r i b:env:=
(strlit "k",ValWord b)::estimated_env base m s h(n2w i)w q r.
Definition borrow_loop base m s h w q r k(l:env) (u:world)cost:=
let un:=area base 0 in let vn:=area base 144 in
let x:=YiT w un h in let y:=YiT w un(h+1)in
let v:=YiT w vn 0 in let t:=YiT w vn 1 in
let low:=YblQ x(n2w 0)q v in
let b1:=YbKy x(n2w 0)q v in
let high:=YblQ y b1 q t in
let b2:=YbKy y b1 q t in
let w1:=YbiQ w un h low in let w2:=YbiQ w1 un(h+1)high in
(l=borrow_env base m s h w q r 0(n2w 0) /\ u=w /\ cost<=k+257698043100) \/
(l=borrow_env base m s h w q r 1 b1 /\ u=w1 /\ cost<=k+257698043300) \/
(l=borrow_env base m s h w q r 2 b2 /\ u=w2 /\ cost<=k+257698043500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(YcZf d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in *;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YSb,round_price in *;lia).
unfold after_trial,estimated_env,Yaa8,discard_trial;cbn[List.app].
lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
apply(YfE(borrow_loop base m s h w q r k)).
{ left;split;[reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u e[(->&->&K)|[(->&->&K)|(->&->&K)]].
all:unfold borrow_env,estimated_env,Yaa8;cbn[List.app];enter' Hx'.
2,4:discriminate G.
3:exfalso;apply G;reflexivity.
1,2:lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
1,2:apply(f_equal(fun o=>match o with Some y=>y|None=>n2w 0 end))in Sh,Sh0;cbv beta iota in Sh,Sh0;subst w1 w2.
- rewrite(word_add_n2w 0 h),N.add_0_l.
right;left;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- rewrite(word_add_n2w 1 h),(N.add_comm 1 h).
pose(low:=YblQ(YiT w(area base 0)h) (n2w 0)q(YiT w(area base 144)0)).
pose proof(YbiT w(area base 0)h(h+1)low ltac:(lia)ltac:(lia))as R1.
rewrite(proj2(N.eqb_neq h(h+1))ltac:(lia))in R1.
pose proof(YbiS w base 0 144 h 1 low ltac:(lia)ltac:(lia)ltac:(lia))as R2.
unfold YiT in R1,R2;unfold low in R1,R2;rewrite R1,R2.
right;right;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- pose proof(Yhsc base(a*2^s) (d*2^s)h w q ltac:(lia)Bound Win Q End)as Post.
cbv zeta in Post;destruct Post as(TT&Win'&V0&V1).
lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
+ rewrite TT in H;exfalso;apply H;reflexivity.
+ rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
* match type of V0 with YiT ?u _ _ = _ =>
transitivity(Yaa8 base m s h(n2w 2) (YiT u(area base 144)1) (YiT u(area base 144)0))
end;[rewrite V0,V1;reflexivity|reflexivity].
* split;[exact Win'|unfold after,round_price in *;lia].
Qed.
End QdRw.

Module QbEO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdRu QdRw QdcT QcPQ.

Theorem sharp_blob_price F:
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End QbEO.

Module Qbvg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Import QaBN QbIs QaOT.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qa7I.
Import QjV Qgi Qgl QmQ QrN Qqf QbEO.
 
Definition blob_price:N:=6000000000000100.
Definition YdjL:=List.fold_left YarZ(List.map strlit["calculate_excess_blob_gas";"validate_header"]) (YbQo |+ (strlit "calculate_blob_gas_price",blob_price)).
Local Transparent Yi guestAst.
Lemma Yfvk:YmF(strlit "calculate_blob_gas_price") [(strlit "excess_blob_gas",One)] (Yh guestFn_calculate_blob_gas_price)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Lemma YhK9 F:@Ydk F(YaZ YdjL).
Proof. unfold YdjL;apply Ya58;exact(YmI _ _ _ _ _ _(YcBQ F)Yfvk(@sharp_blob_price F)). Qed.
Definition Yfvm:N:=10883585092138164305554.
Example blob_header_checked:YaZ YdjL(strlit "validate_header")=Some Yfvm.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdjL.
Definition Ybn7 f:=if bool_decide(f=strlit "validate_header")then Some Yfvm else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else YboL f.
Definition YcI4 vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else Ybn7 f.
Definition Yedh f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init"))
then Some(0,[f])else option_map Y4v(Ybn7 f).
Definition Yfvq vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Ybim si ph eb f.
 
Definition YbUH:N:=8514195507562038337002448.
Example blob_attempt_structure:fine_open_quote Yedh(Yh guestFn_run_attempt)=Some(YbUH,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ybn7.
Lemma YhK2 vh si ph eb f:YU1(Yfvq vh si ph eb) (Yedh f) (YcI4 vh si ph eb f).
Proof.
unfold Yedh,YcI4;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yaew;
intros t[= <-];unfold open_value,Yfvq,Ybim;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem YhK1 vh si ph eb:YdL(YcI4 vh si ph eb) (Yh guestFn_run_attempt)=Some(YbUH+vh+si+ph+eb).
Proof.
pose proof(YcQi _ _ _(YhK2 vh si ph eb)_ _ blob_attempt_structure)as Eq.
rewrite Eq;change(Some(YbUH+(si+(ph+(vh+(eb+0)))))=Some(YbUH+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent Ybn7.
Lemma Yedk F:@Ydk F Ybn7.
Proof.
intros f args p sh n D;unfold Ybn7;
destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(YhK9 F _ _ _ _ _ D blob_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _ <- _;exact(database_work F). }
exact(Yegd _ _ _ _ _ D).
Qed.
Local Opaque Ybn7 YbUH.
Theorem YhK5 {F} root(start:state 64 F)vh si ph eb:
Ycj root start YRp vh ->
Ycj root start(Yh guestFn_state_init)si ->
Ycj root start(Yh guestFn_payload_header)ph ->
Ycj root start(Yh guestFn_execute_block)eb ->
Ycj root start(Yh guestFn_run_attempt) (YbUH+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YSo root start _(YcI4 vh si ph eb)_ _ _(YVN _) (YhK1 vh si ph eb)).
intros f ps p sh n D;unfold YcI4;destruct attempt_decls as(S & P & E & V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _ <- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _ <- _;exact Si. }
intros Price;apply Yfu;exact(Yedk _ _ _ _ _ _ D Price).
Qed.
Theorem YhKN vh:Yjj YRp vh ->phase_ok Attempt(YbUH+vh).
Proof. intro V;refine(Yb9 _ _ _(YaI _ _ Yh1 V));intros input ctxt s0 k(_ & Vh);cbv zeta;intros a b c A B C;exact(YhK5 _ _ vh a b c Vh A B C). Qed.
End Qbvg.

Module QcPR.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb QbL QaS Qcm.

Definition YUp(gs:fmap varname(v 64)):N:=
match FLOOKUP gs(strlit "heap_ptr")with
| Some(Val(panSem.Word p))=>if w2n p<=?w2n Yy then w2n Yy-w2n p else w2n Yy+400
| _=>w2n Yy+400 end.

Theorem YkSL {F}(s t:state 64 F)ret:
code s=Yi -> evaluate(YDz,s)=(Some(panSem.Return ret),t) ->
YUp(globals t)+400<=YUp(globals s).
Proof.
intros C E.
destruct(YgP _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a & z & Path & R & _ & Bind).
destruct(YrI _ _ _ _ _ Path _ _ Bind)as(last & End & Mem);rewrite E in End;injection End as <-.
pose proof(YbMj _ _ _ _ _ Path C ltac:(vm_compute;reflexivity))as Same.
pose proof(eq_trans(YlG _ _ _ _ R)C)as Ca.
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
change(extra.OPT_MMAP(eval a) [Const(n2w 400)])with(Some[ValWord(n2w 400:word 64)])in Bind;cbn beta iota in Bind.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Bind].
destruct(clock a=?0)eqn:Tick;[discriminate Bind|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(b,_))as[[r|]mid]eqn:Call;[destruct r|];try discriminate Bind.
destruct(_ && _)%bool eqn:Sh;[|discriminate Bind].
destruct(evaluate(YY1,_))as[r last]eqn:Tail;injection Bind as -> <-.
rewrite Ca in L.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(n & Eq & Arg & ->).
injection Eq as <-.
destruct(YdK(set_locals ls(dec_clock a))mid(n2w 400)_ Ca Arg Call)as(p & Hp & Room & Upper & _ & _ & G).
assert(A:YaG(w2n(Yaa p(n2w 400))) (globals mid)).
{ exists(Yaa p(n2w 400));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|exact Upper]]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in Tail end.
assert(C1:code first=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)Ca).
destruct(Yhk YY1 first last _ ret C1 ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)A Tail)as(h & Ptr & Grow & Hi).
unfold YUp;unfold heap_key in Same.
change(FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord p))in Hp.
rewrite(f_equal snd Mem:globals t=globals last),Ptr,<-Same,Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Hi).
change(w2n(n2w 400:word 64))with 400 in Room.
destruct(w2n p<=?w2n Yy)eqn:Le;[apply N.leb_le in Le;specialize(Room Le)|];lia.
Qed.
Definition decoder:=Yh guestFn_decode_transaction.
Definition wrapper_call:=match decoder with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>Skip end.
Local Lemma YlSj {F} (s t:state 64 F) :
code s=Yi ->evaluate(wrapper_call,s)=(None,t) ->
exists ret,FLOOKUP(locals t)(strlit "tx")=Some ret /\YUp(globals t)+400<=YUp(globals s).
Proof.
intros C E;unfold wrapper_call,decoder,Yh,guestFn_decode_transaction in E;cbn[body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
assert(D:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YDz,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
destruct(evaluate(YDz,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;try destruct r;try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
exists v;split;[cbn[set_kvar set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YkSL(set_locals ls(dec_clock s))z v C Call)].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_ && _)%bool in E;[|discriminate E];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(eval _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;discriminate E.
Qed.
Import Qbj.
Local Lemma YhEn {F} dst tag key h f args:
@Ybvn F h -> @Ybvn F(Call(Some(Some dst,Some(tag,(key,h))))f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
- destruct dst;destruct(negb _)in E;[injection E as <- _;exact I|];destruct(is_valid_value _ _ _ _)in E;injection E as <- _;exact I.
- destruct(bool_decide _)in E;[|injection E as <- _;exact I];destruct(FLOOKUP _ _)in E;[|injection E as <- _;exact I].
destruct(_ && _)%bool in E;[exact(IH _ _ _ E)|injection E as <- _;exact I].
Qed.
Local Lemma YkoZ {F} id e:@Ybvn F(Raise id e).
Proof. intros a b r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _)in E;[destruct(eval _ _)in E;[destruct(_ && _)%bool in E|]|];injection E as <- _;exact I. Qed.
Theorem Yinm {F}(s t:state 64 F)ret:
code s=Yi -> evaluate(decoder,s)=(Some(panSem.Return ret),t) ->
YUp(globals t)+400<=YUp(globals s).
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(y & z & _ & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(st0:=st)in * end.
change(evaluate(Seq wrapper_call(panLang.Return(Var Local(strlit "tx"))),st0)=(Some(panSem.Return ret),z))in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(wrapper_call,st0))as[[r|]v]eqn:Call.
{ injection B as -> _;assert(H:@Ybvn F wrapper_call)by(apply YhEn;apply YkoZ);exact(False_rect _(H st0 v _ Call)). }
rename B into Tail.
destruct(YlSj st0 v M Call)as(rv & Assigned & Growth).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Assigned in Tail;destruct(_ <=? _)in Tail;[injection Tail as -> <-|discriminate Tail].
exact Growth.
Qed.
End QcPR.

Module QcPS.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import QcPR QaS QqG Qcu Qaxk Qib Qb3 Qa7I Qay.
Lemma YfMx gs:YUp gs<=w2n Yy+400.
Proof.
unfold YUp;destruct(FLOOKUP _ _)as[[[p]| |]|];try lia;destruct(_<=?_);lia.
Qed.
Lemma Yims gs gs':YUp gs<w2n Yy+400 ->
(forall low,YaG low gs -> YaG low gs') ->
YUp gs'<=YUp gs.
Proof.
unfold YUp;destruct(FLOOKUP gs _)as[[[p]| |]|]eqn:H;try lia.
destruct(w2n p<=?w2n Yy)eqn:Le;[apply N.leb_le in Le|lia].
intros _ Keep;destruct(Keep(w2n p) (ex_intro _ p(conj H(conj(N.le_refl _)Le))))as(h&P&L&U).
rewrite P;cbn[ValWord];rewrite(proj2(N.leb_le _ _)U);lia.
Qed.
Definition row_tail:=match snd YaeO with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma Ye3t {F}(s t:state 64 F)res: (res=None \/ res=Some panSem.Continue) ->
code s=Yi ->evaluate(snd YaeO,s)=(res,t) ->
YUp(globals t)+400<=YUp(globals s).
Proof.
intros Resume C E.
unfold YaeO,YRp,Yh,guestFn_is_valid_versioned_hashes in E;cbn[body snd]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|destruct Resume as[->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|destruct Resume as[->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct Resume as[->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try solve[destruct Resume as[->| ->];discriminate E].
destruct(_ && _)%bool in E;[|destruct Resume as[->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r last]eqn:Body end.
injection E as -> <-.
assert(D:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decoder,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Yinm(set_locals ls(dec_clock s))z _ C R)as Grow.
change(YUp(globals z)+400<=YUp(globals s))in Grow.
change(YUp(globals last)+400<=YUp(globals s)).
assert(Kept:YUp(globals last)<=YUp(globals z)).
{ apply Yims;[pose proof(YfMx(globals s));lia|].
intros low Old.
lazymatch type of Body with evaluate(_,?st)=_=>set(first:=st)in Body end.
assert(C1:code first=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
exact(YWE row_tail first last low res C1 ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Old Body ltac:(destruct Resume as[->| ->];exact I)). }
lia.
Qed.
Definition decoder_rows:N:=7381977.
Definition Ycou:=While(fst YaeO) (snd YaeO).
Theorem Yi07 F:@Ycm F YI Ycou
(YI Ycou+(YI Ycou+YaRS)*decoder_rows).
Proof.
intros s r t k M E Good Work.
set(rank:=fun u:state 64 F=>1+YUp(globals u)/400).
assert(B:k<=YI Ycou+(YI Ycou+YaRS)*rank s).
{ unfold Ycou.
eapply(YnI YI(fst YaeO) (snd YaeO)
(fun st j=>mapped st /\j=rank st)YaRS);
[|exact(conj M eq_refl)|exact E|exact Good|exact Work].
intros st j w res u(Map & ->)G Nz Tick Step NT.
split;[intros h;exact(YleW F(dec_clock st)res u h Map Step NT)|].
unfold rank;destruct res as[exit|];[destruct exit|];try lia.
all:exists(rank u);split.
1,3:match type of Step with _=(?kind,_)=>pose proof(Ye3t(dec_clock st)u kind ltac:(first[left;reflexivity|right;reflexivity]) (proj1 Map)Step)as Growth end;
change(YUp(globals u)+400<=YUp(globals st))in Growth;unfold rank;lia.
all:exact(conj(YP _(dec_clock st)_ _ Step Map)eq_refl). }
eapply N.le_trans;[exact B|apply N.add_le_mono_l,N.mul_le_mono_l].
unfold rank,decoder_rows;pose proof(YfMx(globals s))as U;change(w2n Yy)with 2952790016 in U;lia.
Qed.
End QcPS.

Module Qb0v.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Import QaBN QbIs QaOT.
Open Scope N_scope.
Open Scope hol_string_scope.
Import Qa7I QcPS.
Definition Yf6M(g:exp 64)(b:prog 64):=Some((YI(While g b)+YaRS)*decoder_rows).
Definition Ydzb:N:=20339536947229909112476646587150.
Example heap_versioned_checked:normal_quote_using Yf6M(fun _=>None)YRp=Some Ydzb.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi3A F:@Ycm F YI YRp Ydzb.
Proof.
refine(@YAk F Yf6M(fun _=>None)_ YRp Ydzb _ heap_versioned_checked);[intros f args p sh k D H;discriminate H|].
unfold YRp,Yh;cbn[guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra E;apply some_value' in E;subst extra;exact(Yi07 F).
Qed.
Definition Yb0x f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Ydzb else if bool_decide(f=strlit "validate_header")then Some Ye8S else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else YboL f.
Definition YcSQ si ph eb f:=
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else Yb0x f.
Definition Yeya f:=
if bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init")
then Some(0,[f])else option_map Y4v(Yb0x f).
Definition Yb0s:N:=101152278653741003748579600718163.
Example heap_attempt_structure:fine_open_quote Yeya(Yh guestFn_run_attempt)=Some(Yb0s,List.map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yb0x.
Lemma Yi3p si ph eb f:YU1(Ybim si ph eb) (Yeya f) (YcSQ si ph eb f).
Proof.
unfold Yeya,YcSQ;destruct(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yaew;
intros t[= <-];unfold open_value,Ybim;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem Yi3o si ph eb:YdL(YcSQ si ph eb) (Yh guestFn_run_attempt)=Some(Yb0s+si+ph+eb).
Proof.
pose proof(YcQi _ _ _(Yi3p si ph eb)_ _ heap_attempt_structure)as Eq.
rewrite Eq;change(Some(Yb0s+(si+(ph+(eb+0))))=Some(Yb0s+si+ph+eb));f_equal;lia.
Qed.
Local Transparent Yb0x.
Lemma Yi3q F:@Ydk F Yb0x.
Proof.
intros f args p sh n D;unfold Yb0x;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:A.
{ apply bool_decide_spec in A;subst f;intros[= <-];destruct attempt_decls as(_ & _ & _ & V);rewrite V in D;injection D as _ <- _;exact(Yi3A F). }
destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(YcBQ F _ _ _ _ _ D slot_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _ <- _;exact(database_work F). }
exact(Yegd _ _ _ _ _ D).
Qed.
Local Opaque Yb0x Yb0s.
Theorem Yi3t {F} root(start:state 64 F)si ph eb:
Ycj root start(Yh guestFn_state_init)si ->
Ycj root start(Yh guestFn_payload_header)ph ->
Ycj root start(Yh guestFn_execute_block)eb ->
Ycj root start(Yh guestFn_run_attempt) (Yb0s+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YSo root start _(YcSQ si ph eb)_ _ _(YVN _) (Yi3o si ph eb)).
intros f ps p sh n D;unfold YcSQ;destruct attempt_decls as(S & P & E & V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _ <- _;exact Si. }
intros Price;apply Yfu;exact(Yi3q _ _ _ _ _ _ D Price).
Qed.
Import QjV Qgi Qgl QmQ QrN Qqf.
Theorem Yi25:phase_ok Attempt Yb0s.
Proof. refine(Yb9 _ _ _ Yh1);intros input ctxt s0 k _;cbv zeta;intros a b c A B C;exact(Yi3t _ _ a b c A B C). Qed.
End Qb0v.

Module QSn.
Import QZj QaFJ Qv1 QdM QNS.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qi7 QhC Q2R Qau2 QzY QJu QawR QazK QvN QJ3 QeD QAs Qb9 QYe QDP QeH Qas QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qsk Qn5 Qab Qai QJ Qcn Qac Qag QauM Q0T Qof Qiv Qsh Qnu Qaa QN Qaq QdY QG Qaz.
Import QaHb Qig Qah Qba Qlj Qdj Qcs QiO QhV Qnz Qbk QaU Qaf.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QJ QJp QJY Qd7 Qc5 Q50 Qwy QQU Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).




Definition no_destroy(l:list funname)f:=in_list l f &&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).


















End TrackCache.
End QSn.

Module QMg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaQn QfI Qbe QaB QY QT QU Qvz QQ QanS Qab Qac Qag Qaf QJ Qbs QN QdY QadL Qad Qbo Qam QawJ Qav Qae.

Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa6G.
Import QT QBZ QU Qbpv Q6Q QaD QNI QaM QQ Qa6 Qab Qe7 Qd7 Qag Q4K Qaf Qao QJ Qbv Qaa QN QdY Qaz Qby Qam.

Import QbzQ.
Import Qav4 Qbpu Qbm1 Qbm0 Qbo Qad Qae Qc5 QeV QaV.
Import alignment.
Import QjN Qac.
Import QZj QaFJ Qaa6 QTD QdM QaG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qi7 Qau2 QaNt QJu QawR QPl QvN QaAE QAs Qb9 QYe QaeT QbrH QNR QDP Qas QT QBZ QU Qan Qaj Qvz Qnl QaD Qhk QQ QbZ Qa6 QeV Qsk Qn5 Qab Qai Qaf QJ Qcn Qsv Q0T QbAt Qnu Qaa QN QdY QG Qnt QbpX Qaz Qby Qad Qam QAy QaJe Q1m.
Import Qch Qdc Q8m QcR QJp QJY Qd7 Qc5 Q50 Qa59 Qwy QQU Qlk QSn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Section Unique.
Variables(mark:prog 64->bool)(outside allow:funname->bool)(root:prog 64).
Hypothesis closed:forallb(Qax.YaE mark outside)(functions guestAst)=true.
Hypothesis table:forallb(Qax.YaE(fun a=>negb(separated mark outside a))allow)(functions guestAst)=true.
Hypothesis start_ok:Qax.excludes_site(fun a=>negb(separated mark outside a))allow root=true.


End Unique.
Section Receiver.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y7w(strlit "r"))
(Seq receiver_add(Seq(YaqB(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yh guestFn_u256_add,fields)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.



End Receiver.
Section Walk.
Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).
Definition move_reach:=Eval vm_compute in Yxn move.
Definition move_commit key account(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=key) &&bool_decide(v=account)
|_=>false end.
Definition receiver_point:=move_commit(strlit "recipient")(strlit "r").
Definition invokes(f:funname)(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Definition other_point p:=invokes(strlit "modify_state_commit")p &&negb(Yaia p||receiver_point p).
Definition commit_mark(p:prog 64):bool:=Yst p commit.
Example move_through_table:forallb(Yxh[strlit "modify_state_commit"]commit_mark(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_through:Qax.excludes_site commit_mark(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_marked:commit_mark commit=true.
Proof. vm_compute;reflexivity. Qed.
Example receiver_point_table:forallb(Qax.YaE receiver_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.




Example other_point_table:forallb(Qax.YaE other_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example other_point_move:Qax.excludes_site other_point(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.


Local Example recipient_suffix_checked:
prefix_target YakY[]move=Some receiver_balance_suffix /\
YakY receiver_balance_suffix=true /\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example move_writer_decls:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
Yeu(strlit "acct_copy")=true /\Yeu(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.



Example move_destroy_table:forallb(Yxh[strlit "modify_state_commit"]YkC(no_destroy move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_destroy_root:Qax.excludes_site YkC(no_destroy move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).
Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.


End Walk.
End QMg.

Module QnK.
Import QZj QaFJ Qv1 QdM QNS.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qi7 QhC Q2R Qau2 QzY QJu QawR QazK QvN QJ3 QeD QAs Qb9 QYe QDP QeH Qas QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qsk Qn5 Qab Qai QJ Qcn Qac Qag QauM Q0T Qof Qiv Qsh Qnu Qaa QN Qaq QdY QG Qaz.
Import QaHb Qig Qah Qba Qlj Qdj Qcs QiO QhV Qnz Qbk QaU Qaf.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QJ QJp QJY Qd7 Qc5 Q50 Qwy QQU Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaM QanS QQ Qat Qab Qfb Qac Qaf QJ Qbs Qaa Qad Qbo Qam Qav QbU Qae.
Import QN.

Import QPl QaP.
Import QU QZ QdS QSn QMg QaQn QawJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation copy:=(Y7w(strlit "a")).
Definition writer_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")].
Definition writer_body(T:prog 64):prog 64:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq copy T).
Definition writer_point(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=strlit "addr") &&bool_decide(v=strlit "a")
|_=>false end.
Lemma writer_point_shape p:writer_point p=true ->p=writer_commit.
Proof.
destruct p;try discriminate;cbn[writer_point].
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as[H C];apply andb_true_iff in H as[A B];apply bool_decide_spec in A,B,C;subst;reflexivity.
Qed.
 
Lemma reached_step {F}p(s:state 64 F)q u:reached p s q u ->q=p /\u=s \/exists p1 s1,child_run p s p1 s1 /\reached p1 s1 q u.
Proof.
intro R;induction R as[|a v q u R IH E];[now left|right].
destruct IH as[[-> ->]|(p1 & s1 & First & Later)];[exists q,u;split;[exact E|constructor]|].
exists p1,s1;split;[exact First|exact(reached_child _ _ _ _ _ _ Later E)].
Qed.
Definition late_run {F}lower p(s:state 64 F):Prop:=forall r t,evaluate(p,s)=(r,t) ->lower<=clock t.
Lemma late_reached {F}lower p(s:state 64 F)q u:late_run lower p s ->reached p s q u ->late_run lower q u.
Proof.
intros L R;induction R as[|a v q u R IH E];[exact L|intros r t Run].
pose proof(QfO.YDd _ _ _ _ E)as X;rewrite Run in X;cbn[snd]in X.
destruct(evaluate(a,v))as[r0 t0]eqn:Z;pose proof(IH _ _ Z);cbn[snd]in X;lia.
Qed.
Lemma step_seq {F}a b(s:state 64 F)mark q u:mark(Seq a b)=false ->mark q=true ->reached(Seq a b)s q u ->
reached a s q u \/exists m,evaluate(a,s)=(None,m) /\reached b m q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[now left|right;eauto].
Qed.
Lemma step_call {F}key sh f args b(s:state 64 F)(mark:prog 64->bool)q u:mark(DecCall key sh f args b)=false ->mark q=true ->reached(DecCall key sh f args b)s q u ->
(exists body ls rt,QJ.entry_call s f args body ls rt /\reached body(set_locals ls(dec_clock s))q u) \/
exists body ls rt val m,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\shape_of val=sh /\shape_of val=rt /\
reached b(set_var key val(set_locals(locals s)m))q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[left;eauto 7|right;do 5 eexists;repeat split;eauto].
Qed.
Definition amount_shaped {F}(s:state 64 F):Prop:=
(forall v,FLOOKUP(locals s)(strlit "amount")=Some v ->shape_of v=Comb[One;One;One;One]) /\
(forall v,FLOOKUP(locals s)(strlit "h")=Some v ->shape_of v=One) /\
(forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One).
Record changed_copy {F}(hp:word 64)(s u:state 64 F):Prop:=Build_changed_copy
{ copy_names:globals u=globals s;copy_domain:memaddrs u=memaddrs s;Ydok:be u=be s;
YaNd:FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr");
copy_pointer:FLOOKUP(locals u)(strlit "a")=FLOOKUP(locals s)(strlit "a");
copy_amount:FLOOKUP(locals u)(strlit "amount")=FLOOKUP(locals s)(strlit "amount");
copy_hash:FLOOKUP(locals u)(strlit "h")=FLOOKUP(locals s)(strlit "h");
copy_other:forall a,w2n a+8<=w2n hp \/w2n hp+56<=w2n a ->memory u a=memory s a }.
Definition writer_tail(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->
amount_shaped s ->reached T s writer_commit u ->changed_copy hp s u.
Definition point_reach:=Eval vm_compute in Yxn getter.
Local Example point_table:forallb(Qax.YaE writer_point(in_list point_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example point_getter:Qax.excludes_site writer_point(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_table:forallb(fun d=>negb(in_list point_reach(fst d))||keeps_key(strlit "empty_code_hash")(in_list point_reach)(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_getter:keeps_key(strlit "empty_code_hash")(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Lemma getter_no_point {F}(s:state 64 F)u:code s=Yi ->reached getter s writer_commit u ->False.
Proof. intros C R;pose proof(Qax.YaT _ _ point_table getter s writer_commit u C point_getter R)as X;vm_compute in X;discriminate X. Qed.
Local Example writer_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Lemma changed_copy_refl {F}hp(s:state 64 F):changed_copy hp s s.
Proof. constructor;reflexivity. Qed.
Lemma changed_copy_trans {F}hp(s t u:state 64 F):changed_copy hp s t ->changed_copy hp t u ->changed_copy hp s u.
Proof. intros[A1 A2 A3 A4 A5 A6 A7 A8][B1 B2 B3 B4 B5 B6 B7 B8];constructor;try congruence;intros a W;rewrite(B8 a W);exact(A8 a W). Qed.
Lemma changed_store {F}(s t:state 64 F)hp off e(W:N):off+W<=56 ->w2n hp+56<=2952790016 ->Ya s(strlit "a")hp ->
(forall w,eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e,s)=(None,t) ->changed_copy hp s t.
Proof.
intros Fit Room Ptr Width Run.
assert(Off:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Address:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w off)])=Some(ValWord(hp+n2w off)%w))by exact(Ybc s _ hp(n2w off)Ptr).
destruct(YKr _ e s t None(hp+n2w off)%w W Address ltac:(change(dimword 64)with 18446744073709551616;lia)Width Run)as(G & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
constructor;[exact G|exact D|exact B| | | | |].
1-4:exact(Ybl _(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e)eq_refl _ _ _ Run Logic.I).
intros a H;apply Keep;unfold Ylg;rewrite Off;lia.
Qed.
Definition copy_reach:=Eval vm_compute in Yxn(Yh guestFn_acct_copy).
Definition copy_allow f:=in_list copy_reach f||bool_decide(f=strlit "acct_copy").
Local Example YbpI:forallb(Qax.YaE writer_point copy_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_root:Qax.excludes_site writer_point copy_allow copy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_no_point {F}(s:state 64 F)u:code s=Yi ->reached copy s writer_commit u ->False.
Proof. intros C R;pose proof(Qax.YaT _ _ YbpI copy s writer_commit u C copy_root R)as X;vm_compute in X;discriminate X. Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit {F}(s w:state 64 F)addr:
mapped s ->Ya s(strlit "addr")addr ->amount_shaped s ->
(forall en loaded value,reached body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
reached body s writer_commit w ->
exists en loaded value hp next,
reached body s getter en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya w(strlit "addr")addr /\Ya w(strlit "a")hp /\fresh_output loaded w hp next /\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Amount Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter /\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs & Args & Lookup & _);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
destruct(QbL.YdY _ _ _ _ _ _ _ _(proj1 writer_callees)Lookup)as(x & E & Name & ->).
injection E as <-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b & ls & rt & En & In)|(b & ls & rt & value & loaded & En & ReadRun & Shape & Ret & AtCopy)].
{ destruct(Arg _ _ _ En)as(-> & _);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> & AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp & Heap & Align & Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var(strlit "a")value(set_locals(locals s)loaded)))
by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var(strlit "a")value(set_locals(locals s)loaded))in *.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied & Copy & Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(Yagt before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr & Fit & NamesCopy & Frame & HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yy)with 2952790016 in Limit;lia).
assert(Shaped:amount_shaped copied).
{ destruct Amount as(Am & Ha & Em).
split;[|split];intros x0 W.
- rewrite(Ybl(strlit "amount")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Am x0 W).
- rewrite(Ybl(strlit "h")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Ha x0 W).
- rewrite NamesCopy,FLOOKUP_UPDATE in W;cbn[set_var set_locals globals]in W.
apply(Em x0);rewrite<-W;symmetry.
exact(Yao(strlit "empty_code_hash")(in_list point_reach)empty_hash_table(getter,set_locals ls(dec_clock s))(proj1 Map)empty_hash_getter _ _ ReadRun). }
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Shaped Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybl(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:Ya w(strlit "a")hp)by(unfold Ya;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(Yaa hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+ exact OldPtr.
+ change(Yo w(Yaa hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+ exact High.
- constructor.
+ exact OldPtr.
+ change(Yo w(Yaa hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+ change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
 
Definition other_commit p:=invokes(strlit "modify_state_commit")p &&negb(writer_point p).
Section Pinned.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variables(T:prog 64)(reach:list funname)(unique:prog 64->bool).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(Yxh[strlit "modify_state_commit"]YkC(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qax.excludes_site YkC(no_destroy reach)body=true.
Hypothesis Yapg:forallb(Qax.YaE other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qax.excludes_site other_commit(in_list reach)body=true.
Theorem attempt_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yec d ->reached Yec d body s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->late_run lower body s ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys body s.
Proof.
intros D boot builder Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(YN _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yec d p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA boot))YaD).
{ intros p u Route.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3z input ctxt initial k d D Root). }
pose proof Seed as(_ & i0 & a0 & l0 & (_ & (h0 & _ & _ & _ & _ & (Ws & _)) & _) & _).
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y3A input ctxt initial k d D Root)
as(h_init & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct(Yap2 input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High & Order & _ & Before & After & _).
pose proof(Yarz s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached body s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(late_reached _ _ _ _ _ Late At _ _ Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb2 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z /\Yb1 g z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0m input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New & Keep & Words);auto.
- destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New & Keep & Words);auto. }
destruct Both as(New & Keep & Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb2 g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).

pose proof(Yarz g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ YeJ g bs ca \/
YeR g tx 8 20 ca /\YeR g bs 72 20 ca).
{ destruct(YvE bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(YfL g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(Yax9 input ctxt initial k lower Yec d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items ca val ws item kb
D Origin Map Root(Yn _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Ycb s g z bs tx(YdM s s g bs tx E(Yja s bs tx))
(Y7O input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qcr.entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaT _ _ Yapg body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2: destruct Case as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh0 & Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in *.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:Ya u(strlit "addr")ca).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(YN _ _(proj1 M)_ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz & Snap).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb2 z u _ _ _ _ _ _(fun X H=>proj1(Yxg z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ & JK).
rewrite(proj2(Yam _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(Yam _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(Yap2 input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_ & _ & Buf & _ & _ & Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Ycb s z u bs tx Snap
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YKn cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).

assert(ReadTx:Yol tx ca \/Yb4 u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
assert(Gap:YuH log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0 & In0 & Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
destruct(YkR u ws bs item(proj1 Cache)Placed)as(Base & Span).
pose proof(commit_cheap_destroys boot u bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)inner ws item kb ca
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YMD _ _ _ _ _ _ _ Ku))as Cheap.
exact Cheap.
Qed.
Theorem indexed_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->w2n(YE bs)+64<=w2n log ->
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yz d ->reached Yz d body s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->late_run lower body s ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys body s.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yi)as C.
destruct dispatch_after_init_checked as(Closed & Base & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Base Bad Root)as(q & st & Q & Init & From).
pose proof(Yc9 Yd6 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(attempt_writer_destroys sel ws kb input ctxt initial k st s ca lower bs pl rows n bo arr tx log buf msg fence first
D Init(Yn _ _ _ _ _ _ From Rd)U P M Amount I Addr K J Floor Late Seed).
Qed.
End Pinned.
End QnK.

Module QaKs.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.


Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


 
Definition Yaga(p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition YbUA(f:mlstring):bool:=negb(existsb(fun g=>bool_decide(f=strlit g))
["process_withdrawals";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"run_attempt";"main";"verify_stateless_new_payload";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"]).
Example inc_scope:List.forallb(YaE Yaga YbUA)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrest:=match wb with Seq _ q=>q|_=>panLang.Skip end.
Example wb_shape:wb=Seq Qc1.fresh_tx_call wrest.
Proof. reflexivity. Qed.
Definition wtail:=Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0))).
Example wrest_shape:exists e1 e2,wrest=Dec(strlit "nwd")One e1(Dec(strlit "wd")One e2(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(While withdrawal_guard withdrawal_iteration)wtail))) /\
e1=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]) /\e2=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]).
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Example inc_free:excludes_site Yaga YbUA Qc1.fresh_tx_call=true /\
excludes_site Yaga YbUA(While withdrawal_guard withdrawal_iteration)=true /\excludes_site Yaga YbUA(Yh guestFn_incorporate_tx_into_block)=true /\Yaga withdrawal_merge=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma no_inc {F}(s u:state 64 F)p:code s=Yi ->excludes_site Yaga YbUA p=true ->reached p s withdrawal_merge u ->False.
Proof. intros C E R;pose proof(YaT _ _ inc_scope p s _ u C E R)as Bad;rewrite(proj2(proj2(proj2 inc_free)))in Bad;discriminate Bad. Qed.
Lemma Yezz:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(Yh guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylv8 {F}(s u:state 64 F):code s=Yi ->reached wtail s withdrawal_merge u ->u=s.
Proof.
intros C R;destruct(seq_head _ _ _ _ _ R)as[(E & _)|[In|(t & E & Later)]].
- discriminate E.
- destruct(YTf _ _ _ _ _ In)as[(_ & E)|(b & ls & rt & (vs & A & L & T) & Deep)];[exact E|exfalso].
rewrite C in L;unfold lookup_code in L;rewrite Yezz in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
refine(no_inc _ _ _ _(proj1(proj2(proj2 inc_free)))Deep);exact C.
- exfalso;refine(no_inc _ _ _(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq withdrawal_merge panLang.Skip)s) (seq_right_run _ _ _ _ E)))_ Later);vm_compute;reflexivity.
Qed.
Theorem YgMq input ctxt s0 k u lower bo arr pl rows n bs cell nibu en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YiW u ->reached YiW u withdrawal_merge en ->lower<=clock en ->
Ya u(strlit "pl")pl ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
FLOOKUP(globals u)YaD=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->
w2n YF<=w2n pl ->w2n nibu+64<=w2n pl ->
w2n bs+80<=w2n(YE bs) ->
YbO u bo arr pl rows n bs cell ->
exists s idx w buf pins directory floor,reached QG.entry_call start wb s /\reached wb s withdrawal_merge en /\w_bs w=bs /\
withdrawal_tables en bo arr idx w /\system_builder_geometry en(w_bs w)(w_ts w)arr buf floor /\
YaV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
YvD en(w_ts w)pins /\map fst pins=[24;32;48] /\
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\
FLOOKUP(globals en)YaD=Some(ValWord nibu) /\w2n nibu+64<=floor /\w2n YF<=floor.
Proof.
intros D start U P AtCall Path Cut Pl CSp CellBs Nu NibC Spl NibPl BeforeKey CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:lower<=clock u)by(pose proof(YaH _ _ _ _ Path);lia).
destruct(YTw YalM YiW start u lower withdrawal_after_block_record M Base U P AtCall Tu)as(b0 & out & _ & Out & _ & CallSite).
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(pc & ls & sh & (vs & Args & Look & Tick) & R)];[discriminate E|].
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of R with reached _ ?st _ _=>set(s:=st)in * end.
assert(AtBody:reached YiW u wb s).
{ eapply reached_child;[apply reached_root|econstructor;exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact Tick]]]. }
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyQ u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
assert(Csx:code s=Yi)by exact(proj1 Mu).
pose proof(R:reached wb s withdrawal_merge en)as Way;rewrite wb_shape in Way.
destruct(seq_head _ _ _ _ _ Way)as[(E & _)|[In|(mid & New & Rest)]];[discriminate E|exfalso;exact(no_inc _ _ _ Csx(proj1 inc_free)In)|].
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(CutM:lower<=clock mid)by(pose proof(YaH _ _ _ _ Rest);lia).
assert(Cut0':lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ New);lia).
destruct(YaVD start s mid lower bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(YtK start s mid lower M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yhv _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
 
assert(Key:w_buf w=YE bs).
{ assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct withdrawal_key_checks as(BadW & Kw).
destruct(Yft _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' & Bs' & Sk').
pose proof(YN _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_ & _ & _ & _ & Kst & Tall & _).
destruct sys_cut_checks as(_ & Kt & Ball & _).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yam _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs')))by(rewrite(proj2(Yam _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(Yn _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yam _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At,Rest.
destruct(Yajh _ _ _ _ _ _ _ Rest)as[(E & _)|(cnt & ReadN & G1 & Rest1)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ At G1)as A1.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(Yajh _ _ _ _ _ _ _ Rest1)as[(E & _)|(ptr & ReadP & G2 & Rest2)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ A1 G2)as A2.
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yav;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as -> end.
destruct(Yajh _ _ _ _ _ _ _ Rest2)as[(E & _)|(i & Zv & G3 & Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as <-.
pose proof(reached_child _ _ _ _ _ _ A2 G3)as A3.
match type of Rest3 with reached _ ?st _ _=>set(b:=st)in * end.
assert(Cbx:code b=Yi)by exact(YN _ _ Csx _ _ A3).
destruct(seq_head _ _ _ _ _ Rest3)as[(E & _)|[In|(en' & Loop & Later)]];[discriminate E|exfalso;exact(no_inc _ _ _ Cbx(proj1(proj2 inc_free))In)|].
assert(Cex:code en'=Yi)by exact(YN _ _ Cbx _ _(reached_child _ _ _ _ _ _(reached_root(Seq(While withdrawal_guard withdrawal_iteration)panLang.Skip)b) (seq_right_run _ _ _ _ Loop))).
pose proof(Ylv8 _ _ Cex Later)as <-.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YzK mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yav;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yav;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(YbBc input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(Yn _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaD=Some(ValWord nibu))
by(rewrite(proj2(Yam _ _(proj1 nibble_key_checked)YiW u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YaBg start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0' New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YC6 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(Yaem mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Y9A b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y2R bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(MergeSite:reached wb s withdrawal_merge en)by exact R.
pose proof(Yn _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
pose proof Cut as LoopCut.
assert(Complete:Y9A en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(YcdR bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)
input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite <-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
assert(We:YcFB suffix stop en bo arr idx w).
{ apply(YcFD suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(YcFA en w suffix stop Source)as(pins & Offsets & Pin).
assert(Nib0:FLOOKUP(globals en)YaD=Some(ValWord nibu))
by(rewrite(proj2(Yam _ _(proj1 nibble_key_checked)YiW u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof Complete as((Wen & (Gen & _)) & Cen).
assert(MergeKey:FLOOKUP(globals en)Ybz=Some(ValWord keybuf))
by(rewrite(YaeQ s en _(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
destruct(Y62 en bo arr idx w Wen(YMi input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))
as(KeyId & KeyLow & KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)
by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
exists s,idx,w,keybuf,pins,directory,floor.
split;[exact(Yn _ _ _ _ _ _ Out Site)|split;[exact R|split;[exact(eq_sym Eq)|]]].
refine(conj Wen(conj Geo(conj Gen(conj Pin(conj Offsets(conj Cen(conj Nib0(conj _ _))))))));lia.
Qed.
End QaKs.

Module QdRx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYF QYi Qvd QKs Qcp.
Import QXm Q0q QTb QWb QV9 QWJ QiO QhV Qew QdF QbJ Qcg QiW QCp Qai Qah Qth Qag Qba.
Import QhO QbtT QTc QF3 Qas.
Import alignment.
Import Qbwi QhA Qc4 QeU Qd2 QdU QgC.
Import QSj.
Theorem Ylym input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->
reached(Yh guestFn_process_withdrawals)body Ybk en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
YaV u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->YvD u(w_ts w)pins ->
Yp3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
YcF u hp directory segments records zones ->
Yla u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YaV z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
Yp3 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones /\
YcF z top directory more records zones /\
Yla z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones /\
(forall a,YD5(w_ts w)cell pins a ->memory z a=memory u a) /\
YJ8 u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybz=Some(ValWord buf)).
{ rewrite(YaeQ body u _ Ce Full),<-(YaeQ body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaD YsQ Ybk=true)Hit));exact Nib. }
destruct(Y62 en bo arr idx w W(YMi input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(Ygaw input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(Yb1Q start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
-
exact Cut.
Qed.
End QdRx.

Module QcPT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYF QYi Qvd QKs Qcp.
Import QXm QTb QWb QV9 QWJ QiO QhV Qew QdF QbJ Qcg QiW QCp Qai Qah Qth Qag Qba.
Import QTc QC4 QhO.
Import QJS Q0z QF3 Qas QT3 Qei Q0p QAO QzP QZ2 QKU Q0q.
Import alignment.

Import Qtn QZA Q0A QSj Q0B QNs QbW Qcb QWZ Qaz QjG Qc4 QeU QgC Qd2 QdU QhA.

Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QU Qaa QY Qbi.
Import QbhO QUh QaI Qak Qbz.
Import Qbpa QKU QdF Qbe Qc0.
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qcg Qac QzP QZ2 QC4 QTb Qdf.
Import QmM Qei QAO Qfo.
Import Qem QcdW QdRx.
Open Scope N_scope.
Lemma Ylx5 {F} lower root(s:state 64 F)P:
code s=Yi ->Ybas lower root s P(Yvy YOM) ->
Ybas lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold Yvy in Reader;apply existsb_exists in Reader as(name & In & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yl fin=Yl en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YIJ(Yh guestFn_htab_item)eq_refl en fin _(YN _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YZc en fin _(YN _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YIJ(Yh guestFn_u256_eq)eq_refl en fin _(YN _ _ C _ _ Visit)Ev).
Qed.

Theorem YlOD input ctxt s0 k body en b first mid w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Ybk en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached Ybk en YbG b ->
Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first ->
Yl first=Yl b ->
evaluate(While outer_guard Ydw,first)=(None,mid) ->lower<=clock mid ->
YaV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
YvD en(w_ts w)pins ->
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n YF<=floor ->
Yo5 mid /\
YaV mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Loop Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YF)with 2701132496 in Floor;lia).

pose proof(YN _ _ C _ _ B)as Cb.


pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(Ybg en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yaj b tx 16(Yv item))by(change(Yaj(Yl b)tx 16(Yv item));rewrite B0;exact Slot).
assert(Peer:YRt en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)
by(intros[];reflexivity).
destruct(Y62 en bo arr idx w W
(YMi input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=YE bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
YaV y bs pl rows n bo arr tx log builder /\YvD y tx pins /\
YRt y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:timed_frame lower YbG b Q Ydw).
{ intros x out r It Body Good Time Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(Ya2M b x tx(Yv item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(checked_timed_frame lower Ydw x Q Cx(fun _=>false)account_scan_writer(Ylx5 lower _ x Q Cx _)ltac:(intros q X;discriminate X)Ydw ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Time Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime(Gu & Pu & Present & Cell & Current).
unfold Yvy in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\YoA h parts records zones more rs zs /\
YcF result top directory more rs zs /\Yla result top bs pl rows n bo arr tx log builder more rs zs /\
YaV result bs pl rows n bo arr tx log builder /\
Yp3 result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,YD5 tx cell pins a ->memory result a=memory u a) /\YJ8 u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMi input ctxt s0 k body _ u D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(Ybcn u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(YbsL input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(Yaem u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(Ylym input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[YOM map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)Ysj).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|
lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];
cbn[Ysj List.In];tauto. }
refine(YbVB start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yad _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YaSW start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yv q=Yv item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yv item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Yazx x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya6 x h0 h0 q item(YaO x h0 q Qready)
(YaO x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact GroupResult|split;[exact(YaQf u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(YauQ h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(Ya1o h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(timed_frame_loop lower YbG b Q outer_guard Ydw Step first mid None Here Loop Logic.I Cut Start)as Out.
destruct Out as(Gm & Pins & _ & Value & _).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:Yo5 mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
exact(conj Empty Gm).
Qed.
End QcPT.

Module QaRu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG Qayc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Ltac YhH H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(Yajh _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YlOr {F}(inc st:state 64 F):
code inc=Yi ->reached Ybk inc YsH st ->
exists b first z outer,reached Ybk inc YbG b /\
Yl b=Yl inc /\reached YbG b(While outer_guard Ydw)first /\Yl first=Yl b /\
evaluate(While outer_guard Ydw,first)=(None,z) /\eval z Yaof=Some outer /\st=set_var(strlit "outer")outer z /\reached YbG b YbX z.
Proof.
intros Ci Path;destruct site_marks as(_ & N1 & N2).
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(YsH=Ybk)in E;rewrite <-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=Yi)by exact Ci.
destruct incorporation_split as(q & Sq & Xq).
assert(Enter:reached Ybk inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybk inc YbG b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(Yctf t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YTf _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(YsH=YbG)in E;rewrite <-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached YbG b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
YhH In4 Enter2. YhH In4 Enter2. YhH In4 Enter2. YhH In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(Yctf _ _ _ Cf loop_scope In5). }
destruct(Yajh _ _ _ _ _ _ _ In5)as[(E & _)|(outer & Vo & _ & In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=Yi)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e & r & Sp & Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_ & E)|[In7|(w & Ew & In7)]].
- exact E.
- destruct(Ydig _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite <-Sp in In7;exact(Yctf _ _ _(none_code _(set_var(strlit "outer")outer z)_ Cz Ew)Xr In7). }
exists b,first,z,outer;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|split;[exact Same|refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2]]]]]]].
Qed.
Local Ltac YYG H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(Yajh _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YlOx {F}(inc st:state 64 F):
code inc=Yi ->reached Ybk inc YgD st ->
exists b first z,reached Ybk inc YbG b /\
Yl b=Yl inc /\reached YbG b(While outer_guard Ydw)first /\Yl first=Yl b /\
evaluate(While outer_guard Ydw,first)=(None,z) /\reached YbG b YbX z /\reached YbX z YgD st.
Proof.
intros Ci Path;destruct scan_site_marks as(_ & N1 & N2).
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(YgD=Ybk)in E;rewrite <-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=Yi)by exact Ci.
destruct scan_incorporation_split as(q & Sq & Xq).
assert(Enter:reached Ybk inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybk inc YbG b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(Yb4h t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YTf _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(YgD=YbG)in E;rewrite <-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached YbG b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
YYG In4 Enter2. YYG In4 Enter2. YYG In4 Enter2. YYG In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(Yb4h _ _ _ Cf scan_loop_scope In5). }
exists b,first,z;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QaRu.

Module QaUb.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D Qa3 Qa0A.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.


Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QaTs Qbmk Qk1 QaKs QcPT Qayc QJS QaRu Qaa QKm Qec QbJ Qcg QiW QbX QrZ QaSa Qao QhO QDf QKU Qaud QLU.
Local Opaque evaluate.
Theorem Yd4Y input ctxt s0 k high u inc b first mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->Ygd start(high+1) ->
reached QG.entry_call start wb u ->reached wb u Ybk inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->
reached YbG b(While outer_guard Ydw)first ->
Yl first=Yl b ->evaluate(While outer_guard Ydw,first)=(None,mid) -> high+1<=clock mid ->
Yo5 mid /\ exists bs pl rows n bo arr tx log builder,YaV mid bs pl rows n bo arr tx log builder.
Proof.
intros D start U0 P0 Seeds Txs At Path Build Frame Visit Entry Loop Cut.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3.
pose proof(YaH _ _ _ _ Path)as T4.
destruct withdraw_once as(Once & Lex & Mark & Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(Ya2r start u _ _ _ Once Lex Mark C At)as(bb & caller & args & ls & rt & Rb & R & Site & Enter & ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(YcoW bb(strlit "process_withdrawals")YiW caller args eq_refl R Site)as(z1 & v1 & h & t0 & E1 & V & E2 & E3 & Lh & Lt & R1).
pose proof(YaH _ _ _ _(Yac _ _ _ _ R1))as T5.
destruct(YcTi input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo & arr & pl & rows & n & bs & cell & nib & Pl & Bs & Cat & Ch & Done).
destruct(YbgA input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiW caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs & Ms & Pls & Nu & Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1 & _ & _ & _ & _ & Sw & Low & Sp & _) & _)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached YiW caller wb(set_locals ls(dec_clock caller))).
{ unfold YJ in Site;cbn in Site;destruct Site as(_ & <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(YgMq input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs
(Yn _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)
as(s & idx & w & buf & pins & directory & floor & Root & To & Eq & W & [KB _ _ Arr Al Hi _] & Group & Pin & Off & Catalog & Nib & NibFloor & SpongeFloor).
destruct(YlOD input ctxt s0 k s inc b first mid w pl rows n bo arr idx buf cell pins nib high directory floor
D Root To W KB Arr Al Hi Sw ltac:(rewrite Eq;exact Low)Nib NibC Off U0 P0 Build Frame Visit Entry Loop ltac:(lia)Group Pin Catalog NibFloor SpongeFloor)as(E & G).
split;[exact E|do 9 eexists;exact G].
Qed.
End QaUb.

Module QaUc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG Qayc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaKs QaRu QTb Qau9.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Example wd_prep_cut:
forallb(cut_entry Yaga Yasy YwL)(functions guestAst)=true /\
Ye0 Yaga Yasy YwL wb=true /\
Ye0 Yaga Yasy YwL YsH=false /\
YeS Yaga wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_scan_cut:
forallb(cut_entry Yaga scan_mark YwL)(functions guestAst)=true /\
Ye0 Yaga scan_mark YwL wb=true /\
Ye0 Yaga scan_mark YwL YgD=false /\
YeS Yaga wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaUc.

Module QaUd.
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
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qac.
Import QasG QQ QbX Qav0 Qew Qar Qbm QbW QaG Qa9 Qa4 Qc9.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e /\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yi evaluate.
Lemma YlOk {F}(z:state 64 F)outer bs pl rows n bo arr tx log builder:
Yo5 z ->YaV z bs pl rows n bo arr tx log builder ->eval z Yaof=Some outer ->
Y9R(set_var(strlit "outer")outer z) (strlit "outer")0.
Proof.
intros M(hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _ & (Items & _) & _)V.
destruct(Ybg z tx tx_rows fresh(Build_record_table 32 20 24 8)Rows ltac:(cbn;tauto))as(pre & r & post & Is & Row).
assert(Rdy:Yay z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct Row as((_ & Cell) & _).
destruct M as(tx0 & tab & T0 & (_ & Sl) & Zero).
rewrite Ts in T0;injection T0 as <-.
change(Yj z tx 32=Word(Yv r))in Cell;rewrite Cell in Sl;injection Sl as <-.
destruct Rdy as(_ & _ & _ & _ & _ & _ & _ & _ & Cases).
assert(Slot:Yaj z(Yv r)24(n2w 0)).
{ split;[|exact Zero]. destruct Cases as[(Lay & _)|(pos & next & (( (Lay & _) & _) & _))];
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dom & _) & _);exact Dom. }
assert(Out:outer=ValWord(Yv r)).
{ unfold Yaof in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as <-;reflexivity. }
subst outer;exists(Yv r),(n2w 0);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|vm_compute;exact(N.le_refl 0)].
Qed.

Lemma Ylle {F} (s t:state 64 F)g p q:
eval s g=Some(ValWord(n2w 0)) ->reached(While g p)s q t ->q=While g p.
Proof.
intros Zero Path. enough(q=While g p /\ t=s)by tauto.
induction Path as[|a v c u Path IH Step];[auto|].
destruct IH as[-> ->];inversion Step;subst;match goal with H:eval s g=Some(ValWord ?w) |- _ =>
first[constr_eq H Zero;fail 1| rewrite Zero in H;injection H as <-;contradiction]end.
Qed.
Lemma YjM8 {F}(s t:state 64 F):
Yo5 s ->reached YbX s YgD t ->False.
Proof.
intros(tx & tab & Ts & Slot & Count)Run;rewrite storage_tail_shape in Run.
destruct(Yajh _ _ _ _ _ _ _ Run)as[(E & _)|(v & Read & _ & Prep)];[discriminate E|].
change(eval s(YaHb "ts" 32)=Some v)in Read;rewrite(YbGD s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-.
rewrite prep_shape in Prep.
destruct(seq_head _ _ _ _ _ Prep)as[(E & _)|[At|(mid & AssignCap & Tail)]];[discriminate E|apply Ydig in At as(E & _);discriminate E|].
rewrite evaluate_eqn in AssignCap;cbn[Ya9q evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold Yccx in LoadedValue;cbn[eval]in LoadedValue;rewrite(Ybc _ _ _(n2w 24)O)in LoadedValue.
change(mem_load One(tab+n2w 24)%w(memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
destruct(seq_head _ _ _ _ _ Tail)as[(E & _)|[At|(last & Reset & Finish)]];[discriminate E|apply Ydig in At as(E & _);discriminate E|].
destruct(seq_head _ _ _ _ _ Finish)as[(E & _)|[At|(x & _ & End)]];[discriminate E| |apply from_return_only in End as(E & _);discriminate E].
assert(Zero:eval last outer_guard=Some(ValWord(n2w 0))).
{ rewrite evaluate_eqn in Reset;cbn[YaZh evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as <-|discriminate Reset].
cbn[outer_guard QaGU.YalA eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ylle _ _ _ _ _ Zero At)as Eq;discriminate Eq.
Qed.
End QaUd.

Module QaVL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG Qayc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qat4 QaKs QTb Qau9 QzP.
Import lemmas.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition wd_m(p:prog 64):bool:=match p with
| Seq(panLang.Call _ f[panLang.Load _(Op _[Var Global g;panLang.Const k]);_])_=>bool_decide(f=strlit "htab_union_into" /\ g=strlit "bs" /\ k=n2w 24)
| _=>false end.
Definition wd_sub f:=negb(bool_decide(f=strlit "merge_tx_into_block")) && negb(bool_decide(f=strlit "incorporate_tx_into_block")) && YbUA f.
Example wd_merge_cut:
forallb(cut_entry Yaga wd_m wd_sub)(functions guestAst)=true /\
Ye0 Yaga wd_m wd_sub wb=true /\
Ye0 Yaga wd_m wd_sub merge_program=false /\
forallb(YaE wd_m wd_sub)(functions guestAst)=true /\
excludes_site wd_m wd_sub YbG=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Import Qo2.
Example Yfiv:exists left right,merge_program=Seq left right /\excludes_site wd_m wd_sub left=true /\excludes_site wd_m wd_sub right=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;split;reflexivity]. Qed.
Theorem YhoQ {F}(inc st:state 64 F):
code inc=Yi ->reached Ybk inc merge_program st ->
exists b t,reached Ybk inc YbG b /\
Yl b=Yl inc /\evaluate(YbG,b)=(None,t) /\
Yl st=Yl t /\clock st<=clock t.
Proof.
intros Ci Path;destruct wd_merge_cut as(_ & _ & _ & Closed & No).
destruct(YTf _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)];[discriminate E|].
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=Yi)by exact Ci.
assert(Enter:reached Ybk inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached Ybk inc YbG b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
assert(Mark:wd_m merge_program=true)by reflexivity.
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
- rewrite E in Mark;discriminate Mark.
- pose proof(YaT _ _ Closed _ _ _ _ Cb No In3);congruence.
- exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|]]].
pose proof(none_code _ _ _ Cb Et)as Ct.
destruct(seq_head _ _ _ _ _ Later)as[(E & _)|[Next|(last & El & End)]].
+ rewrite E in Mark;discriminate Mark.
+ destruct(YTf _ _ _ _ _ Next)as[(E & _)|(p & ls' & rt' & (vals & _ & Look & _) & Edge)];[discriminate E|].
assert(Ep:p=merge_program).
{ unfold lookup_code in Look;rewrite Ct,merge_root_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _;reflexivity|discriminate Look]. }
assert(Ce:code(set_locals ls'(dec_clock t))=Yi)by exact Ct.
destruct Yfiv as(l & r & Eq & X & Y).
rewrite Ep in Edge;rewrite Eq in Edge at 1.
destruct(seq_head _ _ _ _ _ Edge)as[(_ & ->)|[Left|(m & Run & Right)]].
* split;[reflexivity|cbn[set_locals dec_clock set_clock clock];lia].
* pose proof(YaT _ _ Closed _ _ _ _ Ce X Left);congruence.
* pose proof(YaT _ _ Closed _ _ _ _(none_code _ _ _ Ce Run)Y Right);congruence.
+ pose proof(YaT _ _ Closed(panLang.Return(panLang.Const(n2w 0)))_ _ _(none_code _ _ _ Ct El)eq_refl End);congruence.
Qed.
End QaVL.

Module QdcU.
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
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qac.
Import QasG QQ QbX Qav0 Qew Qar Qbm QbW QaG Qa9 Qa4 Qc9.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e /\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yi evaluate.

Import QtA Qaz QgA Qbn Qb5 QaG Qck Qfy QYX.
 
Definition YeDy(bs:word 64):word 64:=n2w(w2n(YE bs)-64).
Theorem Yhqe {F}(s:state 64 F)bs pl rows n bo arr tx log builder:
YaV s bs pl rows n bo arr tx log builder ->
exists hp old fresh,Yhn s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)
bs tx(YeDy bs)old fresh /\ List.Forall2(YaP s tx)tx_rows fresh /\
(forall r,List.In r fresh ->Yay s hp r).
Proof.
intros(hp & old & fresh & Ptr & Al & Lim & _ & _ & Bs & Ts & Old & Tx & Nd & Group & Fit).
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx)in *.
assert(Key:owns(YE bs)64)by(left;right;right;right;left;left;left;split;reflexivity).
destruct(Fit _ _ Key)as(Lo & _ & Hi).
assert(End:w2n(YeDy bs)+128=w2n(YE bs)+64).
{ unfold YeDy;rewrite w2n_n2w,N.mod_small;[lia|change(w2n(YE bs)-64<2^64);pose proof(w2n_lt(YE bs))as Bound;change(w2n(YE bs)<2^64)in Bound;lia]. }
exists hp,old,fresh;split.
2:{ split;[exact Tx|intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_intror R))))]. }
unfold Yhn;split;[exact Ptr|];split;[exact Al|];split;[exact Lim|];split;[exact Bs|];split;[exact Ts|];split;[exact Old|].
split.
- intros spec In;destruct(Ybg s tx tx_rows fresh spec Tx In)as(pre & r & post & Is & Row).
exists r;split;[rewrite Is;apply List.in_or_app;right;left;reflexivity|exact Row].
- split;[intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_introl R))))|].
split;[exact(Y2c s hp owns _ Group)|];split;[exact Nd|];split.
+ intros q In b len c k(-> & ->)Seg;unfold Yc5;rewrite End.
replace(w2n(YE bs)+64-w2n(YE bs))with 64 by lia.
exact(proj2(proj1 Group q In)_ _ _ _ Key Seg).
+ split;[exact Fit|];split;[exact Lo|];split;[lia|];split;[lia|].
split;[left;left|right];split;reflexivity.
Qed.
End QdcU.

Module QdRy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import QKU Qat4.
Definition YdJw(p:prog 64):bool:=match p with
|Dec k _(panLang.Load One(Op _[Var Local j;_]))_=>bool_decide(k=strlit "cap" /\j=strlit "outer")
|_=>false end.
Example outer_cap_closed:forallb(YaE YdJw Ybhi)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Selected.
Variable site:prog 64.
Hypothesis selected:YdJw site=true.
Lemma YlLs {F}(s dest:state 64 F)p q:reached(Seq p q)s site dest ->
code s=Yi ->excludes_site YdJw Ybhi p=true ->exists t,reached(Seq p q)s q t /\reached q t site dest.
Proof.
intros R C Closed;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[exfalso;pose proof selected as Mark;rewrite <-Bad in Mark;discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ outer_cap_closed _ _ _ _ C Closed Rest)as Bad;rewrite selected in Bad;discriminate Bad.
- exists t;split;[eapply reached_child;[apply reached_root|exact E]|exact Rest].
Qed.
Lemma YhoO {F}(s dest:state 64 F)name sh e q:reached(Dec name sh e q)s site dest -> YdJw(Dec name sh e q)=false ->
exists v,eval s e=Some v /\reached q(set_var name v s)site dest.
Proof.
intros R No;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[exfalso;pose proof selected as Mark;rewrite <-Bad,No in Mark;discriminate Mark|].
inversion E;subst;eauto.
Qed.
Theorem YlLr {F}(s dest:state 64 F):
code s=Yi ->(forall st,reached body s YQN st ->Yo5 st) ->
site=merge_stage ->reached body s site dest ->forall cap,eval dest(panLang.Load One(Op asm.Add[Var Local(strlit "outer");panLang.Const(n2w 24)]))=Some cap ->cap=ValWord(n2w 0).
Proof.
intros C Zero Same R;assert(Start:reached body s body s)by(apply reached_root).
do 5(let middle:=fresh "middle" in destruct(YlLs _ _ _ _ R(YN _ _ C _ _ Start)eq_refl)as(middle & To & Rest);
pose proof(Yn _ _ _ _ _ _ Start To)as Next;clear R To Start;rename Next into Start,Rest into R).
destruct(Zero _ Start)as(ts & tab & Ts & Slot & Count).
destruct(YhoO _ _ _ _ _ _ R eq_refl)as(v & Read & A).
lazymatch type of Start with reached _ _ _ ?st=>change(eval st(YaHb "ts" 32)=Some v)in Read end.
rewrite(YbGD _ "ts" ts 32 tab Ts Slot)in Read;injection Read as <-.
destruct(YhoO _ _ _ _ _ _ A eq_refl)as(b & _ & B).
intros cap LoadedValue.
rewrite Same in B.
destruct(Ya5 _ _ _ _ B)as[(_ & <-)|(piece & u & E & Into)].
2:{ exfalso;pose proof(reached_child _ _ _ _ _ _(reached_root _ _)E)as Visit.
assert(Cu:code u=Yi)by(eapply YN;[|exact Visit];exact(YN _ _ C _ _ Start)).
inversion E;subst;lazymatch type of Into with reached ?p _ _ _=>pose proof(YaT _ _ outer_cap_closed p _ _ _ Cu eq_refl Into)as Bad;discriminate Bad end. }
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with Ya ?st _ _=>change(mem_load One(tab+(n2w 24+n2w 0))%w(memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
reflexivity.
Qed.
End Selected.
Theorem YlLt {F}(s:state 64 F):
code s=Yi ->(forall st,reached body s YQN st ->Yo5 st) ->outer_entries s 0.
Proof.
intros C Zero u v R Read;exists(n2w 0);split;[exact(YlLr merge_stage eq_refl s u C Zero eq_refl R v Read)|reflexivity].
Qed.
End QdRy.

Module QdcV.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtA Qbng Qbdl Qa4b QajG Qay3.
Import QapD Qapc Q0O QUh QtH Qs5 Qfo QbD Qasw QaoN QFe.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qac4 Qa4c QlE QnD QbH.

Import QbjF.

Import Qatu QKU Qb0i QZ Qbpa.
Theorem YdeE {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec ow:
mapped initial ->reached QG.entry_call initial(YAH off)s ->
List.In bspec(block_rows++[YaC]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
Yhn s hp owns bs ts arr old others ->(Yj s ts 32=panSem.Word ow /\Yj s ow 24=panSem.Word(n2w 0)) ->
evaluate(YAH off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\Yhn t h owns bs ts arr old' others /\(Yj t ts 32=panSem.Word ow /\Yj t ow 24=panSem.Word(n2w 0)).
Proof.
intros M At Ib Ob It Ot Wd Off T(Co & Zero)Run.
destruct(YcDS initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).

set(peers:=pre++post++others).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:Yv qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++Ydt dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(YagW s t hp owns bs ts arr old others peers ts 72 32 T OT ltac:(lia)Keep);exact Co|].
pose proof(Yc7h s hp qt(proj1(proj1 Grp qt(List.in_or_app _ _ _(or_intror Iqt)))))as(_ & Bound).
rewrite <-Aqt in Zero|-*;unfold Yj in Zero|-*.
erewrite Keep;[exact Zero|right;exists qt;split;[unfold peers;rewrite !List.in_app_iff;tauto|exact(header_segment qt)]|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import QdRy Qat4 Qbi Qax.
Theorem YhoS {F}(initial x:state 64 F)hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial merge_program x ->Yhn x hp owns bs ts arr old others ->
Yo5 x ->outer_entries x 0.
Proof.
intros M A0 T0(ts' & ow & Ts' & (Dom & Ptr) & Zero).
pose proof T0 as(_ & _ & _ & _ & Ts & _);rewrite Ts in Ts';injection Ts' as <-.
assert(F0:Yj x ts 32=panSem.Word ow /\Yj x ow 24=panSem.Word(n2w 0))by auto.
apply YlLt;[exact(YN _ _(proj1 M)_ _ A0)|].
intros dest D0.
destruct(Yc3P _ _ _ _ D0(YN _ _(proj1 M)_ _ A0)eq_refl)as(u1 & R1 & To1 & D1).
assert(V1:reached QG.entry_call initial(YAH 24)x)by(eapply reached_child;[exact A0|apply seq_left_run]).
destruct(YdeE initial _ _ _ owns bs ts arr _ others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)ow
M V1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1 & o1 & L1 & T1 & F1).
pose proof(Yn _ _ _ _ _ _ A0 To1)as A1.
destruct(Yc3P _ _ _ _ D1(YN _ _(proj1 M)_ _ A1)eq_refl)as(u2 & R2 & To2 & D2).
assert(V2:reached QG.entry_call initial(YAH 8)u1)by(eapply reached_child;[exact A1|apply seq_left_run]).
destruct(YdeE initial _ _ _ owns bs ts arr _ others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)ow
M V2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2 & o2 & L2 & T2 & F2).
pose proof(Yn _ _ _ _ _ _ A1 To2)as A2.
destruct(Yc3P _ _ _ _ D2(YN _ _(proj1 M)_ _ A2)eq_refl)as(u3 & R3 & To3 & D3).
assert(V3:reached QG.entry_call initial(YAH 40)u2)by(eapply reached_child;[exact A2|apply seq_left_run]).
destruct(YdeE initial _ _ _ owns bs ts arr _ others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)ow
M V3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3 & o3 & L3 & T3 & F3).
pose proof(Yn _ _ _ _ _ _ A2 To3)as A3.
destruct(Yc3P _ _ _ _ D3(YN _ _(proj1 M)_ _ A3)eq_refl)as(u4 & R4 & To4 & D4).
assert(V4:reached QG.entry_call initial(YAH 16)u3)by(eapply reached_child;[exact A3|apply seq_left_run]).
destruct(YdeE initial _ _ _ owns bs ts arr _ others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)ow
M V4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4 & o4 & L4 & T4 & F4).
pose proof(Yn _ _ _ _ _ _ A3 To4)as A4.
destruct(Yc3P _ _ _ _ D4(YN _ _(proj1 M)_ _ A4)eq_refl)as(u5 & R5 & To5 & D5).
assert(V5:reached QG.entry_call initial(YAH 48)u4)by(eapply reached_child;[exact A4|apply seq_left_run]).
destruct(YdeE initial _ _ _ owns bs ts arr _ others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)ow
M V5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5 & o5 & L5 & T5 & F5).
pose proof(Yn _ _ _ _ _ _ A4 To5)as A5.
destruct(Ya5 _ _ _ _ D5)as[(_ & <-)|(p & u & E & Rest)].
- exists ts,ow;split;[exact(proj1(proj2(proj2(proj2(proj2 T5)))))|].
split;[split;[rewrite(YbN _ _ _ _(Yn _ _ _ _ _ _ To1(Yn _ _ _ _ _ _ To2(Yn _ _ _ _ _ _ To3(Yn _ _ _ _ _ _ To4 To5)))));exact Dom|exact(proj1 F5)]|exact(proj2 F5)].
- inversion E;subst;pose proof(YaT _ _(proj1 storage_decl_checks)_ _ _ _(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ A5 E)) (proj2 storage_decl_checks)Rest)as Bad;discriminate Bad.
Qed.
End QdcV.

Module QaYk.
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
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qac.
Import QasG QQ QbX Qav0 Qew Qar Qbm QbW QaG Qa9 Qa4 Qc9.

Local Opaque Yi evaluate.

Import QtA Qaz QgA Qbn Qb5 QaG Qck Qfy QYX.
Import QdcU QdcV Qat4 QbVe QG Qdx Qab.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:
mapped initial ->reached QG.entry_call initial merge_program x ->
YaV x bs pl rows n bo arr tx log builder ->Yo5 x ->
YbV x merge_program 812197114648575819775.
Proof.
intros M A Tables Empty.
destruct(Yhqe x bs pl rows n bo arr tx log builder Tables)as(hp & old & fresh & Top & _).
pose proof(YhoS initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YfP7 initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QaYk.

Module QdcW.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QU QY Qvy Qdf Qbv Qac QaP Qav QaW QazD Qbs QcE QKy QaM Qc0 QaB QaZ Qq8 QaD QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR Qj8 QauB ProtectedGlobal Qah QqC Qa4e QaPb QaQ6 QaOD Qay QaH Qab QbB.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Open Scope N_scope.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q1c Qs5 QCp QaMM QT9.
Theorem YlLv {F}(s:state 64 F)bo arr idx w addr:
mapped s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "addr")addr ->
Qdx.YbV s(Yh guestFn_destroy_storage)8000000000000.
Proof.
intros M W A.
destruct(YbSF _ _ _ _ _ W)as(tx & tab & Ts & (_ & Slot) & Root).
apply(YcME s 0 M);[|vm_compute;reflexivity].
exists tx,tab,addr;exact(conj Ts(conj Slot(conj A(or_introl Root)))).
Qed.
End QdcW.

Module Qcd2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QdcW QasG Qlk QnK Qwy Qax Qaf Qaa Qcr Qdx.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Definition YhoM f:=in_list YciW f &&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
Example wd_closed:forallb(YaE YkC YhoM)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_no {F} p(s t:state 64 F):code s=Yi ->excludes_site YkC YhoM p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaT _ _ wd_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Theorem YhoP {F}(s e:state 64 F)bo arr idx w addr val:
mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
reached commit s clear_storage e ->
Qdx.YbV e clear_storage 8000000000000.
Proof.
intros M S Lo Hi A V Run.
destruct(YcLN _ _(proj1 M)Run)as(key & Key).
refine(YlLv e bo arr idx w key(path_mapped _ _ _ _ M Run)_ Key).
destruct(seq_head _ _ _ _ _ Run)as[(Bad & _)|[Lft|(u & Write & Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
pose proof(YdWu s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YP _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _ =>
destruct(step_call key0 sh0 f0 xs0 tail0 u YkC clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)
as[(body & ls & rt & Ent & At)|(pc & ls & sh & v & mid & (vs & Args & L & _) & Call & _ & _ & Tail)]end.
{ pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yh guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Y9B bo arr idx w u b Mem G D B U)).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad & _)|[Test|(z & E & Done)]];[discriminate Bad| |avoid_wd(proj1(YP _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad & _)|(q & x & Edge & Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YTf _ _ _ _ _ Later)as[(Bad & _)|(body & ls1 & rt & Ent & At)];[discriminate Bad|].
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq;change(body=Yh guestFn_destroy_account)in Eq;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad & _)|[First|(z & E & Done)]];[discriminate Bad| |avoid_wd(proj1(YP _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YTf _ _ _ _ _ First)as[(Bad & _)|(bb & ls2 & rt2 & Ent2 & At2)];[discriminate Bad|].
destruct(YaGE(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> & _).
destruct(YaGF(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_ & ->).
exact Up.
Qed.
End Qcd2.

Module QdRz.
Import Qc5 QbC6 Qas QbM.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Import QYL.
Import Qbsq Qbsr.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP Qcd2 QnK Qlk QSn Q5k Q1c Qbo QPl Qao Qwy Qax Qcr Qaa Qdx QaU.
Local Abbreviation getter:=(Yh guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:=
(forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
forall x,reached credit_body s writer_commit x ->
exists en loaded value hp next,
reached credit_body s getter en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya x(strlit "addr")addr /\Ya x(strlit "a")hp /\fresh_output loaded x hp next /\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in Yxn credit_body.
Example wd_paths:
forallb(Yxh[strlit "modify_state_commit"]YkC(no_destroy wd_reach))(functions guestAst)=true /\
excludes_site YkC(no_destroy wd_reach)credit_body=true /\
forallb(YaE other_commit(in_list wd_reach))(functions guestAst)=true /\
excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
wd_writer_ready s ca ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out
(Yn _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run(N.le_0_l _)). }
destruct wd_paths as(Cl & Cr & Sites & Root).
refine(cheap_through[strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qcr.entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaT _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QMg.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp /\aligned 3 hp /\w2n hp<=w2n Yy).
{ intros g z val V E Arg Get.
destruct(proj1(Read g z val V E Arg Get))as(ptr & aa & dd & ee & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Ready Pos x Ac)as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh & Frame).
set(u:=set_locals ls0(dec_clock x))in *.
assert(A:Ya u(strlit "addr")ca /\Ya u(strlit "a")hp).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(YN _ _(proj1 M)_ _ Ac),wd_call in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(Yah8 z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
apply(N.le_trans j 8000000000000);[|apply N.le_add_r].
exact(YhoP u e bo arr idx w ca hp(path_mapped _ _ _ _ M At)
(YzK x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdRz.

Module QaXn.
Import QZj QaFJ Qv1 QdM QNS.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qi7 QhC Q2R Qau2 QzY QJu QawR QazK QvN QJ3 QeD QAs Qb9 QYe QDP QeH Qas QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qsk Qn5 Qab Qai QJ Qcn Qac Qag QauM Q0T Qof Qiv Qsh Qnu Qaa QN Qaq QdY QG Qaz.
Import QaHb Qig Qah Qba Qlj Qdj Qcs QiO QhV Qnz Qbk QaU Qaf.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QJ QJp QJY Qd7 Qc5 Q50 Qwy QQU Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaM QanS QQ Qat Qab Qfb Qac Qaf QJ Qbs Qaa Qad Qbo Qam Qav QbU Qae.
Import QN.

Import QPl QaP.
Import QU QZ QdS QSn QMg QaQn QawJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import QfI QnK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Definition account_reach:=Eval vm_compute in Yxn commit++(strlit "modify_state_commit"::Yxn(Yh guestFn_create_ether)).
Local Example commit_point_table:forallb(Qax.YaE writer_point(in_list account_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_tail:writer_tail(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & _ & In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1 & s1 & E & Later)];[apply changed_copy_refl|exfalso].
pose proof(Qax.YaT _ _ commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _ |-_=>exact(Qcr.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
Qed.
Lemma store_tail off W e T:off+W<=56 ->(forall F(s:state 64 F)w,amount_shaped s ->eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->
writer_tail T ->writer_tail(Seq(Store(field off)e)T).
Proof.
intros Fit Width Tail F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & Run & In)].
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
- pose proof(changed_store s m hp off e W Fit Room Ptr(fun w=>Width F s w Shape)Run)as C.
refine(changed_copy_trans hp s m u C(Tail F m u hp(YP _ _ _ _ Run M)_ Room _ In)).
+ unfold Ya;rewrite(copy_pointer _ _ _ C);exact Ptr.
+ destruct Shape as(A & B & D);split;[|split];intros v V;[rewrite(copy_amount _ _ _ C)in V;exact(A v V)|rewrite(copy_hash _ _ _ C)in V;exact(B v V)|rewrite(copy_names _ _ _ C)in V;exact(D v V)].
Qed.
Lemma flat_width(v:panSem.v 64)sh:shape_of v=sh ->sh=One \/sh=Comb[One;One;One;One] ->8*N.of_nat(length(flatten v))<=match sh with One=>8|_=>32 end.
Proof.
intros E K;assert(L:N.of_nat(length(flatten v))=size_of_shape sh).
{ rewrite<-LENGTH_length,<-E;apply length_flatten_eq_size_of_shape;rewrite E;destruct K as[->| ->];reflexivity. }
rewrite L;destruct K as[->| ->];vm_compute;discriminate.
Qed.
Lemma balance_tail:writer_tail(Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish)).
Proof.
refine(store_tail 8 32 _ _ ltac:(lia)_ finish_tail);intros F s w(A & _)E.
exact(flat_width w _(A w E)(or_intror eq_refl)).
Qed.
Lemma nonce_tail:writer_tail(Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish)).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_ finish_tail);intros F s w _ E.
cbn[eval extra.OPT_MMAP]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end;try(injection E as <-;cbn;lia).
Qed.
Lemma hash_tail:writer_tail(Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish)).
Proof.
refine(store_tail 48 8 _ _ ltac:(lia)_ finish_tail);intros F s w(_ & A & _)E.
exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma cleared_tail:writer_tail(Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish))).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_(store_tail 48 8 _ _ ltac:(lia)_ finish_tail)).
- intros F s w _ E;cbn[eval]in E;injection E as <-;cbn;lia.
- intros F s w(_ & _ & A)E;exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma nb_store {F}(s t:state 64 F)hp v:w2n hp+56<=2952790016 ->Ya s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
evaluate(Store(field 8)(Var Local(strlit "nb")),s)=(None,t) ->changed_copy hp s t.
Proof.
intros Room Ptr Nb Sh Run;refine(changed_store s t hp 8 _ 32 ltac:(lia)Room Ptr _ Run).
intros w E;change(FLOOKUP(locals s)(strlit "nb")=Some w)in E;rewrite Nb in E;injection E as <-;exact(flat_width v _ Sh(or_intror eq_refl)).
Qed.
Lemma create_tail:writer_tail(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b & ls & rt & En & In)|(b & ls & rt & v & m & En & Run & Sh & _ & In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qax.Yeh _ _ commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(Qax.YaT _ _ commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs & _ & L & _);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(@YsA F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in *.
assert(Mx:mapped x)by exact(YP _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2 & Run2 & I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E]. }
assert(Px:Ya x(strlit "a")hp)by(unfold Ya;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(finish_tail F m2 u hp(YP _ _ _ _ Run2 Mx)_ Room _ I2)).
+ unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
+ destruct Shape as(A1 & B1 & D1);split;[|split];intros w V;[rewrite(copy_amount _ _ _ C3)in V;exact(A1 w V)|rewrite(copy_hash _ _ _ C3)in V;exact(B1 w V)|rewrite(copy_names _ _ _ C3)in V;exact(D1 w V)].
Qed.
 
Definition nonce_rest:prog 64:=Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish).
Example nonce_through:forallb(Yxh[strlit "modify_state_commit"]YkC(no_destroy account_reach))(functions guestAst)=true /\
Qax.excludes_site YkC(no_destroy account_reach)(writer_body nonce_rest)=true /\
forallb(Qax.YaE other_commit(in_list account_reach))(functions guestAst)=true /\
Qax.excludes_site other_commit(in_list account_reach)(writer_body nonce_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition nonce_pinned_destroys cacheTag:=indexed_writer_destroys cacheTag nonce_rest account_reach(fun _=>false)nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through))).
Example nonce_body:Yh guestFn_increment_nonce=writer_body nonce_rest.
Proof. reflexivity. Qed.








Definition create_rest:prog 64:=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish)).
Example create_through:forallb(Yxh[strlit "modify_state_commit"]YkC(no_destroy account_reach))(functions guestAst)=true /\
Qax.excludes_site YkC(no_destroy account_reach)(writer_body create_rest)=true /\
forallb(Qax.YaE other_commit(in_list account_reach))(functions guestAst)=true /\
Qax.excludes_site other_commit(in_list account_reach)(writer_body create_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example create_body:Yh guestFn_create_ether=writer_body create_rest.
Proof. reflexivity. Qed.
Definition code_rest:prog 64:=Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish).
Example code_through:forallb(Yxh[strlit "modify_state_commit"]YkC(no_destroy account_reach))(functions guestAst)=true /\
Qax.excludes_site YkC(no_destroy account_reach)(writer_body code_rest)=true /\
forallb(Qax.YaE other_commit(in_list account_reach))(functions guestAst)=true /\
Qax.excludes_site other_commit(in_list account_reach)(writer_body code_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Definition cleared_rest:prog 64:=Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish)).
Example cleared_through:forallb(Yxh[strlit "modify_state_commit"]YkC(no_destroy account_reach))(functions guestAst)=true /\
Qax.excludes_site YkC(no_destroy account_reach)(writer_body cleared_rest)=true /\
forallb(Qax.YaE other_commit(in_list account_reach))(functions guestAst)=true /\
Qax.excludes_site other_commit(in_list account_reach)(writer_body cleared_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaXn.

Module QdcX.
Import QZj QaFJ Qv1 QdM QNS.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qi7 QhC Q2R Qau2 QzY QJu QawR QazK QvN QJ3 QeD QAs Qb9 QYe QDP QeH Qas QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qsk Qn5 Qab Qai QJ Qcn Qac Qag QauM Q0T Qof Qiv Qsh Qnu Qaa QN Qaq QdY QG Qaz.
Import QaHb Qig Qah Qba Qlj Qdj Qcs QiO QhV Qnz Qbk QaU Qaf.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QJ QJp QJY Qd7 Qc5 Q50 Qwy QQU Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaM QanS QQ Qat Qab Qfb Qac Qaf QJ Qbs Qaa Qad Qbo Qam Qav QbU Qae.
Import QN.

Import QPl QaP.
Import QU QZ QdS QSn QMg QaQn QawJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import QfI QnK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaXn.
 
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation copy:=(Y7w(strlit "a")).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YfkH(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->
reached T s writer_commit u ->changed_copy hp s u.


Lemma YiLE:YfkH(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & _ & In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1 & s1 & E & Later)];[apply changed_copy_refl|exfalso].
pose proof(Qax.YaT _ _ QaXn.commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _ |-_=>exact(Qcr.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
Qed.
Lemma Yidw:YfkH(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b & ls & rt & En & In)|(b & ls & rt & v & m & En & Run & Sh & _ & In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qax.Yeh _ _ QaXn.commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(Qax.YaT _ _ QaXn.commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs & _ & L & _);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(@YsA F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in *.
assert(Mx:mapped x)by exact(YP _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2 & Run2 & I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E]. }
assert(Px:Ya x(strlit "a")hp)by(unfold Ya;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(YiLE F m2 u hp(YP _ _ _ _ Run2 Mx)_ Room I2)).
unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:YfkH T.
Local Abbreviation body:=(writer_body T).
Theorem YlS2 {F}(s w:state 64 F)addr:
mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
reached body s writer_commit w ->
exists en loaded value hp next,
reached body s getter en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya w(strlit "addr")addr /\Ya w(strlit "a")hp /\fresh_output loaded w hp next /\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter /\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs & Args & Lookup & _);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
destruct(QbL.YdY _ _ _ _ _ _ _ _(proj1 QnK.writer_callees)Lookup)as(x & E & Name & ->).
injection E as <-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b & ls & rt & En & In)|(b & ls & rt & value & loaded & En & ReadRun & Shape & Ret & AtCopy)].
{ destruct(Arg _ _ _ En)as(-> & _);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> & AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp & Heap & Align & Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var(strlit "a")value(set_locals(locals s)loaded)))
by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var(strlit "a")value(set_locals(locals s)loaded))in *.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied & Copy & Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(Yagt before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr & Fit & NamesCopy & Frame & HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yy)with 2952790016 in Limit;lia).
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybl(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:Ya w(strlit "a")hp)by(unfold Ya;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(Yaa hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+ exact OldPtr.
+ change(Yo w(Yaa hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+ exact High.
- constructor.
+ exact OldPtr.
+ change(Yo w(Yaa hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+ change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
 
Definition YfI1 {F}:=@YlS2 create_rest Yidw F.
End QdcX.

Module Qcd3.
Import Qc5 QbC6 Qas QbM.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Import QYL.
Import Qbsq Qbsr.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP Qcd2 QnK Qlk QSn Q5k Q1c Qbo QPl Qao Qwy Qax Qcr Qaa Qdx QaU.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QdRz QdcX.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(YfI1 s x ca M Akey Pos R).
Qed.
End Qcd3.

Module QcnN.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QYL.
Import Qbsq Qbsr.
Import Qcd3 Qlk QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygh rows(n2w j)44) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs & Args & L & Tick).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybc s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
lazymatch goal with |- cheap_destroys _ ?e=>set(en:=e)in * end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yyz;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QcnN.

Module QbVh.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QYL.
Import Qbsq Qbsr.
Import Qcd3 Qlk QJ.
Import QcnN Qa3 Qnf Qd9 Qbe Qcr.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,
QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Run))as At.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))as C.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad & _)|(raw & V & B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yud s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad & _)|(amt & _ & B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YM0 _ _=>set(b:=YM0)in * end.
destruct(Qd9.Ynb _ _ _ _ _ _ _ _ B2)as[(Bad & _)|(pc & ls & rt & val & mid & (vs & Args & Look & _) & Get & _ & Tail)];[discriminate Bad|].
assert(Cb:code b=Yi)by exact C.
rewrite Cb in Look;pose proof(YbP 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(Qd9.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Left|(last & _ & Right)]];[discriminate Bad| |pose proof(Qcr.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qd9.YGB _ _ _ _ _ _ Left)as(_ & ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with |- withdrawal_complete_tables_layout ?g _ _ _ _ =>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbVh.

Module QcnO.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QYL.
Import Qbsq Qbsr.
Import Qcd3 Qlk QJ.
Import QcnN Qa3 Qnf Qd9 Qbe Qcr.
Import QbVh Q0W QbBs.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yaq out(While withdrawal_guard withdrawal_iteration)x /\
withdrawal_complete_tables_layout x bo arr idx w /\Ya x(strlit "wd")rows /\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site & W & Rows & Nw & j & Iw & Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yasq s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(YcXo _ _ _ I _ _ Base Step Run)as[(Bad & _)|(s & flag & (Site & W & Rows & Nw & j & Iw & Bound) & G & Nz & Tick & Lex)];[discriminate Bad|].
pose proof(Yasq s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QcnO.

Module QaYl.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.


Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QaKs QcnO QbVh Qa3 Qnf Qd9 Qcr Qg6 QaGZ.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YiW u ->reached YiW u wb s ->
Yl s=Yl u ->Ya s(strlit "pl")pl ->YbO u bo arr pl rows n bs cell ->YcB u bs ->
lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YTw YalM YiW start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0 & out & _ & Out & _ & CallSite).
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyQ u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Csx:code s=Yi)by exact(YN _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(Qd9.lreach_seq _ _ _ _ _ Way)as[(E & _)|[In|(mid & New & Rest)]];[discriminate E|apply Qd9.YGB in In as(Bad & _);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(YaVD start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(YtK start s mid 0 M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yhv _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At,Rest.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Rest)as[(E & _)|(cnt & ReadN & Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E & _)|(ptr & ReadP & Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yav;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as -> end.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E & _)|(i & Zv & Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as <-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in * end.
destruct(Qd9.lreach_seq _ _ _ _ _ Rest3)as[(E & _)|[In|(last & _ & Later)]];[discriminate E| |pose proof(Qcr.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YzK mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yav;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yav;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(YbBc input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:Yaj8 b w).
{ apply(YmT mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(YdDZ s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(YmT u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)In).
Qed.
End QaYl.

Module QaXo.
Import QaO3.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qa3 QJ Qat QaU9 QaWF.


Import Qch Qax QPx QaKs QaGZ.
Local Abbreviation enc:=(Yh guestFn_process_withdrawals).
Local Abbreviation bl:=(Yh guestFn_create_ether).
Definition Yd4U(p:prog 64):bool:=match p with
| DecCall a _ f[Var Local k] (Seq(panLang.Call _ g _) (DecCall j _ h _ _))=>bool_decide(a=strlit "a" /\ f=strlit "get_account" /\ k=strlit "addr" /\ g=strlit "acct_copy" /\ j=strlit "nb" /\ h=strlit "u256_add")
| _=>false end.
Definition Yd4T(f:funname):=bool_decide(f=strlit "create_ether").
Definition YdeB(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Yd4T f|_=>false end.
Definition Yd4S f:=YbUA f.
Example wc_checks:
forallb(YqF Yd4U Yd4T)(functions guestAst)=true /\
forallb(YaE(YhI Yd4U(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI Yd4U(fun _=>false))(fun _=>true)enc=true /\
forallb(YaE YdeB Yd4S)(functions guestAst)=true /\
forallb(YaE(fun _=>false)Yd4S)(functions guestAst)=true /\
excludes_site(fun _=>false)Yd4S enc=true /\
List.filter YdeB(Qcr.subs enc)=[withdraw_credit_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfiu {F}(s t:state 64 F):
code s=Yi ->reached enc s bl t ->
exists u ls rt,lreach enc s withdraw_credit_call u /\
QJ.entry_call u(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]bl ls rt /\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct wc_checks as(D & P & Top & T & Fm & H & Only).
destruct(Ygb Yd4U(fun _=>false)Yd4T D P enc s t bl C Top eq_refl At eq_refl)
as(p & u & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
unfold Yd4T in N;apply bool_decide_spec in N;subst f.
assert(Mk:YdeB p=true)by(destruct p;try contradiction;destruct Here as(-> & _);reflexivity).
pose proof(YOv YdeB Yd4S enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter YdeB(Qcr.subs enc)))by(apply List.filter_In;split;[exact(Qcr.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_ & <-).
exists u,ls,rt;auto.
Qed.
End QaXo.

Module QaXp.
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
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU QPT.
Import QuR Q5k Qlk QJ QQ QN QT Qaa Qdx.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition wd_clear:=[(strlit "destroy_storage",YbfA)].
Definition wd_cost P(p:prog 64):option N:=option_map Qnj.rc(Qqg.cost(Qnj.known(Yeg P)sharp_rows)Yii 40 p[]).


Definition wd_credit_price:N:=186512071819953123387.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:
List.Forall(Ycg root start)P ->wd_cost P p=Some n -> Ycj root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qqg.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as <-|discriminate Q].
exact(Qqg.YakQ root start YvG Yii YQH YaKW sharp_rows _ 40 _ o(Y0n F) (YRn _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):
mapped s ->cheap_destroys credit_body s ->YbV s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(Ycg credit_body s)wd_clear).
{ constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as <- <- <-.
intros u r t k At _;exact(D u At r t k). }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QaXp.

Module QaXq.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D Qa3 Qa0A.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.


Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QaTs Qbmk Qk1 QaKs QcPT Qayc QJS QaRu Qaa QKm Qec QbJ Qcg QiW QbX QrZ QaSa Qao QhO QDf QKU Qaud QLU.
Local Opaque evaluate.
Import Qb7 QQ Qab.
Theorem YcdJ input ctxt s0 k high u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->Ygd start(high+1) ->
reached QG.entry_call start wb u ->high+1<=clock u ->
exists bo arr pl rows n bs cell,Ya u(strlit "pl")pl /\YbO u bo arr pl rows n bs cell /\YcB u bs.
Proof.
intros D start U0 P0 Seeds Txs At Cut.
destruct withdraw_once as(Once & Lex & Mark & Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(Ya2r start u _ _ _ Once Lex Mark C At)as(bb & caller & args & ls & rt & Rb & R & Site & Enter & ->).
rewrite Shape in R,Site.
change(high+1<=clock caller-1)in Cut.
destruct(YcoW bb(strlit "process_withdrawals")YiW caller args eq_refl R Site)as(z1 & v1 & h & t0 & E1 & V & E2 & E3 & Lh & Lt & R1).
pose proof(YaH _ _ _ _(Yac _ _ _ _ R1))as T5.
destruct(YcTi input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo & arr & pl & rows & n & bs & cell & nib & Pl & Bs & Cat & Ch & Done).
destruct(YbgA input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiW caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs & Ms & Pls & Nu & Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.

pose proof(proj1(proj2(proj2(proj1(proj1 Cs)))))as Link.
exists bo,arr,pl,rows,n,bs,cell.
split;[|split;[exact(YyQ caller(set_locals ls(dec_clock caller))bo arr pl rows n bs cell Ms eq_refl Cu)|exact(YmT caller(set_locals ls(dec_clock caller))bs eq_refl Link)]].
unfold YJ in Site;cbn in Site;destruct Site as(_ & <-).
destruct Enter as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pls;rewrite Pls in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
Qed.
End QaXq.

Module QaYm.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qlk Qax Qc5 QhM QkJ.
Definition Ydjl(f:mlstring):bool:=negb(named(List.map strlit["clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"destroy_account";"destroy_storage";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"increment_nonce";"modify_state_commit";"move_ether";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_selfdestruct";"op_staticcall";"process_create_message";"process_message";"process_message_call";"run_frames";"set_account_balance";"set_code";"set_delegation";"start_child"])f).
Import Qa1 Q5k Q1c.
Definition YfeC:=[strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals"].
Example top_paths:forallb(Yxh YfeC YkC Ydjl)(functions guestAst)=true /\
excludes_site YkC Ydjl QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition Yjgy(start e:S):=exists h,reached QG.entry_call start YU h /\reached YU h clear_storage e.
Definition outside_price(start:S)p(s:S):=forall e,reached p s clear_storage e ->
Yjgy start e \/Qdx.YbV e YXi YbfA.
Definition outside_body(start:S)p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Definition YboU(start:S):=outside_price start QG.entry_call start.
Theorem YjY0 start:mapped start ->
outside_body start(Yh guestFn_process_transaction) ->
outside_body start(Yh guestFn_process_unchecked_system_transaction) ->
(forall s,reached QG.entry_call start wb s ->cheap_destroys wb s) ->
YboU start.
Proof.
intros M Tx Sys Wd e Path.
destruct(Yw1 YfeC YkC Ydjl(proj1 top_paths)_ _ _ _(proj1 M) (proj2 top_paths)Path ltac:(vm_compute;reflexivity))
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(Qc5.YbQ _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold YfeC,named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- pose proof(Qaud.Y1v x _ args b ls rt(Yh guestFn_process_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Tx _ Body e Inside).
- pose proof(Qaud.Y1v x _ args b ls rt(Yh guestFn_process_unchecked_system_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Sys _ Body e Inside).
- pose proof(Qaud.Y1v x _ args b ls rt(Yh guestFn_process_withdrawals)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
right;exact(Wd _ Body e Inside).
Qed.
End QaYm.

Module Qa6e.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qlk Qax Qc5 QhM QkJ.
Definition Yfix:=[strlit "create_ether"].
Definition Yfiw(f:mlstring):bool:=named(List.map strlit["_decode_step";"_decode_witness_node";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"_rlp_validate_items_body";"add_balance_change";"add_code_change";"add_nonce_change";"add_storage_write";"alloc";"bal_ensure_account";"bal_list_remove_idx";"bal_remove_change";"bswap64";"compact_to_nibbles";"create_ether";"decode_account_from_leaf";"decode_witness_to_mpt";"get_code";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"htab_union_into";"idx_start_account";"idx_start_storage";"incorporate_tx_into_block";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"lst_new";"lst_push";"lst_upsert_idx";"memcpy";"memeq";"memzero";"merge_tx_into_block";"mpt_fail";"mul64x64";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"nodedb_lookup";"process_withdrawals";"record_pre_state_read";"remove_storage_write";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"st_le32";"st_le64";"state_fresh_tx";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_eq";"u256_from_be";"u256_mul";"update_builder_from_tx";"ws_account_leaf";"ws_get_account_optional";"ws_get_code";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"])f.
Example wd_paths:forallb(Yxh Yfix YkC Yfiw)(functions guestAst)=true /\
excludes_site YkC Yfiw wb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YlNC:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->
cheap_destroys wb sys).
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k((D & Un) & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
pose proof(You 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.

destruct(YcdJ input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
unfold Ygu in Un;cbv zeta in Un;destruct Un as(M0 & Sites0 & _).
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites0))as(U0 & P0).
destruct withdraw_once as(Once & Lex & Mark & Shape).
destruct(Ya2r _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb & caller & args & ls & rt & Rb & At & Site & Enter & Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)YiW caller)by exact(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ At)).
assert(Body:reached YiW caller wb sys).
{ rewrite Eq;unfold YJ in Site;cbn in Site;destruct Site as(_ & <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yl sys=Yl caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(YhN 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yl caller=Yl(YhN 2 sys))by exact(eq_sym Frame).
refine(cheap_through Yfix Yfiw wb sys(proj1 wd_paths)(proj2 wd_paths)C _).
intros f q x args1 b ls1 rt1 N Ac Here En.
unfold Yfix,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Ac))as Mx.
pose proof(Qaud.Y1v x _ args1 b ls1 rt1(Yh guestFn_create_ether)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as Ebody;subst b.
pose proof(Qc5.YbQ _ _ _ _ _ _ _ _ _ Ac Here En)as Path.
set(st:=set_locals ls1(dec_clock x))in *.
destruct(Yfiu sys st C Path)as(en & locals & ret & L & Ent & Esite).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl
(YyQ _ _ _ _ _ _ _ _ _ Ms Back Prior)
(YmT _ _ _ Back Link)L locals ret Ent)as Cheap.
rewrite Esite;exact Cheap.
Qed.
End Facts.
End Qa6e.
