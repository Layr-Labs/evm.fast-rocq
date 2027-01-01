From Candidate Require Import ProofBatch0089 ProofBatch0085 ProofBatch0095 ProofBatch0096 ProofBatch0090 ProofBatch0000 ProofBatch0034 ProofBatch0001 ProofBatch0055 ProofBatch0081 ProofBatch0024 ProofBatch0039 ProofBatch0067 ProofBatch0007 ProofBatch0065 ProofBatch0057 ProofBatch0013 ProofBatch0054 ProofBatch0047 ProofBatch0059 ProofBatch0040 ProofBatch0062 ProofBatch0076 ProofBatch0093 ProofBatch0002 ProofBatch0012 ProofBatch0023 ProofBatch0025 ProofBatch0061 ProofBatch0006 ProofBatch0078 ProofBatch0005 ProofBatch0044 ProofBatch0003 ProofBatch0073 ProofBatch0011 ProofBatch0043 ProofBatch0058 ProofBatch0094 ProofBatch0021 ProofBatch0064 ProofBatch0072 ProofBatch0060 ProofBatch0080 ProofBatch0086 ProofBatch0051 ProofBatch0071 ProofBatch0084 ProofBatch0045 ProofBatch0056 ProofBatch0074 ProofBatch0030 ProofBatch0046 ProofBatch0063 ProofBatch0092 ProofBatch0053 ProofBatch0088 ProofBatch0035 ProofBatch0026 ProofBatch0075 ProofBatch0004 ProofBatch0022 ProofBatch0036 ProofBatch0014 ProofBatch0083 ProofBatch0077 ProofBatch0087 ProofBatch0066 ProofBatch0091 ProofBatch0010 ProofBatch0082 ProofBatch0009 ProofBatch0037 ProofBatch0032 ProofBatch0041 ProofBatch0018 ProofBatch0019 ProofBatch0029 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
Module QbaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QD4 Qju QI5 QbYk QbaE QbaF QbON QbFk QbOS QqS QT QU Qan Qah QQ Qba QtJ QbA4 Qac Qai Q6S QgV QJ QbR QgY QY QaJ QN Qat SiteTracker QG Qaz Qbz QdB QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgU7 input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybe start pl ->Ya1 start ws ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yau(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->Ya c(strlit "addr")addr ->Yfv c bs addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->Yb7 c tx ->YgC c tx ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ygc c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Sk Ord Fields Links Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yak c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
destruct(YgU5 c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb Mc Addr Sk Ord R Fields Links Cache Key Run)as(mid&last&L&End&Close&A&Km&Cm&Rm&Same&Lm).
refine(YhC c mid t tx msg(conj Same(fun _=>Lm))_).
refine(YhC mid last t tx msg _(YgX last t tx msg Close)).
pose proof(Y8 _ _ _ _ L)as Visit.
destruct(YfyQ Ygf c mid last addr v Visit(proj1(path_mapped _ _ _ _ Mc Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YgX mid last tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(YfxW mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcV mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yi7 mid mark bs addr Entry Km)Mm K Write)as Ck.
assert(Rk:Yak marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
refine(YhC mid mark last tx msg(YgX mid mark tx msg Entry)_).
refine(YhC mark marked last tx msg(YgQa mark marked bs pl rows n bo arr tx log builder msg fence first value(Ycu mid mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Rm)Rk Mm Write)_).
refine(YhC marked before last tx msg(YgX marked before tx msg Next)_).
refine(YhC before done_ last tx msg _(YgX done_ last tx msg Exit)).
refine(YgU6 input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v D Sys(reached_trans _ _ _ _ _ _ At AtWitness)U Pair Sponge PL Order Work(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gap Read _).
assert(Bound:clock(snd(evaluate(Ygf,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End QbaG.
Module QbaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QD4 Qju QI5 QbYk QbaF QbTc QbON QT QU Qan Qah QQ QtJ QbA4 Qac Qai Q6S QgV QJ QbR QgY QY QaJ QN Qat QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgU8 input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys original c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybe start pl ->Ya1 start ws ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yau(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->Ya c(strlit "addr")addr ->Yfv c bs addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ygc c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yak c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
destruct(Y3O original c c t addr v(reached_root _ _) (proj1 Mc)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YgX c t tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(YfxW mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yi7 c mark bs addr Entry Key)Mm K Write)as Ck.
assert(Rk:Yak marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
refine(YhC c mark t tx msg(YgX c mark tx msg Entry)_).
refine(YhC mark marked t tx msg(YgQa mark marked bs pl rows n bo arr tx log builder msg fence first value(Ycu c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry R)Rk Mm Write)_).
refine(YhC marked before t tx msg(YgX marked before tx msg Next)_).
refine(YhC before done_ t tx msg _(YgX done_ t tx msg Exit)).
refine(YgU6 input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v D Sys(reached_trans _ _ _ _ _ _ At AtWitness)U Pair Sponge PL Order Work(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gap Read _).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End QbaH.
Module QbaI.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab QJ QT QN Qfc SiteTracker.
  Lemma YgU9 {F}(x:state 64 F):Yj(dec_clock x)=Yj x.
Proof. destruct x;reflexivity. Qed.
Lemma frame_set_var {F}(x:state 64 F)k v:Yj(set_var k v x)=Yj x.
Proof. destruct x;reflexivity. Qed.
Lemma YgUA {F}(x:state 64 F)l:Yj(set_locals l x)=Yj x.
Proof. destruct x;reflexivity. Qed.
Section Sites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:Yyp root start P allow.
Hypothesis Special:forall p,special p=true ->YHg root start P p.
End Sites.
Import QdG.
  Section LexicalSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YlE root start P allow.
Hypothesis Special:forall p,special p=true ->Ydrt root start P p.
Theorem YgUB:checked_frame_control special allow root=true ->P(Yj start) ->forall q x,lreach root start q x -> (P(Yj x) /\checked_frame_control special allow q=true/\special q=false) \/ (exists p' y,special p'=true/\lreach root start p' y/\P(Yj y) /\lreach p' y q x).
Proof.
intros Check Pin q x L;induction L as[|q x q' x' L IH Step].
- destruct(special root)eqn:Sp;[right;exists root,start;split;[exact Sp|split;[constructor|split;[exact Pin|constructor]]]|left;auto].
- destruct IH as[(Px&Cq&Sq)|(p' &y&Sp&Lp&Py&Lq)];[|right;exists p',y;split;[exact Sp|split;[exact Lp|split;[exact Py|econstructor;eassumption]]]].
pose proof(Ydb _ _ _ _ Code L)as C.
assert(Next:P(Yj x') /\checked_frame_control special allow q'=true).
{ destruct Step;cbn[checked_frame_control]in Cq;rewrite Sq in Cq;try rewrite Bool.andb_true_iff in Cq.
- rewrite frame_set_var;auto.
- tauto.
- destruct Cq as(A&B);split;[|exact B].
exact(Y2S root start P Code special allow Env Special _ A _ _ _(lrs _ _ _ _ _ _ L(l_seql _ _ _))H I Px).
- destruct Cq as(A&B);split;[exact Px|destruct(negb _);assumption].
- rewrite YgU9;auto.
- split;[|cbn[checked_frame_control];rewrite Sq;exact Cq].
pose proof(Y2S root start P Code special allow Env Special _ Cq _ _ _(lrs _ _ _ _ _ _ L(l_wbody _ _ _ _ H H0 H1))H2)as D.
destruct H3 as[-> | ->];refine(D I _);rewrite YgU9;exact Px.
- destruct dst as[[[] ?]|];discriminate Cq.
- destruct Cq as(A&B);split;[|exact B].
rewrite frame_set_var,YgUA.
exact(Env _ _ _ _ _ _ _ L(conj eq_refl eq_refl)A H _ val H0 Px). }
destruct Next as(Pn&Cn);destruct(special q')eqn:Sq'.
+right;exists q',x';split;[exact Sq'|split;[econstructor;eassumption|split;[exact Pn|constructor]]].
+left;auto.
Qed.
End LexicalSites.
  End QbaI.
Module QbaJ.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQV QbaI QdG Qab Qfc QN SiteTracker.
Open Scope N_scope.
  Section Cut.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(mark:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YlE root start P allow.
Local Abbreviation clean:= (checked_frame_control(fun _=>false)allow).
Local Abbreviation pre:= (contextual_prefix_check(fun _=>false)mark allow).
Theorem YgUC:pre root=true ->P(Yj start) ->forall q x,lreach root start q x ->P(Yj x) \/exists p y,mark p=true/\lreach p y q x.
Proof.
intros Check Pin q x L.
assert(A:(P(Yj x) /\ (clean q=true \/pre q=true)) \/exists p y,mark p=true/\lreach p y q x).
2:{ tauto. }
induction L as[|q x q' x' L IH Step];[left;auto|].
destruct IH as[(Px&Test)|(p&y&Hit&R)].
2:{ right;exists p,y;split;[exact Hit|econstructor;eassumption]. }
destruct(mark q)eqn:Cut.
{ right;exists q,x;split;[exact Cut|econstructor;[constructor|exact Step]]. }
left.
assert(Full:forall a,clean a=true ->Ydrt root start P a).
{ exact(Y2S root start P Code(fun _=>false)allow Env ltac:(intros p Bad;discriminate)). }
destruct Step;cbn[checked_frame_control contextual_prefix_check]in Test;rewrite Cut in Test;repeat rewrite Bool.andb_true_iff in Test;try rewrite frame_set_var;try rewrite YgUA;try rewrite YgU9.
- tauto.
- tauto.
- split;[apply(Full p ltac:(tauto)s u None(lrs _ _ _ _ _ _ L(l_seql _ _ _))H I Px)|tauto].
- destruct(negb _);intuition discriminate.
- intuition discriminate.
- assert(C:clean p=true)by intuition discriminate.
pose proof(Full p C _ _ _(lrs _ _ _ _ _ _ L(l_wbody _ _ _ _ H H0 H1))H2)as Keep.
split;[|left;exact C].
destruct H3 as[->| ->];refine(Keep I _);rewrite YgU9;exact Px.
- destruct dst as[[[] ?]|];intuition discriminate.
- split;[exact(Env _ _ _ _ _ _ _ L(conj eq_refl eq_refl)ltac:(tauto)H _ val H0 Px)|tauto].
Qed.
End Cut.
End QbaJ.
Module QbaK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import Qju QI5 QbaB QbOA QZ Qaa Qba QnJ Qbe QtJ QaJ Qaz QaT QdB Qa0 Qad.
Open Scope N_scope.
Lemma YgUD {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbF x msg ->Yb7 x tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/Yeh x y(w2n kb)32 \/Yeh x y(w2n(YE bs))52) ->Ygc x y tx msg/\YbF y msg/\Yb7 y tx/\ (forall addr,Yfv x bs addr ->Yfv y bs addr) /\ YbV y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache Warm Fields G D B Foot.
assert(W:forall a,w2n a+8<=w2n Yy ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
pose proof(YfZT x y ws cache kb bs pl rows n bo arr tx log builder msg fence first Cache Low High Ord G D B W)as Post.
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
assert(Ry:Yak y bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
pose proof Rx as(hp&_&_&_&H&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Ord)as Gap.
split.
- destruct Foot as[A|[A|A]].
+apply(YgNO x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;lia.
+apply(YgNO x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;right;lia.
+exact(YgU2 x y bs pl rows n bo arr tx log builder msg fence first(proj1 Ord)Gap G D B A Rx).
- split;[|split;[|split]].
+apply(Ysb x y msg ltac:(lia));[intros a[Start End];apply W;lia|exact Warm].
+apply(Yic x y tx Fields);intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
unfold Yl;apply W;rewrite Yq by lia;lia.
+intros addr;exact(Yfx2 x y bs pl rows n bo arr tx log builder msg fence first addr kb Rx Low High Ord G D B W).
+exact Post.
Qed.
End QbaK.
Module QbaL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QaD Q9L Qml QD4 Qju QI5 QbYk QbaB QbOG QbOF QEo QjU Qb2 QZ QT QEW Qx5 Qeu FirstDirectRows QwW QFl Qaa Qap QJy QQ Qba Qhl QnJ Qax QtJ QbA4 QaC Qab Qbv Qs2 QaJ QN Qau Qat Qaz Qbz QIJ QaT Qy6 Qa9 QdB Qa0 QaA.
Import QC5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YgUE {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbF c msg ->Yb7 c tx ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Ygc c t tx msg/\YbF t msg/\Yb7 t tx/\ (forall addr,Yfv c bs addr ->Yfv t bs addr) /\ YbV t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Warm0 Fields Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
assert(Rx:Yak c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Prefix as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCn in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBt c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbP _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeXK x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yo b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yo b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y82 x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)by exact(YgW z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YWl e hp fl ev msg old fresh warm a b _ Wm Gr(Yi5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yl e msg 160=Word(Yo b))in Field.
pose proof Layout as(_&_&_&_&TF&FM&MF&FH&_).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:YbF e msg).
{ apply(Ysb c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold YD in Cptr;lia|exact Warm0]. }
assert(Q:YMH(Yo b)(array_order(table_arrays_at b))(Yde(table_arrays_at b)) (YE bs)hp(Yaw b)).
{ destruct WarmOrder as(A&B).
unfold load_table in B;unfold Yl in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(Yo b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yj(YcX c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Post:YbV u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
exact(Yfvk e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp _ _ v2(YcV z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) (or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
}
assert(Ru:Yak u2 bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
split.
- refine(YhC c e _ tx msg(YgU2 c e bs pl rows n bo arr tx log builder msg fence first(proj1 Order)Gap G1 D1 B1 U1 Rx)_).
refine(YhC e u2 _ tx msg _(YgX u2 _ tx msg Final)).
assert(Bwarm:List.In b warm)by(rewrite Warm;right;now left).
exact(YgQY e u2 e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b _ _ v2 Layout Ru(or_intror(or_introl Bwarm))Me eq_refl eq_refl T K V Run2).
- split.
{ apply(Ysb e _ msg ltac:(lia));[|exact WarmOrder].
intros ptr Cell.
change(memory(Yj(YcX c u1(strlit "k")))ptr=memory e ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
exact(Ylk e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top(proj1(YfV _ _)Sep _ _ Own)ltac:(unfold YD in*;lia)). }
split;[|split].
+apply(Yic c _ tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
change(Yl(Yj(YcX c u1(strlit "k")))tx(record_offset spec)=Yl c tx(record_offset spec));rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
change(Yl u2 tx(record_offset spec)=Yl c tx(record_offset spec));unfold Yl.
rewrite(Ylk e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _(tx+n2w(record_offset spec))%w Lb Sz Top(proj1(YfV _ _)Sep _ _ Own)ltac:(unfold YD;rewrite Yq by lia;lia)).
apply U1;right;rewrite Yq by lia;lia.
+intros addr Key.
pose proof(YfxE c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yi7 c c1 bs addr eq_refl Key))as Kz.
apply(Yi7 u2 _ bs addr Final).
exact(YfxD e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2 Layout ltac:(rewrite Warm;right;now left) (Yi7 z1 e bs addr eq_refl Kz)Me T K V Run2).
+exact(YcV u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final Post).
Qed.
End QbaL.
Module QbaM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QD4 Qju QI5 QQV QbaJ QbUv QbUy QbUz QbaK QbaL QT Qa4 Qx5 Qca QCJ QwW Qap QgJ QdG QdJ QQ Qba QnJ QtJ QbA4 Qac Qaq QJ Qab Qaj QaJ QN SiteTracker Qaz Qbz QdB Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YgUF {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbF h msg ->Yb7 h tx -> (forall x site args,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->Ygc h x tx msg/\YbF x msg/\Yb7 x tx/\ YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yfv h bs addr ->Yfv x bs addr) /\site=Yqv) /\ (forall x site args body ls rt v z,lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ygc h z tx msg) /\ (forall x site f args body ls rt v z,lreach opcode h site x ->YJ site f args -> (f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ygc h z tx msg/\globals z=globals x).
Proof.
intros M Links Ev Fr Kb K88 Kpl Order PL All Ch Wh Fh.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Ygc h u tx msg/\ YbF u msg/\Yb7 u tx/\YbV u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yfv h bs addr ->Yfv u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(E&R&W&Fld&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(YhC h u z tx msg R(YgX u z tx msg Eq))|].
split;[change(YbF(Yj z)msg);rewrite Eq;exact W|].
split;[change(Yb7(Yj z)tx);rewrite Eq;exact Fld|].
split;[exact(YcV u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yi7 u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(YgX h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
set(Q:=fun u:state 64 F=>P u/\exists c d,Ydk u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yj z=Yj u ->Q u ->Q z).
{ intros u z Eq(Prior&c&d&L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(Ynt u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->YJ q f argv ->prefix_call f=true ->QJ.entry_call u f argv bdy ls rt ->evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z/\(forall c d,Ydk u bs pl rows n bo arr tx log builder msg fence first ev c d ->exists c' d',Ydk z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run(E&R&W&Fld&Cu&K).
destruct(YHi h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YgUD u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu W Fld Gl D B)as(Rz&Wz&Fz&Kz&Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- split.
+exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E) (conj(YhC h u z tx msg R Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))).
+intros c d Lu.
assert(Tables:Yak z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_&_&_&top&o&f' &w&Lay&_);exists top,o,f',w;exact Lay. }
exact(YgIo u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:YlE opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yj u)u eq_refl Pre)as(Pu&c&d&Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz&Lz).
exact(MoveQ z(Yj z)eq_refl(conj Pz(Lz c d Lu))). }
assert(Whole:YlE opcode h P YXv).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yj u)u eq_refl Pre)as Pu.
unfold YXv in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z(Yj z)eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(E&R&W&Fld&Cu&K).
pose proof(YgIg h u Q q argv(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yj u)u eq_refl Ready)as(_&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Visit))as Mu.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yxg)as ->.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YgUE en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi5 u en fl ev c d eq_refl Car)L Order(YcV u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)W Fld Run)as(Rz&Wz&Fz&Kz&Cz).
apply(Move z(Yj z)eq_refl).
split;[exact(eq_trans(YbU(strlit "ev")_(YbM _ 8)_ warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(YhC h u z tx msg R(YhC u en z tx msg(YgX u en tx msg eq_refl)Rz)) (conj Wz(conj Fz(conj Cz _)))).
intros addr A;exact(Kz addr(Yi7 u en bs addr eq_refl(K addr A))). }
split.
2:{ split.
2:{ intros u q f argv bdy ls rt v z Visit Call Kind En Run.
set(cut:=fun p=>forallb(fun stmt=>negb(YNX f stmt))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut prefix_call opcode=true).
{ unfold cut;destruct Kind as[->| ->];vm_compute;reflexivity. }
destruct(YgUC opcode h Q(proj1 M)cut prefix_call Calls Test(MoveQ h(Yj h)eq_refl Qh)q u Visit)as[End|(p&y&Hit&Tail)].
2:{ exfalso;exact(Yjh _ _ _ _ _ _ Hit Tail Call). }
pose proof(proj1(MoveQ(Yj u)u eq_refl End))as Pu.
assert(Allowed:prefix_call f=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as((_&Post&_) &_).
split;[exact Post|].
exact(proj1(YHi h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run(proj1 Pu) (All q u Visit))). }
intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(YgIg h u Q q argv(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u(strlit "warm_storage_key")argv bdy ls rt Visit Call eq_refl En z v Run(proj1 Ready))as Post.
exact(proj1(proj2(Move(Yj z)z eq_refl Post))). }
intros x site args At Here.
destruct(YgIi h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Whole At Here)as(End&Shape).
destruct(Move(Yj x)x eq_refl End)as(_&Rx&Wx&Fx&Cx&Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cx(conj Kx Shape))))).
Qed.
End QbaM.
Module QbaN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QD4 Qju QI5 QbaH QbaA QbaM QbV3 Qh0 QZ QT Qan Qap QdJ QQ Qba QnJ QtJ QbA4 Qac Qai Qaq QJ QbR QY QN Qat SiteTracker QG Qaz Qbz QdB QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgUG input ctxt s0 k lower sys h x t bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yau(fun base len=>(base=tx/\len=72) \/(base=msg/\len=176))cache ->YbF h msg ->Yb7 h tx ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ygc h t tx msg.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache Sep Warm Fields At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(proj1(YgUF h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache Warm Fields)x site args At Here)as(Rx&_&_&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
refine(YhC h x t tx msg Rx _).
refine(YhC x c t tx msg(YgX x c tx msg eq_refl)_).
exact(YgU8 input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work(YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr(Yi7 x c bs target eq_refl(Keys target Key))Run Time).
Qed.
End QbaN.
Module QbaO.
Import QbA0 Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QaD QD4 Qju QI5 QbV8 Qhe QbaG QbaA QyT QbUx QA1 Qup QbOf QbUv QbUw QbaN QbV2 QbV3 QFa QbOK QbOY QqS Qh0 Qbm Qas QZ QT QU Qan Qvo Qap Qgo QaE QaL QdJ QQ Qba QtJ Qbi QbA4 Qac Qai QbO Qaq QJ QbR Qec Qab QcF QY QajJ QaJ QN Qat SiteTracker QG Qaz Qbz QaT Qae QdB QbE QcU QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgUH {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yak s bs pl rows n bo arr tx log builder msg fence first ->YcB s bs -> (w2n key+27<=w2n bs+80 \/ (w2n Yy<=w2n key/\ w2n key+20<=dimword 64)) ->Yfv s bs key.
Proof.
intros RM Index[Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct Index as(hb&b&Hb&Sb&Rb&Wb).
unfold Yn in Hb;rewrite H in Hb;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbE;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaU s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yo q) ->YaT s hp q ->Yaw q=20 ->Ydal hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybv s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Yba s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaL])old YaL b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgUI input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb0 x bs tx ->YgC h tx ->(G t/\R t) /\Yb0 t bs tx/\Ygc h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Marks.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YOl h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgIt head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b Yqv read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YPc u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgIl input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yi7 u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhg h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgHJ input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yi7 u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgUH z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(Yek x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIj x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
split.
{ exact(YfyU input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yi7 z c bs target Close Kz) (YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YCX pl bs msg next ltac:(lia)ltac:(lia)LocZ) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
split.
{
exact(YgIz input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yi7 z c bs target Close Kz) (YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz) (Yek x c bs tx eq_refl Ix)Run Time). }
pose proof(Yi7 z c bs target Close Kz)as Kc.
pose proof(proj2(proj1(proj2 Gh)))as Fh.
pose proof(YgUG input ctxt s0 k lower sys h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target Yqv read_args _ ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r l I;apply(Sep base len r l);tauto) (proj1(proj1(proj2 Gh)))Fh Visit Called Enter Read Tz)as Orig.
assert(Prev:Ygc h c tx msg)by exact(YhC h z c tx msg Orig(YgX z c tx msg Close)).
refine(YhC h c t tx msg Prev _).
refine(YgU7 input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws next kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work(YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)_ Ax Kc(All _ _ At)Order _(proj2 Prev Marks)Run Time).
- intros base len r l I;apply(GapZ base len r l);tauto.
- change(Yb7(Yj x)tx);rewrite Close;exact(proj2(proj1(proj2 Gz))).
Qed.
End QbaO.
Module QbaP.
Import Qc1 Qd4 Qat Qb9z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QD4 Qju QbaA QbV5 QbUx QA1 Qup QbUv QbV2 QbV3 QFa QbOK Qh0 QeS Qas QZ QT QU QZl QrM Qan Qvo Qap QaE Qzp QdJ QQ Qba QtJ QbA4 Qac Qai Qaq QJ QbR Qec QjJ QY Qaxc QN SiteTracker QG QbVg Qaz Qbz QdZ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma YRS {F}(h x:state 64 F)ev cm target kb site args p ls rt:mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach opcode h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->p=Yh guestFn_set_storage/\ Ya(set_locals ls(dec_clock x))(strlit "addr")target/\ Ya(set_locals ls(dec_clock x))(strlit "key")kb.
Proof.
intros M Fr Ev Kb Fit Safe Ptr Cell At Here En.
assert(T:Ya x(strlit "target")target).
{ destruct(YsW YgIh(strlit "set_storage")opcode Yqv h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(YZy h mid ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell(YAH _ _ _ _ _ Prefix))as T.
unfold Ya;rewrite(YjI(strlit "target")Yqv _ _ _ ltac:(vm_compute;reflexivity)Rest);exact T. }
assert(K:Ya x(strlit "key")kb).
{ destruct(YsW YgJe(strlit "set_storage")opcode(Dec(strlit "key")One(Var Global YeE)YgJf)h x site args eq_refl At Here)as(mid&Prefix&Rest).
destruct evm_startup_checks as(_&_&Closed&_).
pose proof(proj2(Yo2 _ _ Closed _ _ _ _(proj1 M)(proj2(proj2 YgJj)) (YAH _ _ _ _ _ Prefix)))as G.
apply Ymr in Rest;destruct Rest as[[->_]|(v&E&_&Next)];[contradiction|].
change(FLOOKUP(globals mid)YeE=Some v)in E;rewrite G in E;unfold YeE in E;rewrite Kb in E;injection E as<-.
unfold Ya;rewrite(YjI(strlit "key")YgJf _ _ _ ltac:(vm_compute;reflexivity)Next).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Ygi _ _ _ _ _ _ At Here)as Args.
change(List.In args[YgJh])in Args;destruct Args as[<-|[]].
destruct En as(vs&A&Look&_).
unfold Ya in T,K;cbn[YgJh OPT_MMAP eval]in A;rewrite T,K in A.
destruct(FLOOKUP(locals x)(strlit "new_value"))as[value|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(Ydb _ _ _ _(proj1 M)At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
repeat split;reflexivity.
Qed.
Theorem YgUJ input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YLF pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(Yb0 x bs tx ->Yb0 t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgIt head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(YgIl input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yi7 x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- intros Ix.
exact(YgIw input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yi7 x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) (Yek x c bs tx eq_refl Ix)Run Time).
Qed.
End QbaP.
Module QbaQ.
Import QbA0 Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QD4 Qju QbV9 Qba9 Qhe QbaA QyT QA1 Qup QbOf QbUv QbaO QbUw QbaP QbV2 QbV3 QFa QbOK Qh0 Qas QZ QT QU Qan Qvo Qap QaE QdJ QQ Qba QtJ QbA4 Qac Qai Qct Qaq QJ QbR Qec Qab QD5 QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgUK input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb0 x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ym8 sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->Ya9 x ev rec ->Ya9 t ev rec/\memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YOl h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgUJ input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YCX pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgIt head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b Yqv read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YPc u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhg h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgHJ input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yi7 u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgUH z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(Yek x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIj x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
split.
- exact(YgJ0 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)Fr(YiU x c ev rec eq_refl Live)Ax(All _ _ At)Order PL Gap After O BA Low(YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (Yi7 z c bs target Close Kz) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
- exact(YgTz input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low(YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (Yi7 z c bs target Close Kz) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End QbaQ.
Module QbaR.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbUr QA1 Qup QFa Qas QT QU Qan Qvo QaE QQ QbF QtJ Qnz QbA4 Qac Qai QJ Qab QY QN QG QaxX QdZ QbUN QbUs QbNm Qct Qap QbUO QbFZ QD5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YgUL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->account_key_phase true s tx target ->Yfv s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin,(YHa s ->YHa en) /\(forall ev rec,YH ev ->Ya9 s ev rec ->Ya9 en ev rec) /\(forall sp watch,Ym8 sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->memory en watch=memory s watch) /\ mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ evaluate(YeJ5,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(Yc2 x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgIY input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(YrO after en ev rec Frame).
exact(YgIZ input ctxt s0 k account after target v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec D Map(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At) (Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)) (account_key_phase_frame true s account tx target Entry Phase)Arg Fr(YrO s account ev rec Entry Live)U P Read ltac:(lia)). }
split.
{ intros sp watch Ptr Below High.
rewrite(f_equal(@memory 64 _)Frame:memory en=memory after),<-(f_equal(@memory 64 _)Entry:memory account=memory s).
exact(YfYo input ctxt s0 k account after target v watch sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At) (Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)) (account_key_phase_frame true s account tx target Entry Phase)Arg ltac:(rewrite(f_equal(@globals 64 _)Entry:globals account=globals s);exact Ptr)Below High U P Read ltac:(lia)). }
refine(conj _(conj(MoveG after en Frame Ga)(conj(MoveR after en Frame Ra) (conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End QbaR.
Module QbaS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbUP QbUO QT QU Qap QaE QQ Qac QJ QDU Qks QR8 QNP Qajr QN Qau Qat QDL QLs Qae Qfu QcU Qb0K Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import ListNotations.
Theorem journal_word {F}(s t:state 64 F)hp log inner key value ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaT s hp inner ->w2n log+YP<=w2n(Yo inner) ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")(Yo inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Lim Row Far Room J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(Yeax _ s s t hp log inner key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&count&At&Ev&Fr&_&Te&Ke&Ve&Al&Span&_&Ge&De&Be&Jf).
set(top:=Yac hp(n2w(Yaw inner)))in*.
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaT en top inner).
{ apply(Y0U en hp top inner);[|exact(proj1 Span)].
apply(Yfc s en hp inner Row De Be).
intros b len a Seg C.
pose proof(Yjz s hp inner b len Row Seg).
pose proof(YLf s hp log inner Row Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YD,YU in*;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Fr:memory t=memory fin).
change scratchStart with(w2n Yy)in High.
rewrite(YOh en fin top inner key value rv(proj1 R)Hen(proj2 Span) (path_mapped _ _ _ _ M At)Te Ke Ve Ev a High).
apply Jf;lia.
Qed.
Theorem YgUM {F}(s t:state 64 F)hp log target key ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaT s hp target ->w2n log+YP<=w2n(Yo target) ->w2n log+YP<=w2n hp ->YHa s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "inner")(Yo target) ->Ya s(strlit "key")key ->evaluate(YKg,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Tr Far Room Width J Cap T K Run.
destruct(YgHq s t hp target key ret Width M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yac hp(n2w 32))in*.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:YaT en h target).
{ apply(Ysp en hp h target);[apply(Yfc s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(YCN s hp target b len Tr Seg);unfold YD in W;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(journal_word en fin h log target key hp rv Me He(proj2 Span)Re Far ltac:(lia)Je C Tab Key Val Ev a High).
apply Old;right;change scratchStart with(w2n Yy)in High;lia.
Qed.
End QbaS.
Module QbaT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QT Qap QbI QR4 Qt7 QQ QPc Qax QJ Qab Qbj QN Qae QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YbL3 {F}(s t:state 64 F)name hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YeGr name,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Run.
destruct(Ydh s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
pose proof(Ybq2(dec_clock s)vs ls rt body(proj1 M)Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
intros a High;change(memory(Yj t)a=memory s a);rewrite Frame.
change(Yh guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(av&pc&ll&sh&val&u&last&A&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(C:code en=Yi)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 88)val C eq_refl Call)as(p&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n hp+88<=w2n(Yac hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
pose proof(proj1(YI _ _ _ _ Call M))as Cu.
assert(W:YfJ table_fields bound a).
{ apply(Ybpy bound hp a);[exact Cu|reflexivity| |change scratchStart with(w2n Yy)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YLC;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with|-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(Yh0 table_fields bound a Cu W(table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity)_ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbaT.
Module QbaU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QbaT QbaS QU Qap QaE QBA QQ QPc QJO Qab QR8 QNP QN Qau Qat QHq Qae Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgUN {F}(s t:state 64 F)tx hp log kb target registry addr:mapped s ->YnR s tx hp log kb target registry ->w2n log+YP<=w2n hp ->Ya s(strlit "outer")(Yo target) ->Ya s(strlit "addr")addr ->evaluate(Yq6,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M(_&_&Base&Al&H&Fit&J&Cap& (Tr&Far&_) &_)Bound T K Run.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIt mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yj en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaT en h target).
{ apply(Ysp en hp h target);[apply(Yfc s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YCN s hp target b len Tr Seg);unfold YD in W;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G by(cbn;tauto);exact J).
assert(Cen:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Gl,G by(cbn;tauto);exact Cap).
rewrite(journal_word en fin h log target addr hp rv Me He(proj2 Span)Re Far ltac:(lia)Jen Cen Tab Key Val Ev a High).
rewrite(f_equal(@memory 64 _)Entry:memory en=memory mid).
exact(YbL3 s mid(strlit "inner")hp M H Fit Alloc a High).
Qed.
End QbaU.
Module QbaV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QaB QbUW QeA QZ QT Qag QU Qaxf Qdr QO7 QSH QPU Qaa QuP QC5 Qa6 QaE QaL QQ QPc QJO Qac Qae7 QJ Qab Q3R QlH Qks QR8 QNP Qbh QaJ QN Qau QCK Qat QjR QQ3 QH6 QHq Qae Qfu QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Permutation.
Import lemmas.
Theorem YgUO {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer ->w2n Yy<=w2n key ->w2n key+Yaw outer<=dimword 64 ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yo row=Yo outer/\ Yaw row=Yaw outer/\YaT t top row/\(forall b n,w2n b+n<=w2n hp ->Yau(fun c len=>c=b/\len=n)outer ->Yau(fun c len=>c=b/\len=n)row) /\ (forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YU b n log YP ->Yau(fun c len=>c=b/\len=n)outer ->YD b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away High KeyFit M T K V Run.
destruct(Y2i _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YV outer b len ->YD b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjz s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;lia. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(R:YaT en next outer)by exact(Ysp en hp next outer(Yfc s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YIQ(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y2t en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,Yo r=Yo outer/\Yaw r=Yaw outer/\YaT fin top r/\(forall b n,w2n b+n<=w2n hp ->Yau(fun c len=>c=b/\len=n)outer ->Yau(fun c len=>c=b/\len=n)r)).
{ destruct(YdEz en fin next outer key(Word value)rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[Same|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj eq_refl(conj eq_refl(conj(Ysp fin next top outer Same More)(fun b n _ D=>D)))).
+unfold Yn in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(Yd61 fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r&Id&Width&Done&Disjoint);exists top,r;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(YiZ fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(Yj t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(YJv en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(YfV _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold YD in Cell;unfold YU in ApartLog;lia.
Qed.
Theorem YgUP {F}(s t:state 64 F)hp log target key val ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->w2n Yy<=w2n key ->w2n key+Yaw target<=dimword 64 ->Ya s(strlit "t")(Yo target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate((Yh guestFn_jset),s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ YaT t top row/\Ydn t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr High KeyFit T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yau(fun b n=>b=log/\n=YP)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_&_&End).
destruct(YgUO s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away High KeyFit M T K V Run)as(top&row&P&A&Grow&Id&Width&Done&Apart&Keep).
assert(Each:forall q b len,List.In q peers ->YV q b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\YU b len log YP/\ Yau(fun c k=>c=b/\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base&W&Wide&Rep) &Gap).
split;[exact(YcE s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YU in*;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L&N&E) &Gap&S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YeXe.
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YlZ s t hp top owns peers(YxY s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+exact(proj1 Done).
+intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+intros q I _.
assert(Gap:Yau(YV q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_&_&E) &_&S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L&N&E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.
Theorem YgUQ {F}(s t:state 64 F)hp log target key owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->w2n Yy<=w2n key ->w2n key+Yaw target<=dimword 64 ->Ya s(strlit "outer")(Yo target) ->Ya s(strlit "addr")key ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yq6,s)=(None,t) ->exists top row src,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ Yo src=hp/\Yaw src=32/\YaT t top src/\YeB t(Yo src) /\ Ya t(strlit "inner")(Yo src) /\ (forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ Ydn t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yo src<>Yo q) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Run.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp owns _ M H Base Fit Al Group(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIt mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yj en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:Ydn en h owns(target::src::peers)).
{ eapply(YlZ mid en h h owns _(YeXR mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaT en h target).
{ apply(Ysp en hp h target);[apply(Yfc s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YCN s hp target b len Tr Seg);unfold YD in W;lia. }
assert(Ne':forall q,List.In q(src::peers) ->Yo target<>Yo q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YgUP en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re High KeyFit Tab Key Val Ge Ne' ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&At&Grow&Id&Size&Done&Gf&Keep&Rest).
assert(Same:forall b len a,YV src b len ->YD b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yj t)a=memory(Yj mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yan mid(Yo src)24(n2w 0))by(rewrite Addr;exact(YeJ4 s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeJP mid h src Ready Z)as(Src&Empty&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exists top,row,src;split;[change(Yn(Yj t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(Ysp t h top src(Yfc mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold YeB,Yl;rewrite(Same(Yo src)88);[exact Empty|left;auto|].
unfold YD;rewrite Addr,Yq by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(QC5.kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(QC5.kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+eapply(YlZ fin t top top owns _(YeXR fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
*intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+split.
*intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
*split.
-- intros b len a O Gap W;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YD in W;lia))).
-- intros q b len a I Seg W;change(memory(Yj t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq&Wq&Wide&Rep).
pose proof(YcE s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YD in W;lia))).
Qed.
Theorem YgUR {F}(s t:state 64 F)hp log target key valuekey ret owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->w2n Yy<=w2n key ->w2n key+Yaw target<=dimword 64 ->Ya s(strlit "outer")(Yo target) ->Ya s(strlit "addr")key ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->Ya s(strlit "key")valuekey ->eval s YFV=Some(ValWord(n2w 1)) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->exists top row src,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ Yo src=hp/\Yaw src=32/\YaT t top src/\ Ydn t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yo src<>Yo q) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log KV Guard Run.
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yq6,s)=(None,u))in Sel.
destruct(YgUQ s u hp log target key owns peers M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Sel)as(h&row&src&Ptr&A&Grow&Id&Width&Addr&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y90 k ->keeps_key k YdE Yq6=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yao _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgHz u t h log src valuekey ret owns(row::peers) (YI _ _ _ _ Sel M)Ptr(proj2 Grow)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)as(top&updated&Pt&At&Span&Eq&W&Rt&Gt&Keep' &Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QbaV.
Module QbaW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaD QaB QbUQ QbaS QbUS QbaU QbUN QbUU QbaV QbUk QbUj QbUf QbUO QeA Qas QZ Qag QU QPU QQ9 Qvo Qap Qa6 QaE QQ Qct QbC QcF QaJ QN Qat QH6 QHq QaT Qae QbE Qa0 QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panProps.
Import Parameters.
Theorem YgUS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:let builder:=BuilderKeyBuffer buf in mapped s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YHr s tx prior log kb address lo items hp outer registry count ->w2n log+YP<=w2n tx ->(w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->YHa s ->YH ev ->Ya9 s ev rec ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->Ya9 t ev rec/\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&_&TxEnd&FM&MF&FH&_).
assert(Room:w2n log+YP<=w2n hp)by lia.
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YTp outer active).
assert(Group:Ydn s hp owns(outer::(items++rest))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrZ _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yo outer<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))]. }
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yq6,s)=(None,u))in Sel.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
assert(SizeOuter:Yaw outer=20).
{ destruct(Ybv _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yo outer=Yo q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl s tx 32=Word(Yo q))in Sq;congruence).
rewrite(Yba s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
assert(Use:w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+Yaw outer<=dimword 64))by(now rewrite SizeOuter).
destruct(match Use with|or_introl Early=>YgHx s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro(YgIK s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log Sel|or_intror Hi=>YgUQ s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro(proj1 Hi) (proj2 Hi)Table Addr Group Diff Bounds Log Sel end)as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y90 k ->keeps_key k YdE Yq6=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
split.
2:{ intros watch High.
rewrite<-(YgUN s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgUM u t h log src kb ret(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(YgHs u t h log src kb ret ev rec(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr(YgHv s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[YFV evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(Yc5 _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yo r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yo r))s)in*.
assert(T:Ya u(strlit "inner")(Yo r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(YgUM u t hp log r kb ret M H Fit(YiZ s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(YgHs u t hp log r kb ret ev rec M H Fit(YiZ s u hp r eq_refl Tr)Far Room Fr(YrO s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End QbaW.
Module QbaX.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qas QT QaL Qhl Qab QajC QaJ Qat QaT Qae QcU.
Open Scope N_scope.
Definition YgUT {F}(s:state 64 F)base off bytes key:=exists hp row,Yn s hp/\Yan s base off(Yo row) /\ YaT s hp row/\Yaw row=bytes/\YdaY s hp row key.
Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region) (msg fence first:word 64)(owner:message_table_owner)(spec:record_table) (record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>YgUT st base(record_offset spec)bytes key).
End RuntimeMark.
End QbaX.
Module QbaY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QeO Qc7 QT QU QQ Qnz QO5 QgY QJ Qab QaJ QN QaT Qad Qnu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Import Qb2 Qajr QBp QgY Qap.
Import Parameters.
Import QbRu Qkt QRs Q1v Qgo QbA1 QbA5 Qau.
Import finite_map.
Import QbA7 QsA.
Section BlockRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation Tables:=(@Yg86 F bs pl rows n bo arr tx log builder msg fence first child).
Theorem YgUU(s t:state 64 F)key rv:YH child ->mapped s ->Tables s ->Ya s(strlit "addr")key -> (((YcB s bs/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/Y1z s bs key) \/Yfp s bs 72 20 key) -> (forall en last,reached block_lookup_tail s after_block_read en ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Tables en ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->Tables last) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros Fr M Seed Key Query Witness Run.
destruct(YqK _ _ s t key rv(reached_root _ _) (proj1 M)Key Run)as[Eq|(en&fin&before&last&v&Site&Frame&K&Record&Next&Kb&Wsite&Read&Exit)].
- exact(Yg87 _ _ _ _ _ _ _ _ _ _ _ _ _ s t Eq Seed).
- pose proof(Yg87 _ _ _ _ _ _ _ _ _ _ _ _ _ s en Frame Seed)as(R&Links&floor&a&b&Room&Rows).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
destruct(YGI en bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(hp&H&Al&Fit&Rebased).
pose proof(YdBl en fin bs pl rows n bo arr tx log builder msg fence first hp child a b key v Me R H Fr Rebased(proj1 Links)(proj2 Links)K Record)as Preserved.
assert(Rt:Yak fin bs pl rows n bo arr tx log builder msg fence first).
{ destruct Query as[[(Index&High&End)|Heap]|Resident].
- exact(proj1(YdaK en fin bs pl rows n bo arr tx log builder msg fence first key v R(Yov s en bs Frame Index)High End Me K Record)).
- exact(Ydav en fin bs pl rows n bo arr tx log builder msg fence first key v R(YDU s en bs key Frame Heap)Me K Record).
- exact(proj1(Yg84 en fin bs pl rows n bo arr tx log builder msg fence first key v Me R(YoZ s en bs 72 20 key Frame Resident)K Record)). }
assert(Lt:Ybi fin child msg).
{ pose proof R as(_&_&_&_&_&_&_&_&_&Lo&Hi&_).
apply(Ydch en fin child msg fence first Fr Lo Hi);[| |exact Links].
- exact(Yf4A en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record).
- intros addr Low End;exact(Yf4b en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YD;lia)). }
assert(Post:Tables fin)by(split;[exact Rt|split;[exact Lt|exists hp,a,b;auto]]).
assert(Scratch:FLOOKUP(globals before)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ change(FLOOKUP(globals(Yj before))(strlit "scratch_ptr")=FLOOKUP(globals(Yj s))(strlit "scratch_ptr"));rewrite Next,<-Frame.
apply(proj1(Yf4f en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record));unfold Yx7;cbn[List.map List.In];tauto. }
exact(Yg87 _ _ _ _ _ _ _ _ _ _ _ _ _ last t Exit(Witness before last Wsite Kb Scratch(Yg87 _ _ _ _ _ _ _ _ _ _ _ _ _ fin before Next Post)Read)).
Qed.
End BlockRows.
End QbaY.
Module QbaZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QeO Qc7 QT Qnz QO5 QJ Qab QN QaT Qad Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Import QjU Qb2 QBp Qap Qbv.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QbRu QQ6 Q7q Qae QSv Qbh Qc7 Qb0r Qfu QcU Qa9 Qan Qc1 Qaa Qat.
Local Opaque guestAst.
Theorem YgUV input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first child nib sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Yg86 bs pl rows n bo arr tx log builder msg fence first child en ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YH child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child -> (forall off,off=168 \/off=176 ->w2n bs<=w2n(load_table(memory en)child off)) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->Yg86 bs pl rows n bo arr tx log builder msg fence first child last.
Proof.
intros D start Site U P Time(Tables&Links&floor&a&b&Room&Rows)Sponge Nib Below Fr Sp Cap Order Run.
destruct(YGI en bs pl rows n bo arr tx log builder msg fence first child floor a b Tables Rows(proj1 Links)(proj2 Links))as(hp&Ptr&Al&Fit&Reb).
pose proof Tables as(h&old&fresh&warm&H&_&_&Bs&Tx&Fence&Msg&Top&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YyS input ctxt initial k en last lower bs hp nib rv D Site U P Time Ptr Al ltac:(lia)Sponge Nib Below Run)as(next&Stop&Align&Span&Block&Ts&Dom&Byte&Cells).
pose proof(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Block Ts Dom Byte Cells)as Rt.
assert(High:forall addr,w2n child<=w2n addr ->memory last addr=memory en addr).
{ intros addr Bound;pose proof(proj1 Fr)as Low.
exact(Ydyt input ctxt initial k en last rv nib addr hp sp lower D Site ltac:(lia)Ptr Fit Sp ltac:(lia)U P Time Nib ltac:(change(w2n Yy)with scratchStart in Fit;lia)Run). }
assert(C:forall f,f<=176 ->load_table(memory last)child f=load_table(memory en)child f).
{ intros f Fld;unfold load_table;f_equal;apply High;rewrite Yq by lia;lia. }
assert(MsgCell:forall f,f<=160 ->load_table(memory last)msg f=load_table(memory en)msg f).
{ intros f Fld;unfold load_table;f_equal;apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof Reb as(Pa&Pb&Wa&Wb&Ra&Rb&Apart).
assert(Keep:forall r,w2n bs<=w2n(Yo r) ->YaT en hp r ->YaT last hp r).
{ intros r Low R;apply(Yfc en last hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros p size addr Seg(Lo&Hi).
pose proof(Yebk en hp r p size R Seg).
pose proof(YcE en hp _ _ _ _ Rep Base Wide p size Seg)as(_&_&End).
apply Cells;lia. }
split;[exact Rt|split].
- unfold Ybi in*;rewrite !C,!MsgCell by lia;exact Links.
- exists hp,a,b;split;[exact Room|]. unfold YfF;rewrite !C by lia.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Keep a ltac:(rewrite Pa;apply Order;auto)Ra)(conj(Keep b ltac:(rewrite Pb;apply Order;auto)Rb)Apart)))))).
Qed.
End QbaZ.
Module Qbaa.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QlN QT QU Qaa QaL QQ QbaX Qs2 Qbh QaJ Qau Qat QsA Qae Qa9 Qby Qfu QcU Qad.
Import QYv Qnu.
Open Scope N_scope.
Theorem YgUW {F}(s t:state 64 F)hp stop base off bytes key:Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yl t base off=Yl s base off -> (forall row,Yan s base off(Yo row) ->YaT s hp row ->forall b len a,YV row b len ->YD b len a ->memory t a=memory s a) ->Yfp s base off bytes key ->Yfp t base off bytes key.
Proof.
intros Ptr Next Grow Domain Byte Field Keep(h&row&H&Slot&Ready&Size&Query).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
specialize(Keep row Slot Ready).
exists stop,row;split;[exact Next|split;[split|]].
- rewrite Domain;exact(proj1 Slot).
- rewrite Field;exact(proj2 Slot).
- split.
+exact(YrR t hp stop row Grow(Yfc s t hp row Ready Domain Byte Keep)).
+exact(conj Size(Yf1L hp stop row key Query Grow)).
Qed.
Theorem YgUX {F}(s t:state 64 F)hp selected set_key value ret base record_bytes off bytes key:Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ybl s hp selected ->mapped s ->Ya s(strlit "t")(Yo selected) ->Ya s(strlit "key")set_key ->Ya s(strlit "value")value ->88<=w2n base ->24<=record_bytes ->w2n base+record_bytes<=w2n hp ->off+8<=record_bytes ->Yau(fun b len=>b=base/\len=record_bytes)selected -> (forall peer,Yan s base off(Yo peer) ->YaT s hp peer ->Yau(YV peer)selected) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yfp s base off bytes key ->Yfp t base off bytes key.
Proof.
intros Ptr Align Limit Ready Map T K V Low Size Bound Off RecordApart Peers Run Query.
destruct(YqA s t hp ret Map Ptr Align Limit Run)as(_&stop&Next&_&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(Ylk s t hp selected set_key value ret Ready Ptr Limit Map T K V Run)as Frame.
refine(YgUW s t hp stop base off bytes key Ptr Next(proj1 Span)Domain Byte _ _ Query).
- unfold Yl;apply(Frame base record_bytes _ Low Size Bound((proj1(YfV _ _))RecordApart base record_bytes(conj eq_refl eq_refl))).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros peer Slot Row b len a Segment Cell.
destruct(proj1 Row)as(Floor&Width&Stride&Contents).
destruct(YcE s hp _ _ _ _ Contents Floor Stride b len Segment)as(PeerLow&PeerSize&PeerTop).
exact(Frame b len a PeerLow PeerSize PeerTop((proj1(YfV _ _))(Peers peer Slot Row)b len Segment)Cell).
Qed.
End Qbaa.
Module Qbab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeO QaD Qbm QZ QT QU QQ QgY Qab QaJ Qat QaT QbE Qa0.
Open Scope N_scope.
Import Qhl.
Import QcF Qnu Qbaa.
Theorem YgUY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 addr ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yfp t bs 72 20 addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
assert(O:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(Low&Len&Top).
apply(YgUX s t hp r key value ret bs 80 72 20 addr H Al Lim Ready M T K V Low Len Top ltac:(lia));[| |exact Run|exact Idx].
- intros b len b' len' [-> ->]Seg;exact(Away bs 80 b' len' O Seg).
- intros q Slot Row.
assert(Mem:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yl s bs 72=Word(Yo actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo(old++pre))(map Yo(post++warm))(Yo r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
Theorem YgUZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->Yfp t bs 72 20 key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row)name tx(Yo item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
apply(YoZ fin t _ _ _ _ Exit).
exact(YgUY en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YoZ s en _ _ _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End Qbab.
Module Qbac.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QeO Qc7 QT QU QQ Qnz QO5 Qac QJ Qab QN QaT Qad Qnu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Import Q66 QjI Qap Qbv.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QbRu Qc7 Qa9 Qat.
Local Opaque guestAst.
Import QarA QbNQ QbaY QbaZ QRs Qgo QaU QY Qah.
Import panProps.
Import Q1v Q4W Qaji QsA Qbab.
Definition YgUa {F}(s:state 64 F)bs key:= ((YcB s bs/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/Y1z s bs key) \/Yfp s bs 72 20 key.
Theorem YgUb input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first child key sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YH child ->Yg86 bs pl rows n bo arr tx log builder msg fence first child s ->Yg89 tx s key ->Ya s(strlit "addr")key ->YgUa s bs key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Yf29 t child/\YBh t child.
Proof.
intros D start Site U P Lower Fr Tables Phase Key Query Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(Q:=fun u:state 64 HostMemory.HostMemory=>YgUa u bs key/\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
apply(Yg88 bs pl rows n bo arr tx log builder msg fence first child t).
apply(Yg8B bs pl rows n bo arr tx log builder msg fence first child Q s t key ret).
- intros u v Frame[Qu Su];split.
+destruct Qu as[[(I&Low&End)|Heap]|Repeat];[left;left;exact(conj(Yov u v bs Frame I)(conj Low End))|left;right;exact(YDU u v bs key Frame Heap)|right;exact(YoZ u v bs 72 20 key Frame Repeat)].
+change(FLOOKUP(globals(Yj v))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Frame;exact Su.
- intros u v Mu(R&_)Ku Mark[Qu Su];split.
+destruct Qu as[[(I&Low&End)|Heap]|Repeat].
*left;left;split;[|exact(conj Low End)]. exact(Ydar u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R I(or_introl eq_refl)Mu Ku Mark).
*left;right;exact(Ydaw u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R Heap(or_introl eq_refl)Mu Ku Mark).
*right;exact(YgUZ u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R Repeat(or_introl eq_refl)Mu Ku Mark).
+rewrite(YdcH u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)Mu Ku Mark);[exact Su|unfold Yx7;cbn[List.map List.In];tauto].
- exact(conj Query Sp).
- exact Fr.
- exact Ms.
- exact Tables.
- exact Phase.
- exact Key.
- intros block last v At[Qb Sb]K R Body.
apply(YgUU bs pl rows n bo arr tx log builder msg fence first child block last key v Fr(path_mapped _ _ _ _ Ms At)R K Qb);[|exact Body].
intros en fin Visit K' Keep R' Read;pose proof(reached_trans _ _ _ _ _ _ At Visit)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
destruct(Ydyl input ctxt initial k en after_block_read en D Root(reached_root _ _))as(owner&nib&B&Nib&Below&Sponge).
pose proof R' as(Tables' &Links' &Warm').
pose proof Tables' as(_&_&_&_&_&_&_&_&_&_&_&_&Bg&_);rewrite Bg in B;injection B as<-.
assert(Order:forall off,off=168 \/off=176 ->w2n bs<=w2n(load_table(memory en)child off)).
{ intros off O;pose proof(Yfv5 en bs pl rows n bo arr tx log builder msg fence first child Tables' Links' off O);lia. }
pose proof(YaP _ _ _ _ Hit)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
exact(YgUV input ctxt initial k en fin v lower bs pl rows n bo arr tx log builder msg fence first child nib sp D Root U P ltac:(lia)R' Sponge Nib Below Fr(eq_trans Keep Sb)Cap Order Read).
- exact Run.
Qed.
End Qbac.
Module Qbad.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QeO Qc7 QT Qnz QO5 QJ Qab QaJ QN QaT QbaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Import Qap.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QbRu Qc7 QcU Qa9 Qat.
Local Opaque guestAst.
Import QbaY QbaZ.
Import panProps.
Import Qbac.
Import finite_map.
Import Qcs.
Import alignment.
Import Qnu QcF Qat Qau QbE Qab QaT Qbi QaL QcU Qae.
Lemma YgUc {F}(s:state 64 F)hp owns members specs items base spec key b len:Ydn s hp owns members -> (forall r,List.In r items ->List.In r members) ->List.Forall2(YaU s base)specs items ->List.In spec specs ->owns b len ->w2n b<=w2n key ->w2n key+24<=w2n b+len ->w2n b+len<=w2n hp ->aligned 3 key -> (exists h item,Yn s h/\Yan s base(record_offset spec)(Yo item) /\YaT s h item/\Yaw item=20) ->Yn s hp ->Yfp s base(record_offset spec)20 key.
Proof.
intros Group Members Bind Member Own Lo Hi End Al(h&r&H&Slot&R&Bytes)Ptr.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Ybv s base specs items spec Bind Member)as(pre&actual&post&Ord& (Field&_)).
assert(I:List.In actual members)by(apply Members;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Apart).
assert(Eq:r=actual)by(apply(Yba s hp hp r actual(proj1 R)Ready);pose proof(proj2 Slot)as A;pose proof(proj2 Field)as B;rewrite A in B;now injection B).
subst actual;apply(Yg85 s base(record_offset spec)20 key hp r Ptr Slot R Bytes Al ltac:(lia)ltac:(lia)).
intros q sz c n[-> ->]Seg;specialize(Apart b len c n Own Seg);unfold YU in*;lia.
Qed.
End Qbad.
Module Qbae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbad Qnu QaR Qec Qa0 QaT Qbm.
Open Scope N_scope.
  Theorem YVb {F}(s:state 64 F)bs tx msg fence first ca: (exists owns,Y7 s bs tx msg fence first owns/\owns ca 24) ->aligned 3 ca ->Yb0 s bs tx ->Yfp s tx 8 20 ca/\Yfp s bs 72 20 ca.
Proof.
intros(owns& (hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&B&T&_&Group&_&Bounds) &Own)Al(Acc&Block).
destruct(Bounds ca 24 Own)as(_&_&End).
split.
- refine(YgUc s hp _ _ tx_rows fresh tx(Build_record_table 8 20 24 32)ca ca 24 Group _ T(or_introl eq_refl)Own(N.le_refl _) (N.le_refl _)End Al Acc Ptr).
intros r I;apply in_or_app;left;apply in_or_app;auto.
- refine(YgUc s hp _ _ _ old bs YaL ca ca 24 Group _ B _ Own(N.le_refl _) (N.le_refl _)End Al Block Ptr).
+intros r I;apply in_or_app;left;apply in_or_app;auto.
+apply in_or_app;right;now left.
Qed.
End Qbae.
Module QfZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qlu Qbae QbZ QZ Qwr QmG Q8c Qec QcF QYv Qnu QaJ QaR Qat QaT Qae QbE Qa0.
Open Scope N_scope.
  Definition Yci {F}(x:state 64 F)bs tx msg fence first ca:Prop:=aligned 3 ca/\w2n msg+176<=w2n ca/\ exists owns,Y7 x bs tx msg fence first owns/\owns ca 24.
Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>Yci z bs tx msg fence first ca).
Lemma YgUd pl rows n bo arr log builder:Yak x bs pl rows n bo arr tx log builder msg fence first ->Yn x ca ->aligned 3 ca -> (exists owns,Y7 y bs tx msg fence first owns/\owns ca 24) ->Key y.
Proof.
intros(hp&_&_&_&Hp&_&_&_&_&_&Mf&Fh&_)Ptr Al R.
pose proof(Ydo x ca hp Ptr Hp)as Eq;subst hp;split;[exact Al|split;[lia|exact R]].
Qed.
Lemma YTV:Yfz x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al&Low&owns&R&Own);destruct(Pass owns R)as(more&T&Grow).
split;[exact Al|split;[exact Low|exists more;exact(conj T(Grow ca 24 Own))]].
Qed.
Lemma Yca:Ycb x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al&Low&owns&R&Own);split;[exact Al|split;[exact Low|exists owns;auto]].
Qed.
Lemma YgUe:Key x ->~Ycv bs ca.
Proof.
intros(_&Low&owns& (hp&_&_&_&_&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&_&_&_&Bounds) &Own).
destruct(Bounds ca 24 Own)as(_&_&End);intros[A|[A _]];lia.
Qed.
Lemma YlJ:Key x ->Yb0 x bs tx ->Yfp x tx 8 20 ca/\Yfp x bs 72 20 ca.
Proof. intros(Al&_&R)Ix;exact(YVb x bs tx msg fence first ca R Al Ix). Qed.
  Lemma YgUf spec hp row:Key x ->List.In spec tx_rows ->record_key_size spec=20 ->Yl x tx(record_offset spec)=panSem.Word(Yo row) ->Yn x hp ->Ybl x hp row ->YLv hp row ca.
Proof.
intros(Al&_&owns& (top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&T&_&Group&_&Bounds) &Own)Member Size Slot H Ready.
pose proof(Ydo x hp top H Ptr)as Eq;subst top.
destruct(Ybv x tx tx_rows fresh spec T Member)as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R&Apart).
assert(Eq:row=actual)by(apply(Yba x hp hp row actual Ready R);pose proof(proj2 Field)as B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_&_&End).
refine(Yecq hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
End Keys.
End QfZ.
Module Qbaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaD QaB QbUQ QbaS QbUS QbaU QbUN QbUU QbUk QbUf QbUO QeA Qas QZ Qag QU QPU QQ9 Qvo Qap Qa6 QaE QQ Qct QbC QaJ QN Qat QH6 QHq QaT Qae Qa0 QcU QfZ Qaxa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panProps.
Import Parameters.
Lemma YgUg {F}(s:state 64 F)bs tx msg fence first hp outer target:Yci s bs tx msg fence first target ->Yl s tx 32=Word(Yo outer) ->Yn s hp ->YaT s hp outer ->YPd s hp outer target.
Proof.
intros Key Slot H Row;right.
exact(YgUf s bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer Key ltac:(cbn[tx_rows List.In];tauto)eq_refl Slot H(proj1 Row)).
Qed.
Theorem YgUh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:let builder:=BuilderKeyBuffer buf in mapped s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YHr s tx prior log kb address lo items hp outer registry count ->w2n log+YP<=w2n tx ->Yci s bs tx msg fence first target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->YHa s ->YH ev ->Ya9 s ev rec ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->Ya9 t ev rec/\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&_&TxEnd&FM&MF&FH&_).
assert(Room:w2n log+YP<=w2n hp)by lia.
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YTp outer active).
assert(Group:Ydn s hp owns(outer::(items++rest))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrZ _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yo outer<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))]. }
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yq6,s)=(None,u))in Sel.
destruct(YgHx s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro(YgUg s bs tx msg fence first hp outer target Low(proj2 Slot)H Ro)Table Addr Group Diff Bounds Log Sel)as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y90 k ->keeps_key k YdE Yq6=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
split.
2:{ intros watch High.
rewrite<-(YgUN s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgUM u t h log src kb ret(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(YgHs u t h log src kb ret ev rec(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr(YgHv s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[YFV evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(Yc5 _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yo r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yo r))s)in*.
assert(T:Ya u(strlit "inner")(Yo r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(YgUM u t hp log r kb ret M H Fit(YiZ s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(YgHs u t hp log r kb ret ev rec M H Fit(YiZ s u hp r eq_refl Tr)Far Room Fr(YrO s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qbaf.
Module Qbag.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QaD QI5 QbUX QbUe QbaV QbUk QbUj QbUf Qci QZ QU QPU QQ9 QJ2 Qvo Qaa QaE Qaxh QQ QcF Qajr QaJ QN Qau Qat QH6 Qb9j QaT Qae QbE Qkg Qa0 Qfu Qad QfZ Qbaf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgUi {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:mapped s ->YbN s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YHr s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->YgZ t/\Ygc s t tx msg.
Proof.
intros M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_&G&ND&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:forall stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy -> (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) -> (forall q b len a,List.In q active ->Yo q<>Yo outer ->YV q b len ->YD b len a ->memory t a=memory s a) ->YgZ t/\Ygc s t tx msg).
{ intros stop Pt Align Grow Keep Peer.
split;[exists stop;refine(conj Pt(conj _(conj(proj2 Grow)Align)));lia|].
split.
- unfold Yl;apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Pass:forall spec,call_mark spec ->Ygp s tx spec ->Ygp t tx spec).
{ intros spec Kind(h&r&Ph&ReadSlot&Tr).
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
exists stop,r;split;[exact Pt|split].
+assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;rewrite(Keep tx 72);[exact ReadSlot|left;right;split;reflexivity|right;lia|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Y0U t hp stop r);[|lia].
refine(Yfc s t hp r Tr D B _).
intros b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q active)by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite ReadSlot in Read;injection Read as Same.
pose proof(Yba s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as IdR;subst r.
refine(Peer q b len a I _ Seg Cell).
unfold active in ND;rewrite map_app in ND;pose proof(proj1(YOZ _ _ ND))as Dist;rewrite map_app in Dist.
exact(Yf3m s tx _ _ Tx(proj2(YOZ _ _ Dist))spec(Build_record_table 32 20 24 8)_ _ Member ltac:(cbn[tx_rows List.In];tauto)ltac:(destruct Kind as[->| ->];cbn;discriminate) (proj1 Binding)Slot). }
intros(A&C);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)C)). }
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YTp outer active).
assert(Group:Ydn s hp owns(outer::(items++rest))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrZ _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yo outer<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))]. }
assert(Width:Yaw outer=20).
{ destruct(Ybv _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yo outer=Yo q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl s tx 32=Word(Yo q))in Sq;congruence).
rewrite(Yba s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+destruct(YgIE s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro(YgUg s bs tx msg fence first hp outer target Created(proj2 Slot)H Ro)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrZ;auto.
+destruct(YgIE s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro(YgIK s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrZ;auto.
+destruct(YgUR s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrZ;auto.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yo r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Yba s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YTp r items).
assert(Group:Ydn s hp owns(r::(rest++active))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrZ _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yo r<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeJS s hp kb r Al Tr Earlier)as Q.
destruct(YgI0 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&Aln&Grow&Id&_&_&Gt&Keep&Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End Qbag.
Module Qbah.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QbYl QI5 QbUr QbNm QA1 Qup Qbag QbaO QbUf QFa QbUO Qas Qci QT QU Qan Qvo Qce QaE QS3 QQ QbF QtJ Qnz QbA4 Qac Qai QJ Qec Qab Qxy QY QajJ QaJ QaR QQ6 QN Qat QG QH6 QaT QdB QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YgUj input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->account_key_phase true s tx target ->Yfv s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YHa s ->YHa en) /\Ygc s en tx msg/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YHr en tx prior log kb address lo items hp outer registry count/\ evaluate(YrQ,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(Yc2 x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgIY input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ygc s after tx msg).
{ refine(YhC s account after tx msg(YgX s account tx msg Entry)_).
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Visit.
refine(proj2(YgQf bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first body s M _ account after target v At(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)) (account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Read)).
intros x y rv AtW Rm Wit.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(YyS input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)ltac:(lia)Nib Before Wit)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgQc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x y hp Rm(YWi input ctxt s0 k x y lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first nib rv D Where U P ltac:(lia)Rm ltac:(lia)Nib Before Wit)H Dom Be Keep). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgIF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YhC s after x tx msg Save(YgX after x tx msg E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YgUk {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->Yb0 s bs tx ->w2n addr+27<=w2n bs+80 ->account_key_phase true s tx addr/\Yfv s bs addr.
Proof.
intros R Floor Ix Early.
pose proof Ix as((hp&r&H&Slot&Row&Size) & (top&q&P&Cell&Tr&Width)).
pose proof R as(_&_&_&_&_&_&_&Order&_).
split;[right|exact(YgUH s bs pl rows n bo arr tx log builder msg fence first addr R(proj2 Ix) (or_introl Early))].
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor(Build_record_table 8 20 24 32)(Yo r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold Ydam,Ydal,YdBc;left;rewrite Size;lia.
Qed.
Theorem YgUl input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yb0 y bs tx ->(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->YgZ z/\Ygc y z tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Older Body Bound.
assert(Keys:account_key_phase true y tx target/\Yfv y bs target).
{ destruct Position as[Early|High].
- exact(YgUk y bs pl rows n bo arr tx log builder msg fence first target(YpV y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)High)|exact(conj(proj2 Iy)High)]. }
destruct Keys as(Phase&Block).
destruct(YgUj input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(YgUi en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v Me We Selected Before ltac:(lia)After A K T ltac:(right;destruct Position;[left;lia|now right])Update)as(Hf&Post).
split;[apply(Yb2f fin z);[now rewrite(f_equal(@globals 64 _)Frame:globals z=globals fin)|exact Hf]|].
exact(YhC y en z tx msg Save(YhC en fin z tx msg Post(YgX fin z tx msg Frame))).
Qed.
End Qbah.
Module Qbai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbq QT Qc6 QQ QD5 QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import QbIa QbVJ QJ.
Import ListNotations.
Definition YgUm:=Yfg9++List.map strlit["st_be32";"st_be64";"htab_has";"jset";"htab_new";"get_pre_state_account_optional";"get_account_optional"]++YX3.
Definition write_calls:=Eval vm_compute in fold_left YrI YgUm storage_seed.
Lemma YgJn:forallb write_calls YX3=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgUn {F}(x z:state 64 F)sp f args body ls rt v:mapped x ->List.In f YX3 ->Ym8 sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ym8 sp(globals z).
Proof.
intros M I0 Ptr(vs&_&Lk&_)Run.
rewrite(proj1 M)in Lk.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)YgUm storage_seed(Yfg8 sp))as Env.
exact(Env f(proj1(forallb_forall _ _)YgJn f I0)vs body ls rt Lk(dec_clock x)z v M Ptr Run).
Qed.
End Qbai.
Module Qbaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbVH QbVJ QbVm Qba2 QbVn Qh0 QT Qap QaK Qcf QaV Qbo QpI QQ QbF Qac QdF Qct Qaq QJ Qab Qaj Qfz QN SiteTracker.
Import QbVI Qbai QD5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma YgUo {F}(h x z:state 64 F)ev q r watch:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YFq q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaX r ->YNw ev watch ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:YmY(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qaj.YmY Qab.YmY];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(YgH _ NoCalls q Read x z r(Ydb _ _ _ _ C At)Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YwN _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
apply Away;destruct In as[<-|[]];cbn;auto 8.
Qed.
Theorem YgUp {F}(h t:state 64 F)ev rec r lower watch sp:Ym8 sp(globals h) ->mapped h ->YH ev ->YNw ev watch -> (forall site f args x body ls rt v z,List.In f YX3 ->lreach opcode h site x ->YJ site f args ->Ya9 x ev rec ->Ym8 sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya9 z ev rec/\memory z watch=memory x watch) ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Ya9 t ev rec/\memory t watch=memory h watch.
Proof.
intros Ptr M Fr Away Write Init Run Good Time.
set(P:=fun x:state 64 F=>Ym8 sp(globals x) /\Ya9 x ev rec/\memory x watch=memory h watch).
enough(P t)by exact(proj2 H).
refine(YEx opcode h P YFq YgJ9 M _ _ _ YgJA r t(conj Ptr(conj Init eq_refl))Run _).
- intros x y Mx Eq D B(Sx&St&Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(YiU x y ev rec Eq St)|now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L(Sx&Px&Old)Body Flow.
split;[rewrite(proj1(YgJB h x z ev q o(proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(YgJu h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px)|rewrite<-Old].
exact(YgUo h x z ev q o watch(proj1 M)(proj1 Px)Fr Check L Body Flow Away).
- intros site f args Check Here x body ls rt o z L(Sx&Px&Old)En Body Flow.
unfold P;rewrite<-Old.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgJ9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(YiU x z ev rec Eq Px)|now rewrite(f_equal fst Eq:memory z=memory x)].
+split;[rewrite(proj1(YU0 x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow));exact Sx|].
split;[|exact(YgTn x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow watch Away)].
exact(YgJt x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgJC f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(YgUn x z sp f args body ls rt v Mx W Sx En Body)|].
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End Qbaj.
Module Qbak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbVm Qba2 QbVo Qbaj QbIn QZ QT QwW Qaa Qap QgJ QaV QQ Qbe Qct Qaq QJ QN SiteTracker Qaz Qbz.
Import QD5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YgUq {F}(h t:state 64 F)ev rec r lower kb bs watch sp:Ym8 sp(globals h) ->YNw ev watch ->scratchStart<=w2n watch ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall site f args x body ls rt v z,List.In f YgJw ->lreach opcode h site x ->YJ site f args ->Ya9 x ev rec ->Ym8 sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya9 z ev rec/\memory z watch=memory x watch) ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Ya9 t ev rec/\memory t watch=memory h watch.
Proof.
intros Ptr Away High M Fr Key Fit Room Sk Write Init Run Good Time.
refine(YgUp h t ev rec r lower watch sp Ptr M Fr Away _ Init Run Good Time).
intros site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (Yeh x z(w2n kb)32 \/Yeh x z(w2n(YE bs))52) \/Ya9 z ev rec/\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(Yxe guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Ydb _ _ _ _(proj1 M)L)as C.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(YgJs x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yl;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qbak.
Module Qbal.
Import QbA0 Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QbVG Qju QI5 QbNn Qhe QbaB QbaA QMm QbNm QA1 Qup QbOB QbOf QbaM QbaO QbUy QbVJ QbUz QbaP QbaN QbV2 QFa QbOK QqS QbVj Qas QZ QT Qcu Qan Qvo Qap QaE Qzp QdJ QQ Qba QtJ Qac Qai Qaq QJ QbR Qec QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgUr input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->YgC h tx ->G h ->R h items ->Yb0 h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YJ site0(strlit "set_storage")args0 ->G x0/\R x0 items/\Yb0 x0 bs tx/\Ygc h x0 tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u/\R u items/\Yb0 u bs tx/\Ygc h u tx msg).
pose(RM:=Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgJp h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh(conj Ih(YgX h h tx msg eq_refl))))Run Time At0 Here0).
- intros x y Eq(Gx&Rx&Ix&Cx).
exact(conj(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx) (conj(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx) (conj(Yek x y bs tx Eq Ix)(YhC h x y tx msg Cx(YgX x y tx msg Eq))))).
- intros x y Mx Op(Gx&Rx&Ix&Cx).
pose proof(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy;split;[exact Gy|].
split;[exact(YzW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
+exact(YgJ8 x y bs pl rows n bo arr tx log builder msg fence first kb(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dm B(or_introl W)).
+pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(YhC h x y tx msg Cx(YgNO x y bs pl rows n bo arr tx log builder msg fence first hp(RM x Gx)(RM y Gy)H Dm B _)).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z Split At Here(Gx&Rx&Ix&Cx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(Yb0 x bs tx ->Yb0 z bs tx) ->Ygc h z tx msg ->Inv z)by(intros((A&B) &F)C;exact(conj A(conj B(conj(F Ix)C)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
destruct(YHi h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Yfx4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
refine(YgJ8 x z bs pl rows n bo arr tx log builder msg fence first kb(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
refine(YhC h x z tx msg Cx _).
pose proof(RM x Gx)as(cursor&_&_&_&H&_&Lim0&_).
destruct Eff as[S|[W|W]].
+apply(YgNO x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros ptr A B;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
+apply(YgNO x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros;apply W;right;lia.
+exact(YgU2 x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
+apply Keep.
*destruct(proj2(YgIs head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(conj Post Iwarm).
*exact(proj1(proj2(YgUF h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))x site args p ls rt v z At Here En Body).
+apply Keep.
*exact(YgUJ input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YCX pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(YgUG input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto) (proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+destruct(YgUI input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj A(conj B(conj Iz Cz))).
Qed.
End Qbal.
Module Qbam.
Import QbA0 QnM Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Q6z QbVK QD4 Qju QI5 Qhe QbaQ QbaA QbaR Qzk QbNm QyT QbUN Qba7 QA1 Qup QbaW Qbah QbOf QbUv QbUw Qba2 QbaP QbV2 QbVf QbUf QbV3 QbOO Qbak Qbal QFa QbOK QbFj QqS QbUO Qh0 Qas QZ QT Qag QU QZl QgH QdX FirstDirectRows QRA QwW QazB QazA Qan Qvo QaF Qap QaG Qzs QgJ QaE Qaxd QaV QdJ QQ Qbc QtJ Qnz QbA4 Qac Qai Qay Qct Qaf Qc4 QJ QaU QbR Qec Qab Qaj Qgz QY Qaxc QN QJ8 SiteTracker QG Qao Qaz Qbz QfP QdZ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Lemma sstore_route:exists n,Ygr(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YgUs {F} main(start a out:state 64 F)ev rec watch:reached main start Yz a ->eval a Yar=Some(ValWord(n2w 85)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yfq ev rec watch -> (forall h y r,reached main start(Yh guestFn_op_sstore)h ->Yj h=Yj a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->Ya9 y ev rec/\memory y watch=memory h watch) ->evaluate(Yz,a)=(None,out) ->YF out ev/\memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=Ya2 a(n2w 85)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yj y=Yj x ->Ya9 x ev rec/\memory x watch=memory a watch ->Ya9 y ev rec/\memory y watch=memory a watch).
{ intros x y SF(St&Mem);split;[exact(YiU x y ev rec(f_equal(@Yx _)SF)St)|].
now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->Ya9 z ev rec/\memory z watch=memory a watch).
2:{ destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as((V&_) &Equal);exact(conj V Equal).
- destruct(Transfer z _ Run eq_refl)as((Ev&Cur&Empty&_) &Az).
pose proof(YI _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Act)as(Keys&Keep2).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ev|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
Theorem YgUt input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YgC s tx ->Yb0 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yst ev cm kb ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg cache ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YNw ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Yfq ev rec watch ->YF t ev/\memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YgUs main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:YbG h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(YjX input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(ArgsKeys:forall x,Yj x=Yj s ->YbG h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yb0 x bs tx ->account_key_phase true x tx target/\Yfv x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YgUk x bs pl rows n bo arr tx log builder msg fence first target(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx) (proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(Yek s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgUq h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Y8 _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgIs h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(YfxY x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))Fr Px Tables(Sk _ _(Y8 _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Y8 _ _ _ _ At))Order Call watch High).
- destruct(YgIt h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YZy h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgHm input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(YrO x c ev rec eq_refl Px) (Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yi7 x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgTx input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yi7 x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- assert(Ix:Yb0 x bs tx).
{ destruct(YOl h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgJE h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Yqv u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Ch Gh Rh(Yek s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(Yek end0 x bs tx Close).
exact(proj2(YgUJ input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgUK input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Ypg s h ws bs Eq Placed)Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
- destruct(YgUr input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Position PW(Ypg s h ws bs Eq Placed)Loc(proj2(YgX s h tx msg Eq)Marks)Gh Rh(Yek s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix&_).
destruct(YRS h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(Yc2 x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target/\Yfv c bs target).
{ pose proof(Yek x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YgUk c bs pl rows n bo arr tx log builder msg fence first target(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc) (proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase&Block).
destruct(YgUL input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YCQ c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgIF h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgUS en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(destruct Position;[left;lia|now right])A K T(WidthLookup(WidthQuery(YgHn x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Fr(YrO mid en ev rec Frame(KeepQuery ev rec Fr(YrO x c ev rec eq_refl Px)))Update)as(St&Words).
split;[exact(YrO fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qbam.
Module Qban.
Import QbA0 Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QbVK Qju QI5 Qhe QbYc QbaA QbNm QA1 Qup Qbah QbOf QbUv QbaM QbaO QbUw QbVJ QbaP QbaN QbV2 QbVf Qbal QFa QbOK QqS Qh0 Qas Qci QZ QT Qan Qvo Qap Qce QaE QaV QdJ QQ Qba QtJ Qac Qai QJ QbR Qec Qab QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgUu input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->YgC h tx ->G h ->R h items ->Yb0 h bs tx ->w2n tx+72<=w2n address ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->YgZ t/\Ygc h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Range:forall y,G y ->YgZ y).
{ intros y Gy;pose proof(RM y Gy)as(hp&_&_&_&H&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
exists hp;split;[exact H|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
pose proof(proj2(YgUF h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))as(Warm&Prefix).
refine(YgJD h t ev(fun u=>YgZ u/\Ygc h u tx msg)r lower M Ev Fr _ _(conj(Range h Gh)(YgX h h tx msg eq_refl))Run Good Time).
- intros x y Mx(Gl&Dom&Byte&W) (Hx&Cx).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
split;[apply(Yb2f x y);[now rewrite Gl|exact Hx]|].
exact(YhC h x y tx msg Cx(YgQF x y tx msg ltac:(lia)ltac:(lia)Hx Dom Byte ltac:(now rewrite Gl)W)).
- intros site f args x p ls rt v z In At Here(Hx&Cx)En Body Bound.
cbn[YX3 List.map List.In]in In.
assert(Split:(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage")by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto 8).
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+destruct(Prefix x site f args p ls rt v z At Here Allowed En Body)as(Post&Gl).
split;[apply(Yb2f x z);[now rewrite Gl|exact Hx]|exact Post].
+split.
*destruct(proj2(YgIs head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(Range z(proj1 Post)).
*exact(Warm x site args p ls rt v z At Here En Body).
+split.
*apply(Range z);exact(proj1(proj1(YgUJ input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YCX pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound))).
*exact(YgUG input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto) (proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+assert(Ix:Yb0 x bs tx).
{ destruct(YOl h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgJE head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache Yqv u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(Yek end0 x bs tx Close).
exact(proj2(YgUJ input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YCX pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
destruct(YgUI input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj(Range z A)Cz).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YRS h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgUr input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as(Gx&R0&Ix&_).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Site.
pose proof(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YCQ y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(Yek x y bs tx eq_refl Ix)as Iy.
pose proof(YgUl input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr KeyArg Older Body Bound)as Post.
exact(conj(proj1 Post)(YhC h x z tx msg Cx(YhC x y z tx msg(YgX x y tx msg eq_refl)(proj2 Post)))).
Qed.
End Qban.
Module Qbao.
Import QnM Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Qjr QD4 QI5 QbaA Qzk QyT QbX9 QA1 Qup QbYd Qban QFa QE5 QqS Qas QZ QT Qag QZl QeY QRA QazB QazA Qan QaF Qap Qzs QaE Qf8 Qaxd QdJ QQ QbA4 Qac Qai Qaf Qc4 QJ QaU Qec Qaj QY Qaxc QN SiteTracker QG Qaz Qbz QdZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgUv input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yz8 s ev msg bs ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->YgC s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Ygc s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgU0 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Lookup).
pose proof(proj2(Ygo s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(YgQH main sys s t ev rec tx msg(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(YjX input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:YbG h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:YgC h tx)by(exact(proj2(YgX s h tx msg Eq)Marks)).
destruct(YgUu input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Y8 _ _ _ _ A))Safe Ptr Cell(Yi7 s h bs target Eq Account)Ch Sep Position PW(Ypg s h ws bs Eq Placed)Location Hm HereG(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (Yek s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as(Range&Records).
exact(conj(YhC s h y tx msg(YgX s h tx msg Eq)Records)Range).
Qed.
End Qbao.
Module Qbap.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QI5 Qbam QbaA Qzk QbX9 QA1 Qbao QE5 QqS Qas QZ QT QZl QdX QeY Qan QaF Qaa Qap QaG QaE Qf8 QdJ QQ Qai QJ QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgUw input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yz8 s ev msg bs ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->YgC s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Ygc s t tx msg/\YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call.
split;[exact(YgUv input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call)|].
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgU0 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Lookup).
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->YF t ev/\memory t x=memory s x).
2:{ destruct(Watch _(or_introl eq_refl))as(A&W);exact(conj A(conj W(fun x H=>proj2(Watch x(or_intror H))))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(YcS s ev rec Sx)as Lo.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(YgUt input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache x D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL GapK After O BA LowF Marks(proj2(proj2 Ix))Fr Gap Live R K Safe Ptr Cell Position Work PW Placed Location Prefix Sep Rows Gs Fetch Call _ ltac:(lia)ltac:(lia)Hd).
intros i I;apply Ne;cbn in I;lia.
Qed.
End Qbap.
Module Qbaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbNa Qzk QxI QbNX QbZE Qov QbNW QbIy QbIz QbIx QT Qag QZl QgH QdX QeY QRA QazB QazA QaF Qap QazD Qzs Qaxd QaV Qx8 Qfp QdJ QQ Qbc Qac Qai Qay Qaf Qc4 QJ QaU Qab QY Qaxc QN QG Qao Qkh Qvx QfP.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YgUx input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Yna ev rec watch ->w2n rec<=w2n watch ->Yfq ev rec watch ->cellP s ev rec watch(memory s watch) ->memory t watch=memory s watch.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Class High Hand Initial.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YQK main sys s t _ _ _ sload_route Fn Path Fetch Ms Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 84)))).
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgEg start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(Yfvf input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfvK start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YfhW start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>YfhZ input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfvH input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfhU input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
set(en:=Ya2 s(n2w 84)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec watch(memory s watch)).
{ intros z r Eval Good.
refine(YAT en z _ _ _(fun x=>cellP x ev rec watch(memory s watch))r sload_route(Yx4 _ _ Fn)eq_refl Ms(fun x y=>cellP_data x y ev rec watch(memory s watch))_ Eval Good).
intros u o B0 Flow.
refine(YgRw h u bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o watch Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi _ Order Frames Live B0 Flow Class High Initial).
intros p u0 At;exact(proj2(All p u0(reached_trans _ _ _ _ _ _ Body At))). }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w(84))kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Act)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 watch Hand);exact Az.
Qed.
End Qbaq.
Module Qbar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcD Qov QE5 Qas QZ QZl QeR Qab QN Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Lemma layout_head_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:FLOOKUP(globals s)YeE=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YPa start(Yj s)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Key(ws&item&L&Work&_&Placed&Loc&Prefix&Gap&_)k H.
change(FLOOKUP(globals s)YeE=Some(ValWord k))in H.
rewrite Key in H;injection H as<-.
exists ws,item;split;[exact Work|split;[|]].
2: { destruct Prefix as(Live&Clear&Buf&hp&old&fresh&warm&Lay&Sep).
split;[exact(Ypm s(Yj s)ws item Live eq_refl eq_refl eq_refl)|].
split;[exact Clear|split;[exact Buf|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Lay as(P&Al&Lim&_).
exact(Ysg s(Yj s)bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay P Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros b len[(-> & ->)|Seg].
- destruct Placed as(_&_&_&tab&_&_&_&_&Ptr&Bound&_).
destruct Prefix as((_&_&_&_&_&_& (_&Slot) &_&Span&_) &_).
unfold Yl in Slot;rewrite Slot in Ptr;injection Ptr as<-;left;lia.
- pose proof(Gap bs 80 b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in*;tauto.
Qed.
End Qbar.
Module Qbas.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QI5 QbYc Qci QT QU QgH QaF Qap Qce QaV QQ Qbc Qay Qct QJ Qab Qaj QtD Qgz QN QJ8 Qao.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma linked_dispatch {F} main(start a out:state 64 F)ev rec op tx msg:List.In op YDf ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->let Q:=fun y=>Ygc a y tx msg/\YgZ y/\Ya9 y ev rec in(forall h y r,reached main start(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->Q y) ->evaluate(Yz,a)=(None,out) ->Ygc a out tx msg.
Proof.
intros Byte Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(I&R&St).
split;[exact(YhC a x y tx msg I(YgX x y tx msg SF))|].
split;[apply(Yb2f x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
exact(YiU x y ev rec(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz&Range&Ez&Cz&Bz&Sz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(YhC a z out tx msg Qz _).
refine(YhC z u out tx msg _(YgX u out tx msg End)).
refine(YgQF z u tx msg Tx Msg Range D B _ _).
+apply Keys;cbn;tauto.
+intros loc Hi;apply Words;lia.
Qed.
End Qbas.
Module Qbat.
Import Qca QQV QbaJ QCJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QD4 Qju QI5 QMm QbIl QbO8 QbIm QbaK QbIn QbaL Qas QT Qa4 Qx5 QwW QD2 Qaa Qap QgJ QdG QdJ QQ Qba QnJ Qbe QtJ QbA4 Qac Qkr Qaq QJ Qab QN Qat SiteTracker Qaz Qbz QdB Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)).
Hypothesis Order:Yaj bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.
Local Abbreviation Cx:=(fun x:state 64 F=>YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YgUy(x y:state 64 F)site f args body ls rt v:lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YIj f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->Cx x ->YbF x msg ->Yb7 x tx ->FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\ Ygc x y tx msg/\YbF y msg/\Yb7 y tx/\ (forall addr,Yfv x bs addr ->Yfv y bs addr) /\Cx y.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Fields.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YIj in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Y8S h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
split;[exact(eq_trans(YbU(strlit "ev")_(YbM _ 8)_ warm_ev c y _ C Run)Ex)|].
destruct(YgUE c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb Mx Fr Ex Sx(Yi5 x c fl ev a' b' eq_refl Car)L Order(YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Warm Fields Run)as(Keep&Wy&Fy&Key&Cy).
exact(conj(YhC x c y tx msg(YgX x c tx msg eq_refl)Keep) (conj Wy(conj Fy(conj(fun addr K=>Key addr(Yi7 x c bs addr eq_refl K))Cy)))). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/Yeh x y(w2n kb)32 \/Yeh x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YSx x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxe guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe c y v(YE bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En QD2.charge_lookup)as ->.
destruct(YKq c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
exact(YgUD x y bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cache Warm Fields Gl D B W).
Qed.
Theorem YgUz(x:state 64 F)site fn args: (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Cx h ->YbF h msg ->Yb7 h tx ->lreach(Yh guestFn_op_sload)h site x ->YJ site fn args ->(YIj fn=true \/fn=strlit "get_storage") ->Ygc h x tx msg/\YbF x msg/\Yb7 x tx/\Cx x/\ (forall addr,Yfv h bs addr ->Yfv x bs addr).
Proof.
intros All Ch Wh Fh At Here AllowedSite.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Ygc h u tx msg/\ YbF u msg/\Yb7 u tx/\Cx u/\ forall addr,Yfv h bs addr ->Yfv u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(E&R&W&Fld&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(YhC h u z tx msg R(YgX u z tx msg Eq))|].
split;[change(YbF(Yj z)msg);rewrite Eq;exact W|].
split;[change(Yb7(Yj z)tx);rewrite Eq;exact Fld|].
split;[exact(YcV u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yi7 u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(YgX h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
assert(Calls:YlE(Yh guestFn_op_sload)h P YIj).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Ru&Wu&Fu&Cu&K).
destruct(YgUy u z q f argv bdy ls rt v Visit Call Allowed En Run E(All q u Visit)Cu Wu Fu)as(Ez&Rz&Wz&Fz&Kz&Cz).
apply(Move z(Yj z)eq_refl).
exact(conj Ez(conj(YhC h u z tx msg Ru Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))). }
assert(End:P(Yj x)).
{ destruct AllowedSite as[AllowedSite| ->].
2:{ exact(proj1(Yfx0 h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Calls At Here)). }
set(cut:=fun p=>forallb(fun q=>negb(YNX fn q))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut YIj(Yh guestFn_op_sload)=true).
{ unfold cut;apply existsb_exists in AllowedSite as(g&In&E);apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
destruct(YgUC(Yh guestFn_op_sload)h P(proj1 M)cut YIj Calls Test(Move h(Yj h)eq_refl Initial)site x At)as[End|(p&y&Hit&Tail)];[exact End|exfalso;exact(Yjh _ _ _ _ _ _ Hit Tail Here)]. }
destruct(Move(Yj x)x eq_refl End)as(_&Rx&Wx&Fx&Cache&Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cache Kx)))).
Qed.
End Prelude.
End Qbat.
Module Qbau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import panLang.
Import Qfa Qbf QD4 Qju QI5 QbYc QbaG QbaA QbXa Qtq Qzk QbO7 QbO8 Qbat QbIr QbOJ QbaK QbIn QqS Qh0 Qci QZ QT Qaw Qan Qap Qce QhB QaV QdG QdJ QQ QbF Qba QnJ Qzo Qf2 QtJ QbA4 Qac Qai QdF Qct Qaq QJ QbR Qaj QY QN Qat SiteTracker QG QMy Qaz Qbz QdB QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgV0 input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Qat.Yau(fun base len=>(base=tx/\len=72) \/(base=msg/\len=176))cache ->YbF h msg ->Yb7 h tx ->YgC h tx ->w2n rec+104<=w2n ev ->Yiq h ev rec ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->Ygc h t tx msg/\YgZ t/\Ya9 t ev rec.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache Sep Warm Fields Marks Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfhH h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
pose proof(proj1 Links)as(hp&_&_&_&HeadHp&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
assert(Range:YgZ h).
{ exists hp;split;[exact HeadHp|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
set(Q:=fun y=>Ygc h y tx msg/\YgZ y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Keep&Hp).
split;[refine(YhC h x y tx msg Keep _)|apply(Yb2f x y);[now rewrite(f_equal snd Eq:globals y=globals x)|exact Hp]].
split;[unfold Yl;now rewrite(f_equal fst Eq:memory y=memory x)|exact(YgNJ x y tx Eq Dom Byte)]. }
assert(Post:Q t);[|exact(conj(proj1 Post)(conj(proj2 Post)(proj1(proj1 Bank))))].
refine(Y1j(Yh guestFn_op_sload)h Q Move YP8 _ M sload_checked r t(conj(YgX h h tx msg eq_refl)Range)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Pre&Hx)En Body Flow.
pose proof(Y8 _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Early:YIj f=true \/f=strlit "get_storage" ->Ygc h x tx msg/\YbF x msg/\Yb7 x tx/\ YbV x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yfv h bs addr ->Yfv x bs addr)).
{ exact(YgUz h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x site f args(fun q u L=>All q u(Y8 _ _ _ _ L))Cache Warm Fields Visit Here). }
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Enter))as Root.
pose proof(Qaw.Yaa _ _ _ D)as Base.
assert(PostHeap:Yb2d 0 body(set_locals ls(dec_clock x))).
{ destruct(Yb2y _ _ _ _ _ _ _ Here En(proj1 Mx))as[SafeBody|Writer].
- exact(YxZ QG.entry_call start 0(proj1 Map)Base(Yxd start Map Base) (body,set_locals ls(dec_clock x))Root SafeBody).
- exact(Yb30 QG.entry_call start 0(proj1 Map)Base(Yxd start Map Base)_ _ _ _(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit At))Writer). }
refine(PostHeap _ _ Body _(N.le_0_l _)Hx).
destruct o as[[]|];exact Logic.I||contradiction. }
refine(YhC h x z tx msg Pre _).
unfold YP8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
exact(YgQF x z tx msg ltac:(lia)ltac:(lia)Hx Dom Byte(Keys(strlit "heap_ptr")ltac:(cbn;tauto))LowW).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[unfold Yl;now rewrite(f_equal fst Eq:memory z=memory x)|exact(YgNJ x z tx Eq Dom Byte)].
- apply bool_decide_spec in Ch;subst f.
destruct(Early(or_introl eq_refl))as(_&Wx&Fx&Cx&_).
destruct(Yxe guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb ltac:(lia)Visit Here En Body Flow)as(Gl&Words).
exact(proj1(YgUD x z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 ltac:(lia)Order Cx Wx Fx Gl Dom Byte(or_intror(or_introl Words)))).
- apply bool_decide_spec in Ch.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+destruct(Early(or_intror eq_refl))as(_&Wx&Fx&Cx&Keys).
pose proof(proj2(Yfx0 h x(fun _=>True)site args(proj1 M)Logic.I ltac:(unfold QdG.YlE;intros;exact Logic.I)Visit Here))as Shape;subst site.
pose proof(YgU1 h x ev cm target kb M Fr Ev Kb ltac:(lia)Safe Ptr Cell Visit)as T.
destruct(YfxN x target args body ls rt(proj1 Mx)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
refine(YhC x c z tx msg(YgX x c tx msg eq_refl)_).
exact(YgU7 input ctxt s0 k sys c z bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Enter)U P Sponge PL Nib Work(YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr(Yi7 x c bs target eq_refl(Keys target Key)) (All _ _ At)Order Fx(YgNJ x c tx eq_refl eq_refl eq_refl(proj2 Pre Marks))Body ltac:(lia)).
+assert(Allowed:YIj f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Early(or_introl Allowed))as(_&Wx&Fx&Cx&_).
exact(proj1(proj2(YgUy h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x z site f args body ls rt v Visit Here Allowed En Body(proj1 Current) (All _ _ At)Cx Wx Fx))).
Qed.
End Qbau.
Module Qbav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Qjr QbNa QD4 QI5 Qbas QbaA Qzk QbX9 QbNX Qov Qbar Qbau QE5 QqS QbNW QbIy QbIz QbIx Qas QZ QT Qag QZl QeY QRA QazB QazA Qan QaF Qap Qzs Qf8 Qaxd QdJ QQ QnJ QbA4 Qac Qai Qaf Qc4 QJ QaU Qab Qaj QY Qaxc QN QG Qaz Qbz QdB QdZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgV1 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yz8 s ev msg bs ->Yb7 s tx ->YbF s msg ->YgC s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Ygc s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
destruct Layout as(ws&cache&items&Work&_&_&_&Prefix&Sep&_).
destruct(YgU0 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Lookup).
pose proof(proj2(Ygo s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(linked_dispatch main sys s t ev rec 84 tx msg ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(YgEg start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 ltac:(lia) (Sk _ _(reached_root _ _))Order ltac:(rewrite Eq;exact Head))as Entry.
pose proof(Yfvf input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfvK start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YfhW start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>YfhZ input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfvH input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfhU input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Hw:YbF h msg)by(change(YbF(Yj h)msg);rewrite Eq;exact Warm).
assert(Hf:Yb7 h tx)by(change(Yb7(Yj h)tx);rewrite Eq;exact Fields).
assert(Hm:YgC h tx)by(exact(proj2(YgX s h tx msg Eq)Marks)).
destruct(YgV0 input ctxt s0 k lower sys h y bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL Sk Safe Ptr Cell(Yi7 s h bs target Eq Account)Ch ltac:(intros base len c count[A|A]Seg;apply(Sep base len c count);tauto)Hw Hf Hm Gap Stack Frames Eval Good End)as(Records&Range&Startup).
exact(conj(YhC s h y tx msg(YgX s h tx msg Eq)Records)(conj Range Startup)).
Qed.
End Qbav.
Module Qbaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QI5 Qzk QbX9 Qov Qbaq Qbar Qbav QE5 QqS Qas QZ QT QZl QdX QeY Qan QaF Qaa Qap QaG Qf8 Qfp QdJ QQ QnJ Qai QJ QN QG Qkh QdB QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgV2 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yz8 s ev msg bs ->Yb7 s tx ->YbF s msg ->YgC s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Ygc s t tx msg/\YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
split;[exact(YgV1 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb D M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call)|].
pose proof(YgEh input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call)as((StackT&_) &_).
split;[exact(proj1(proj1 StackT))|].
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->memory t x=memory s x).
2:{ exact(conj(Watch _(or_introl eq_refl))(fun x H=>Watch x(or_intror H))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(YcS s ev rec Sx)as Lo.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yna ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YgUx input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End Qbaw.
Module Qbax.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QiD QbZB QbIS QMm Qas QU QbD QaV QAB QQ Qac Qon Qe0 QJ Qab Qaj QN QdU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgV3 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r:arithmetic_reader 5 f=true ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yah r ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgRo s t ev/\YlR s t) /\(Yad s ev ->Yad t ev) \/exists u last w,reached body start q u/\mapped u/\Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (YgRo s u ev/\YlR s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y61 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(Yfez s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:YgRo s z ev).
{ refine(reader_invocation body start(fun u=>YgRo s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Ygj o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(Yfey s z t Ft Heap)]|]]].
2:{ destruct(YAW s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yem s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in*.
destruct(YAW s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yem s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:Yzo s u key f es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YVk _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(Ygj o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.
Lemma YgV4 {F}(s t u:state 64 F)ev:YgRo s t ev ->YgRo t u ev ->YgRo s u ev.
Proof. intros A B x H;exact(eq_trans(B x H)(A x H)). Qed.
Theorem YgV5 {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:mapped h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgRo h t ev/\YlR h t) /\Yad t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(YgRo h u ev/\YlR h u) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgRo h t ev/\YlR h t) /\Yad t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(YgRo h u ev/\YlR h u) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last).
change(Post t).
assert(Back:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Frame[(Fin& (K&H) &Bt)|(u&last&c&A&M&Buf&I&K&D&C&E&Eq)].
- left;split;[exact(Ygj h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(Yad(Yj y)ev);rewrite Frame;exact Bt].
split;[|exact(Yfey h x y Frame H)].
intros i Off;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:YlR h h)by(repeat split;intros;reflexivity).
assert(G0:YgRo h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YgRp _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&H) &Bt)|(u1&l1&v1&S1&M1&B1& (K1&H1) &Keep1&L1&R1&F1)];[left;exact(conj Done(conj(conj(YgV4 h h _ ev G0 K)(YPy h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(YgV4 h h u1 ev G0 K1)as G1.
pose proof(YPy h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YgRr _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&H2) &Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YgV4 h u1 u2 ev G1 K2)as G2.
pose proof(YPy h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YgRp _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&H) &Bt)|(u3&l3&v3&S3&M3&B3& (K3&H3) &Keep3&L3&R3&F3)];[left;exact(conj Done(conj(conj(YgV4 h u2 _ ev G2 K)(YPy h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(YgV4 h u2 u3 ev G2 K3)as G3.
pose proof(YPy h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YgRp _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)as[(Done& (K&H) &Bt)|(u4&l4&v4&S4&M4&B4& (K4&H4) &Keep4&L4&R4&F4)];[left;exact(conj Done(conj(conj(YgV4 h u3 _ ev G3 K)(YPy h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(YgV4 h u3 u4 ev G3 K4)as G4.
pose proof(YPy h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YgRp _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)as[(Done& (K&H) &Bt)|(u5&l5&v5&S5&M5&B5& (K5&H5) &Keep5&L5&R5&F5)];[left;exact(conj Done(conj(conj(YgV4 h u4 _ ev G4 K)(YPy h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(YgV4 h u4 u5 ev G4 K5)as G5.
pose proof(YPy h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YgV3 _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Good)as[(Done& (K&H) &Bt)|(u6&l6&v6&S6&M6&B6& (K6&H6) &Keep6&L6&R6&F6)];[left;exact(conj Done(conj(conj(YgV4 h u5 _ ev G5 K)(YPy h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(YgV4 h u5 u6 ev G5 K6)as G6.
pose proof(YPy h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YgV3 _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Good)as[(Done& (K&H) &Bt)|(u7&l7&v7&S7&M7&B7& (K7&H7) &Keep7&L7&R7&F7)];[left;exact(conj Done(conj(conj(YgV4 h u6 _ ev G6 K)(YPy h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(YgV4 h u6 u7 ev G6 K7)as G7.
pose proof(YPy h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YgV3 _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Good)as[(Done& (K&H) &Bt)|(u8&l8&v8&S8&M8&B8& (K8&H8) &Keep8&L8&R8&F8)];[left;exact(conj Done(conj(conj(YgV4 h u7 _ ev G7 K)(YPy h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(YgV4 h u7 u8 ev G7 K8)as G8.
pose proof(YPy h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YgRq _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)as[(Done& (K&H) &Bt)|(u9&l9&v9&S9&M9&B9& (K9&H9) &Keep9&L9&R9&F9)];[left;exact(conj Done(conj(conj(YgV4 h u8 _ ev G8 K)(YPy h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(YgV4 h u8 u9 ev G8 K9)as G9.
pose proof(YPy h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YgV3 _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Good)as[(Done& (K&H) &Bt)|(u10&l10&v10&S10&M10&B10& (K10&H10) &Keep10&L10&R10&F10)];[left;exact(conj Done(conj(conj(YgV4 h u9 _ ev G9 K)(YPy h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(YgV4 h u9 u10 ev G9 K10)as G10.
pose proof(YPy h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qbax.
Module Qbay.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD Qlu QbZD Q7y QbIR QXo Qbax QCm QHe QbIM QbX8 Qs6 Qas Qgu QZ QT QU Qaw Qco Qaa Qc0 QbD Qah QrX QaV Qfp Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qbj QY QkB QN Qat QG QcU Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgV6 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "acc")c ->evaluate(YGx,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(YgEu en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
Theorem YgV7 input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ye0 ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ylt h t bs tx msg fence first ev rec addr \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ylt h u bs tx msg fence first ev rec addr/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Clear Lo Cell Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Zero:Yfz h h bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof Clear as(Cls&Unt&Rx&_).
destruct(YgV5 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|split].
- exact(YXI h h t _ _ _ _ _ H Zero).
- exact(YgRt h t ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 Done))))K). }
assert(W3:Ylt h u3 bs tx msg fence first ev rec addr).
{ split;[exact(YXI h h u3 _ _ _ _ _ H3 Zero)|].
exact(YgRt h u3 ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 B3))))K3). }
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(watch_frame h l3 t _ _ _ _ _ _ _ _ F3(watch_stack Ye7 h u3 l3 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Lf W3)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(watch_stack Ye7 h u3 u4 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Logic.I W3)as W4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Ye7 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgMZ u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Reg5.
pose proof(YgV6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as High.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ytd Ye7 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[exact(Yrd h u4 u5 _ _ _ _ _(proj1 W4)Reg5)|].
apply(YOS u4 u5 ev rec addr _ Fr Gap Rx(proj2 W4)(proj1(proj1 I5))).
intros x A;apply High;change(w2n Yy)with scratchStart;lia.
Qed.
End Qbay.
Module Qbaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD Qlu Q7y QEu Qas QT QU Qb1 QbIO QbIP Qan Qah QaE Qf8 Qul QQ QbF Qba Qac Qai QJ Qec QgY Qab QY QaJ QN QG Qaz Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgV8 input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YaE ex ev rec ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Yfz ex ef bs tx msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj1(YgMW input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) (YeG ex en ev rec eq_refl Prefix)RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:Yfz ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(Yrd ex en z _ _ _ _ _(YvD ex ex en _ _ _ _ _ eq_refl R0)CacheZ)as PostZ.
destruct(YffF input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YvD ex last1 ef bs tx msg fence first Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygz en2 tx(YE bs))by exact(Yj5 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YgQC en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(Yrd ex en2 z2 _ _ _ _ _(YvD ex z en2 _ _ _ _ _ eq_refl PostZ)Keep)as Cache2.
apply(YvD ex last2 last1 bs tx msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(YvD ex u2 last2 bs tx msg fence first Final(YvD ex z2 u2 bs tx msg fence first eq_refl Cache2)).
Qed.
End Qbaz.
Module Qbb0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qlu QbZD QXo Qbay QbIX QbTO QCm QbIQ QbZC Qbaz Qas QT QU QoG Qi9 Qan Qaa QbD Qah QaE QaV Qfp QQ Qba Qbu Qac Qai QJ QaU Qab Qaj Qbj QY QN QbHQ QG QdU Qaz Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgV9 input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ye0 ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ylt h t bs tx msg fence first ev rec addr \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAi u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ylt h u bs tx msg fence first ev rec addr/\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Clear Lo Cell Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgV7 input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgMc start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgV8 input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After(proj1(proj1(proj1(proj2 Ben))))RM CodeCache Idx Order Kaddr Hi Fit Body)as RegZ.
pose proof(YgRs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D(reached_trans _ _ _ _ _ _ Sys CodeSite)U P(N.le_trans _ _ _ Time Ct)Sponge N(proj1(proj2 Ben))RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfdV input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
assert(WatchZ:Ylt h z bs tx msg fence first ev rec addr).
{ split;[exact(Yrd h en z _ _ _ _ _(proj1 WatchEn)RegZ)|].
exact(YOS en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn) (proj1(proj1(proj1(proj2 Bz))))HighZ). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygj h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|]]].
exact(conj(watch_frame h z u _ _ _ _ _ _ _ _ eq_refl WatchZ)(conj Tail(eq_trans F Ft))).
Qed.
End Qbb0.
Module Qbb1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbZD Q7y QbIR QXo QCm Q7W QbWp QrV QbDm Qgu QT Ql5 QbIY QbD QaV Qfp Qbo Qj6 QQ Qbu Qfx Qac Qct Qaq QJ QbK Qaj QN Qkc QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgVA {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r addr:Ye0 ev rec addr ->Ylt h x bs tx msg fence first ev rec addr ->panSem.code x=Yi ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\Ylt h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfO7 x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
split;[exact(YXI h x z _ _ _ _ _(conj G(conj D(conj B Low))) (proj1 Watch))|].
exact(YOS x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 Watch) (proj1(proj1(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)))High). }
split;[exact N|split;[exact(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YVZ x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgVB {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r addr:Ye0 ev rec addr ->Ylt h x bs tx msg fence first ev rec addr ->mapped x ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->Ya9 z ev rec/\Ylt h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\Ylt h u bs tx msg fence first ev rec addr).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);split;[exact(Y61 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yem s t ev E Fp)|split].
- exact(YXI h s t _ _ _ _ _(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) (proj1 G)).
- exact(cellP_data s t ev rec addr _ E(proj2 G)). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgVA u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o addr Clear K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Logic.I)as(I&_&K).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YOx h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(watch_stack copy_pc h y z ev rec 3 r _ _ _ _ _ addr CheckPC My Fr Gap Clear R Lf K).
Qed.
End Qbb1.
Module Qbb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD Qlu Q7y Qbb0 QbTT QbTU QCm Q7W QbWp Qbb1 QT QU Qkq QgH QdX Qan QaF QaG QbD Qah QrX QaE QaV Qfp QtB QdJ QdE QQ Qba Qbu Qbc QeU Qx7 Qac Qai Qay Qaq QJ QaU Qab Qaj QtD Qgz QY QN QJ8 QG Qao QdU Qaz QfP Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgVC input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ye0 ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ylt h y bs tx msg fence first ev rec addr.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Clear Lo Cell Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgV9 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Sys Site Time Order Bh Live Floor U V Before KeyGap After Clear Lo Cell Run Good Ty)as[(Done&Saved)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&Tail&Frame)].
- exact Saved.
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9I h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgEQ h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgVB u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r addr Clear Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(watch_frame h last y _ _ _ _ _ _ _ _ Frame Cl).
Qed.
Theorem YgVD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ye0 ev rec addr ->Yfq ev rec addr ->cellP s ev rec addr(memory s addr) ->Yfz s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=60).
assert(Byte:List.In op YDf)by(unfold op;cbn;auto 8).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->Ylt s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
assert(E:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite E;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YgVC input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Clear Lo Ch Run Good)as(Reg&Cy).
split;[|now rewrite E in Cy].
refine(Yrd s h y _ _ _ _ _(YvD s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ylt s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main sys en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main sys en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(YvD s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(YvD s u t _ _ _ _ _ End _).
refine(Yrd s z u _ _ _ _ _ Reg _).
destruct(Yvn entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(YuI z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qbb2.
Module Qbb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QXY Qbb2 QZ QT QeY Qan QaF Qaa QaG QbD Qah QaE QQ QbF Qba Qbu Qbc Qai QJ QN QG Qaz Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Lemma YgVE input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YeD s ->Yad s ev ->YZ s ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main KeyGap After Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Live as(N&J& ((Ev&Cur&Empty&St) &L) &Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(YcS s ev rec Sx)as Rec.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct(Ywc s ev Buf Arena(Copy ev Ev))as(H32&_&_&Align&_).
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Site(surjective_pairing(evaluate(main,sys)))Call))as Low.
destruct(YgEz ReadCopy input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D M Sys Site Time Copy Buf Live Floor U P Fetch Call Low(ex_intro _ _(conj H32 Align)))as(((New&_) &Obs) &_).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,Yq in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold Yl.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(proj2(YgVD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(ev+n2w 112)%w D Copy Buf Sys Site U P Time Floor Order N Rec J Ix L Fetch Call Before KeyGap After(conj _(conj _(conj _(conj _ _))))_(conj Sx(conj _ eq_refl)))).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- apply Ne;lia.
- apply Ne;lia.
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- destruct St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&_).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;rewrite Off by lia;lia.
Qed.
End Qbb3.
Module Qbb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import ListNotations.
Import Qfa QbYl QMm Qas Qgu Qap Qbo QQ Qfx Qct Qab Qbh QN QMy Qae.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@YIG F bs pl rows n bo arr tx log builder msg fence first).
Lemma YgVF(o s t:state 64 F):Yj t=Yj s ->E o s ->E o t.
Proof.
intros Frame A.
exact(Y6n bs pl rows n bo arr tx log builder msg fence first o s t A(YgQb bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.
Lemma YgVG(o s t:state 64 F):E o s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp&_&_&_&H&Al&Max&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H ltac:(unfold Yn;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max) (K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(Y6n bs pl rows n bo arr tx log builder msg fence first o s t A(YgQc bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.
Lemma YgVH(o s t:state 64 F):YlR s t ->E o s ->E o t.
Proof.
intros(G&D&B&W)A;refine(YgVG o s t A D B _ W);intros;now rewrite G.
Qed.
Lemma YgVI stmt(o s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->Ya9 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->E o s ->E o t.
Proof.
intros Static M Fr St Run Flow A.
destruct(Yt0 stmt s t ev rec fuel r Static M Fr St Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgVG o s t A D B _ W);intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Steps.
End Qbb4.
Module Qbb5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbYl QbIR QXo QbIS Qtq QLt Qbb4 QbIM QbYo Qs6 Qas Qgu QZ QU Qaw Qee Qc0 QbD Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj Qbj QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgVJ input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YIG bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YIG bs pl rows n bo arr tx log builder msg fence first h t/\(YdU h ev ->YiG h t ev rec) \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YIG bs pl rows n bo arr tx log builder msg fence first h u/\(YdU h ev ->YiG h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdU h ev ->YiG h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YffR h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YgVH bs pl rows n bo arr tx log builder msg fence first h h t H Rows)|intro Al;exact(Yrh h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YgVH bs pl rows n bo arr tx log builder msg fence first h h u3 H3 Rows)as Rows3.
assert(G3:YdU h ev ->YiG h u3 ev rec)by(intro Al;exact(Yrh h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeo(effect_function Yux 2)Ye7=true)by(vm_compute;reflexivity).
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(YgVF bs pl rows n bo arr tx log builder msg fence first h l3 t F3(YgVI bs pl rows n bo arr tx log builder msg fence first Ye7 h u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Yoc h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YIx h u3 l3 ev rec(G3 Al)(YFH Ye7 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(YgVI bs pl rows n bo arr tx log builder msg fence first Ye7 h u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Ye7 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(YgQq u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as KeepRecords.
pose proof(Y6n bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4(conj RM5 KeepRecords))as Rows5.
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ytd Ye7 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yrh h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YIx h u3 u4 ev rec(G3 Al)(YFH Ye7 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End Qbb5.
Module Qbb6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbYl Qbb4 Qi9 QRd QbD QAb QQ Qbu Qhq QJ Qb5m QN Qdu QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Example expand_counter_frame:List.Forall YdFo rollback_counter_keys.
Proof. repeat(apply Forall_cons;[unfold YdFo;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YgVK {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YIG bs pl rows n bo arr tx log builder msg fence first o x ->YIG bs pl rows n bo arr tx log builder msg fence first o t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Rows.
refine(YgVG bs pl rows n bo arr tx log builder msg fence first o x t Rows Dom Be _ Low).
intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Qbb6.
Module Qbb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO QaD Qbf QaB QI5 QbYk QEu QbaB QbXa QZ QT QU Qbg Qeu Qbk QQJ Qul QQ QcZ Qax QYW Qac QbX Qaj Qac6 Q7M QaJ Qaj5 QN Qaz QaT Qak Qa0 Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Lemma YgVL {F}(s t:state 64 F)tx msg:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ygc s t tx msg.
Proof.
intros E D B;split;[unfold Yl;now rewrite(f_equal fst E:memory t=memory s)|exact(YgNJ s t tx E D B)].
Qed.
Theorem YgVM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Ygc s t tx msg.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
pose proof Prefix as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgVL s t tx msg Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en bs tx msg fence first O Prefix Before De Be)as Pre.
assert(Ce:Ygz en tx buf)by(apply(Yx2 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YhE en entry _ _ _ _ _ _ eq_refl Pre)as Re.
pose proof(YdaF entry z bs pl rows n bo arr tx log builder msg fence first Re Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Ygz entry tx buf)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdaG entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygz u tx buf)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YhE z u bs tx msg fence first O eq_refl Ck)as Tu.
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf4J u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhE z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Tmid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(YhC s en t tx msg(YgVL s en tx msg Before De Be)_).
refine(YhC en entry t tx msg(YgX en entry tx msg eq_refl)_).
refine(YhC entry z t tx msg _ _).
+exact(YgU2 entry z bs pl rows n bo arr tx log builder msg fence first Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around Re).
+refine(YhC z u t tx msg(YgX z u tx msg eq_refl)_).
refine(YhC u mid t tx msg _(YgVL mid t tx msg All D B)).
exact(YgQZ u mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8) "k" buf Tu Tmid ltac:(unfold tx_rows;cbn[List.In];tauto) (or_intror eq_refl)Mu Key Write).
Qed.
End Qbb7.
Module Qbb8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD QbYl QI5 Qbb7 Qas QT QU QbIP Qan Qah Qf8 Qul QQ QbF Qba Qac Qai QJ Qec QgY Qab QY QaJ QN QG Qaz Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QbYs QDV.
Theorem YgVN input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ygc ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Key0 Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by exact(YC6 ex en _ _ _ Key0 eq_refl eq_refl eq_refl).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj2(YgQg input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as CacheZ.
destruct(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygz en2 tx(YE bs))by exact(Yj5 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YgVM en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
refine(YhC ex en ef tx msg(YgX ex en tx msg eq_refl)_).
refine(YhC en z ef tx msg CacheZ _).
refine(YhC z en2 ef tx msg(YgX z en2 tx msg eq_refl)_).
refine(YhC en2 z2 ef tx msg Cache2 _).
refine(YhC z2 last2 ef tx msg(YgX z2 last2 tx msg Final)_).
exact(YgX last2 ef tx msg(eq_trans Ft1 Ft2)).
Qed.
Theorem YgVO input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ygc ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr High Fit Run.
exact(YgVN input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge RM C Idx Order Addr(or_introl(conj High Fit))Run).
Qed.
End Qbb8.
Module Qbb9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYl QI5 Qas QT QU Qan Qul QbF Qba Qai QJ Qec Qab QY QaJ QN QG Qaz Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qbb8.
Theorem YgVP input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ygc ex ef tx msg.
Proof.
intros D start Sys Visit.
exact(YgVO input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target D(QY.reached_trans _ _ _ _ _ _ Sys Visit)).
Qed.
End Qbb9.
Module QbbA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbYl QXo Qbb5 QbIX Qbb6 QbTO Qbb9 QbIQ Qtq QLt Qbb4 Qas QT QU QoG Qi9 Qan Qee Qaa QbD Qah QAb QaV QQ Qba Qbu Qac Qai QJ QaU Qab Qaj Qbj QY QN QbHQ QG QdU Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgVQ input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YIG bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YIG bs pl rows n bo arr tx log builder msg fence first h t/\(YdU h ev ->YiG h t ev rec) \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAi u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YIG bs pl rows n bo arr tx log builder msg fence first h u/\(YdU h ev ->YiG h u ev rec) /\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgVJ input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Root Buf Bh U P Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgVK start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval RowsX)as RowsY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgVP input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body)as RecZ.
destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
pose proof(Y6n bs pl rows n bo arr tx log builder msg fence first h en z(YgVF bs pl rows n bo arr tx log builder msg fence first h y en Frame RowsY) (conj(proj1(proj2(proj1(proj2(proj2 Bz)))))RecZ))as RowsZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfdV input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdU h ev ->YiG h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydm dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ys4 start dx C Inside)as(amount&Arg&Small).
pose proof(Y3H start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yoc h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yrh h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygj h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YgVF bs pl rows n bo arr tx log builder msg fence first h z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QbbA.
Module QbbB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbYl QbIR QXo Q7W Qbb4 QrV QbDm Qgu QT Ql5 QbIY QbD QaV Qbo Qj6 QQ Qbu Qfx Qac Qct Qaq QJ QbK Qaj QN Qkc QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgVR {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:YIG bs pl rows n bo arr tx log builder msg fence first h x ->panSem.code x=Yi ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YIG bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfO7 x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(YgVH bs pl rows n bo arr tx log builder msg fence first h x z(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YVZ x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgVS {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:YIG bs pl rows n bo arr tx log builder msg fence first h x ->mapped x ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->Ya9 z ev rec/\YIG bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YIG bs pl rows n bo arr tx log builder msg fence first h u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y61 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yem s t ev E Fp)(YgVH bs pl rows n bo arr tx log builder msg fence first h s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgVR u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I&_&K).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YOx h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YgVI bs pl rows n bo arr tx log builder msg fence first copy_pc h y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End QbbB.
Module QbbC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbYl Qbb9 QbIQ QT QU Qan Qaa Qba Qbu Qai Qct QJ QaU QN QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgVT input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YZ en ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->let Rows:=YIG bs pl rows n bo arr tx log builder msg fence first o in Rows en ->Ya9 z ev rec/\Rows z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Rows Pre.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaK _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YffO input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&Post&_) &_).
split;[exact Stack|].
refine(Y6n bs pl rows n bo arr tx log builder msg fence first o en z Pre(conj Post _)).
pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YgVP input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge R Cache Idx Order Key Hi Fit Run).
Qed.
End QbbC.
Module QbbD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qfa QiD QbYl QXh QbIR Qbb4 QbIM QbYo Qas Qgu QT QU Qkq QoG Qaw Qan Qaa Qc0 Qah QrX Qf8 QaV Qbo QtB QdE QQ QbF Qba Qbu Qfx Qac Qai Qct QJ Qec QY QN Qkc QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgVU input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->let Rows:=YIG bs pl rows n bo arr tx log builder msg fence first h in(ext=true ->forall en z v aa ak,reached main sys(YCV ext)en ->YZ en ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya9 z ev rec/\Rows z) ->Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(YgVH bs pl rows n bo arr tx log builder msg fence first h h t Done Init)|apply(YgVF bs pl rows n bo arr tx log builder msg fence first h l1 t F1)].
pose proof(YgVH bs pl rows n bo arr tx log builder msg fence first h h u1 Keep1 Init)as Rows1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(YgVF bs pl rows n bo arr tx log builder msg fence first h l2 l1 F2).
pose proof(YgVH bs pl rows n bo arr tx log builder msg fence first h u1 u2 Keep2 Rows1)as Rows2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(YgVH bs pl rows n bo arr tx log builder msg fence first h u2 l2 Done Rows2)|apply(YgVF bs pl rows n bo arr tx log builder msg fence first h l3 l2 F3)].
pose proof(YgVH bs pl rows n bo arr tx log builder msg fence first h u2 u3 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YgVI bs pl rows n bo arr tx log builder msg fence first chg h u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(YgVI bs pl rows n bo arr tx log builder msg fence first chg h u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(Y6n bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4(conj(proj1(proj2(proj1(proj2(proj2 B5))))) (YgQq u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5(proj1(proj2(proj1(proj2(proj2 B5))))))))as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YgVF bs pl rows n bo arr tx log builder msg fence first h last l3 Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCV ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YgVF bs pl rows n bo arr tx log builder msg fence first h u5 en eq_refl Rows5).
assert(HZ:Ya9 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(Y6n bs pl rows n bo arr tx log builder msg fence first h en z RowsE(YgQg input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr(proj1 RowsE))). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YgVI bs pl rows n bo arr tx log builder msg fence first T h u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr(YiU z u6 ev rec eq_refl(proj1 HZ))Tail Lf(YgVF bs pl rows n bo arr tx log builder msg fence first h z u6 eq_refl(proj2 HZ))).
Qed.
End QbbD.
Module QbbE.
Import QbbC QV9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QiD QbYl QbbD QbIR Qbb4 QbTN QT QU QgH Qan QaF Qap Qah QaV QtB QdJ QQ Qba Qbu Qbc QeU Qac Qai Qay Qct QJ QaU Qab Qaj QtD Qgz QY QN QJ8 QG Qao.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YgVV {F} main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:List.In op YDf ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->let Q:=YIG bs pl rows n bo arr tx log builder msg fence first a in(forall h y r,reached main start(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->Q y/\Ya9 y ev rec) ->evaluate(Yz,a)=(None,out) ->Q out.
Proof.
intros Byte Site Fetch M Fe Gap Low Q Body Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x/\Ya9 x ev rec ->Q y/\Ya9 y ev rec).
{ intros x y SF(I&St);split;[exact(YgVF bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(YiU x y ev rec(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z/\Ya9 z ev rec).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz&Sz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(YgVF bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(YgVG bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+intros key I;apply Keys;apply in_or_app;now left.
+intros addr Hi;apply Words;lia.
Qed.
Theorem YgVW input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YIG bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YgVV main sys s t ev rec op bs pl rows n bo arr tx log builder msg fence first Byte At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YgQb bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(YffQ input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YffQ input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
}
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[|exact(proj1 Ly)].
refine(Y6n bs pl rows n bo arr tx log builder msg fence first s h y(YgQb bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)_).
destruct Kind as[->|[->| ->]].
- exact(YgVU input ctxt s0 k _ YBD Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)Bh).
- exact(YgVU input ctxt s0 k _ hash_tail Yka false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)Bh).
- refine(YgVU input ctxt s0 k _ size_tail YAy true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgVT input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' D Sys Visit U V Time Floor Order Arena Ben Addr Body Rows).
Qed.
End QbbE.
Module QbbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QbYl QbbA QbTT QbTU Q7W QbbB QbbE Qbb4 QT Qkq Qan QaF QaG QbD Qah QrX QaV QtB QdJ QdE QQ Qba Qbu Qbc QeU Qac Qai Qct Qaq QJ QaU Qab Qaj QY QN QG QdU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgVX input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YIG bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya9 y ev rec/\YIG bs pl rows n bo arr tx log builder msg fence first h y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgVQ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site Time Order Bh Live Floor U V Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9I h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgEQ h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgVS u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiU last y ev rec(f_equal(@Yx _)Frame)St)(YgVF bs pl rows n bo arr tx log builder msg fence first h last y Frame Cl)).
Qed.
Theorem YgVY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YeD s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YIG bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgVV main sys s t ev rec 60 bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 8)At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YgQb bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
destruct(YgVX input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Ch0 Run Good)as(Stack&Ry);exact(conj(Y6n bs pl rows n bo arr tx log builder msg fence first s h y(YgQb bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)Ry)Stack).
Qed.
End QbbF.
Module QbbG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QOs QVS QZ QdX QmM QdM QaF Qaa QaG QVL Qx8 Qfp QQ Qbu Qbc QDb Qb4 QJ QN QG Qkh Qw4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgVZ(op:word 8):YerW op ->YrB(w2n op)=true \/w2n op=53 \/exists c,w2n op=YHN c.
Proof.
intros[Static|[Push|[Swap|[Data|[Jump|(e&Ex)]]]]];[ | | |now right;left|now right;right|].
all:left;unfold YrB,YdCE,YdBU.
- do 3(apply orb_true_iff;right);exact Static.
- apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- rewrite Ex;destruct e;reflexivity.
Qed.
Lemma YgVa input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (w2n op=53 \/exists c,w2n op=YHN c) ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->YF out ev/\Yl out ev 112=Yl a ev 112/\ (forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
Proof.
intros D start Site Test Fetch M N Live Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof(proj1 Live)as Sx.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(x:=(ev+n2w 112)%w).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:Yna ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:YdX a out ev rec/\memory out x=memory a x).
{ destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(conj(YfLC input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call) (YfLh input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfLg input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(YfKC c a out ev rec Fetch M Fe Gap Sx Call) (YfLJ c a out ev rec x Fetch M Fe Gap Cls(Ne 0 ltac:(lia)ltac:(lia))Hd Cell Call)). }
destruct Post as((Wo&Obs) &Ptr).
split;[exact(proj1(proj1 Wo))|split;[exact Ptr|]].
intros addr High;apply Obs;split;[right;exact High|intro E;subst addr;lia].
Qed.
End QbbG.
Module QbbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QcD Qb56 Qe5 QbWw QbSH QZ Qmj QfB QaG QaE Qzh QwM Qey QN Qau Qae Qby.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YgVb {F}(s t:state 64 F)ev rec:YcG s ev rec -> (forall a,YeP s ev a ->memory t a=memory s a) ->forall b len,YcF t ev b len ->YcF s ev b len.
Proof.
intros Pk Keep b len[Del|(l&cap&Slot&Data&Size&Rest)].
- left;exact(YfHP s t ev rec b len Pk Keep Del).
- destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
right;exists l,cap.
unfold Yl in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data(conj Size Rest))).
Qed.
Lemma YgVc {F}(s t:state 64 F)ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo:Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->YF t ev ->(forall b len,YcF t ev b len ->YcF s ev b len) -> (forall l data cap,Yl t ev 88=panSem.Word l ->Yl t l 0=panSem.Word data ->Yl t l 16=panSem.Word(n2w cap) ->Yl s ev 88=panSem.Word l/\Yl s l 0=panSem.Word data/\Yl s l 16=panSem.Word(n2w cap)) ->table_heap_frame s t hp stop -> (forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> ((exists ws item,Yay s ws item) \/hp=stop) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((Res&Pack) &Clear&Capacity)E Et Back Log Frame Keys W Earlier Before After.
assert(Id:forall e,YF t e ->e=ev).
{ intros e A;unfold YF in A,Et;rewrite Et in A;now injection A. }
pose proof Frame as[Ptr Top Al Span Bs Ts Dom Byte Words].
split;[split|split].
4:{ intros e Ae l data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct(Log l data 1 Slot Data Tiny)as(S0&D0&Tiny0);exact(Capacity ev E l data S0 D0 Tiny0). }
- intros e A l data cap Slot Data Size Small Heap;rewrite(Id e A)in Slot.
destruct(Log l data cap Slot Data Size)as(Slot0&Data0&Size0).
destruct(Res ev E l data cap Slot0 Data0 Size0 Small Heap)as(H&owns&Rt&O).
split;[exact H|exists owns;split;[|exact O]].
exact(YHm s t bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Byte Words).
- intros e A;rewrite(Id e A).
refine(Yg9Y bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp stop(Pack ev E)Frame _ _ _ Before After _);try(apply Keys;cbn;tauto).
intros b len U;left;exact(Back b len U).
- intros e A(w&q&b&len&c&k&Cache&Alloc&Seg&Rest);rewrite(Id e A)in Alloc.
destruct Earlier as[(ws&item&C)|EqHp].
2:{ subst stop;apply(Clear ev E);exists w,q,b,len,c,k;split;[|exact(conj(Back b len Alloc)(conj Seg Rest))].
destruct Cache as(h&H&Aligned&Cap&Low&Ready).
unfold Yn in Top,H;rewrite Top in H;injection H as<-.
exists hp;refine(conj Ptr(conj Aligned(conj Cap(conj Low _)))).
refine(Yjd t s hp hp w q Ready(N.le_refl _) (eq_sym W) (eq_sym Dom) (eq_sym Byte)_).
intros base bytes a Region Fit;symmetry;apply Words.
pose proof(Yl7 t hp w q Low Ready base bytes Region);unfold YD in Fit;lia. }
assert(Ct:Yay t ws item).
{ destruct C as(h&H&_&_&Low&Ready).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yjd s t hp stop ws item Ready(proj1 Span)W Dom Byte _).
intros base bytes a Region Fit;apply Words.
pose proof(Yl7 s hp ws item Low Ready base bytes Region);unfold YD in Fit;lia. }
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj C(conj(Back b len Alloc)(conj Seg Rest))).
Qed.
Lemma YgVd {F}(s t:state 64 F)ev rec hp stop bs pl rows n bo arr tx log buf address msg fence first lo:Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->YF t ev ->YcG s ev rec -> (forall a,YeP s ev a ->memory t a=memory s a) ->table_heap_frame s t hp stop -> (forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (exists ws item,Yay s ws item) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Head E Et Pk Keep Frame Keys W Earlier Before After.
refine(YgVc s t ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo Head E Et(YgVb s t ev rec Pk Keep)_ Frame Keys W(or_introl Earlier)Before After).
intros l data cap Slot Data Size.
destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yl in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
Qed.
End QbbH.
Module QbbI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QV8 Qfa QZV Qgu QZ QT QU QdX Qh6 Qb1 QwK Qaa QbQ QfB Qnh Qbo QQ Qbu Qfx QdT QwM QBh QbB0 QaS QtD Qmi Qau Qdu QMy Qkh QMT QfP Qae Qad.
Open Scope N_scope.
  Definition logFields {F}(Q:state 64 F)(x:state 64 F)(ev:word 64):=Yl x ev 112=Yl Q ev 112/\ (forall a,w2n ev+280<=w2n a ->memory x a=memory Q a) /\ forall l data cap,Yl x ev 88=panSem.Word l ->Yl x l 0=panSem.Word data ->Yl x l 16=panSem.Word(n2w cap) ->Yl Q ev 88=panSem.Word l/\Yl Q l 0=panSem.Word data/\ Yl Q l 16=panSem.Word(n2w cap).
Lemma logFields_refl {F}(s:state 64 F)ev:logFields s s ev.
Proof. split;[reflexivity|split;[intros;reflexivity|intros;auto]]. Qed.
Theorem packet_state_preciseLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,YeP s ev a ->memory t a=memory s a) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->logFields Q s ev ->YvQ t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Ptr(Slot0&Upper&Sq);split;[exact(YV8 s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
split;[exact(eq_trans Ptr Slot0)|split;[intros a A;exact(eq_trans(High a A)(Upper a A))|]].
intros l data cap Slot Data Size;apply Sq;unfold Yl in Slot,Data,Size.
all:pose proof(proj1 Ps)as(tab&keys&nodes&ord&max&size&stride&Name&_);rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
- exact Slot.
- rewrite Own in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]);exact Data.
- rewrite Own in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]);exact Size.
Qed.
Theorem swap_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail i j sp hp rv:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->mapped s ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaE s ev rec -> (forall base cap,Yl s ev 8=panSem.Word base ->Yl s ev 232=panSem.Word cap -> (forall l,Yl s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->YvQ t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye0s s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaJ in*;rewrite G;exact A.
- intros a A;apply Keep;unfold Ymy.
destruct(YVg s ev rec b(w2n c)hp(YfC s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ymy;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ymy.
destruct(YJt s p r b0 len a(YfC s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
- unfold Yl;apply Keep;unfold Ymy.
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem stack_phrase_packetLog {F}(Q:state 64 F)stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->Y3b s ev rec ->Yl s ev 88=panSem.Word l ->YEY s ev rec l ->evaluate(stmt,s)=(r,t) ->YaX r ->logFields Q s ev ->YvQ t ev rec tail/\logFields Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Yt0 stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YvG s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,Yna ev rec a ->YvG s ev a ->memory t a=memory s a)by(intros a K A;exact(Yf9U stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yna ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YTQ Yd96 Yjt Ynv];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YVg s ev rec base(w2n cap)hp(YfC s ev rec Act)Fe Hp Low Fit ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf9V s ev rec hp a(YfC s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YJt s p q b len a(YfC s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
- unfold Yl;apply KeepC;[split|apply Ba;right;rewrite Off by lia;lia].
+right;rewrite Off by lia;lia.
+intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
Qed.
Theorem exception_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail hp err rv:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->YvQ t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(Ypr s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->Yfq ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(Yf9S s ev rec hp a(YfC s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YJt s p q b len a(YfC s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb;lia.
- unfold Yl;apply Keep;split.
+intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
+intro E;apply(f_equal(@w2n 64))in E;rewrite R32,Off in E by lia;lia.
Qed.
End QbbI.
Module QbbJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QV8 Qfa QbbI Qgu QZ QT Qag QU Q28 Q20 QgH QmM QeY Qb1 QR7 QFI QbB3 QdM QaF Qaa Qap QfB QNX QNU QpL QL0 Q4N QNm Q1t QaV QaY Qbo QQ Qbu Qbe Qbc Qfx QdT QBh Qgb Qay QPk Qaj QaS Qmx Qmi QN Qau Qao QbB2 QX4 QMT Qad.
Open Scope N_scope.
Definition xinvLog {F}(Q:state 64 F)(ev rec:word 64)tail l(x:state 64 F):=xinv ev rec tail l x/\logFields Q x ev.
Lemma logFields_mem {F}(Q:state 64 F)(x y:state 64 F)ev:memory y=memory x ->logFields Q x ev ->logFields Q y ev.
Proof.
unfold logFields,Yl;intros Mem;now rewrite Mem.
Qed.
Lemma xinvLog_data {F}(Q:state 64 F)(x y:state 64 F)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->xinvLog Q ev rec tail l x ->xinvLog Q ev rec tail l y.
Proof. intros N D A(X&S);exact(conj(YfR x y root stack ev rec tail l N D A X)(logFields_mem Q x y ev(f_equal fst D)S)). Qed.
  Lemma logFields_scratch {F}(Q:state 64 F)(s t:state 64 F)ev rec:YcG s ev rec ->YH ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->logFields Q s ev ->logFields Q t ev.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&T&_&_& (l&data&count&max&Name&_&Low&Top&_) &_)Fr Keep(Ptr&Upper&Sq).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split.
- unfold Yl;rewrite Keep by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Ptr.
- split;[intros a A;rewrite Keep by lia;exact(Upper a A)|].
intros header d c Slot Data Size;unfold Yl in Slot,Data,Size.
rewrite Keep in Slot by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yl in Name;rewrite Name in Slot;injection Slot as<-.
rewrite Keep in Data,Size by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Sq l d c Name Data Size).
Qed.
Lemma xinv_phraseLog {F}(Q:state 64 F)stmt(x y:state 64 F)root stack ev rec tail l fuel rr:nested_frames root stack((ev,rec)::tail) ->Yeo(effect_function YcN fuel)stmt=true ->mapped x ->xinvLog Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaX rr ->xinvLog Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx&Sq)E Good;split;[exact(Yf9r stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YUC x ev rec tail Px)as(hp&Hp).
exact(proj2(stack_phrase_packetLog Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.
Lemma xinv_caughtLog {F}(Q:state 64 F)(z t:state 64 F)root stack ev rec tail l exn:mapped z ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l z ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yxl,z)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Mz N(Lz&Sq)Er Handler;split;[exact(Yf9y z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct(Yiv z t exn(proj1 Mz)Er Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
pose proof Lz as(Sz&Pz&_&_).
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Sz)as Rlow.
destruct(YUC z ev rec tail Pz)as(hpz&Hpz).
destruct(exception_keeps_packetLog Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_&Su).
exact(logFields_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.
Theorem xinv_immediate_suffixLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinvLog Q ev rec tail l s ->evaluate(YSY,s)=(r,t) ->Yah r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live&Sq)Run Good.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(Ls&Ps&Pl&L88).
pose proof(YcS s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yy)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:YaE u ev rec).
{ apply(Ydzl s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act&Tl&_).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->YeY s p b len ->forall a,YD b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YEa s p q)by(destruct In as[E|In];[injection E as<- <-;exact(YfC s ev rec Act)|exact(YfC s p q(Tl p q In))]).
destruct(YJt s p q b len a Pp Rs Cw)as(h&H&Lo2&_).
rewrite Hp in H;injection H as<-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(Yf9I s u root stack ev rec tail hp N Ps Hp(YCh s u M Mu)).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply KeepU;right;lia.
+exact Seg.
- intros b0 c Bb Cc;unfold Yl in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yl;rewrite Fk by lia;exact L88. }
assert(Flow:YaX r)by(destruct r;exact Good||exact Logic.I).
assert(Squ:logFields Q u ev)by exact(logFields_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseLog Q YUk u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvLog_data Q z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply YCh;[exact(YI _ _ _ _ Tail Mu)|exact(YI _ _ _ _ Run M)].
Qed.
Lemma xinv_immediate_bodyLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinvLog Q ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YbVo s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(xinv_phraseLog Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(xinv_phraseLog Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixLog Q u t root stack ev rec tail l hp nbytes r(YI _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem xinv_immediate_dispatchLog {F}(Q:state 64 F)b(s t:state 64 F)root stack ev rec tail l hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbuI b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybub b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(xinv_immediate_bodyLog Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvLog_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply YCh;[exact(YI _ _ _ _ Body M)|exact(YI _ _ _ _ Run M)].
Qed.
Theorem xinv_push_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp b:95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=Ya2 s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchLog Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Theorem xinv_static_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l op fuel:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvLog Q ev rec tail l z).
{ intros z r Run Flow;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(xinv_phraseLog Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Theorem swap_dispatch_packetLog {F}(Q:state 64 F)b(s t:state 64 F)root stack ev rec tail l r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvLog Q ev rec tail l x).
change(P t).
refine(Yf9b ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvLog_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx&_) &_);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx&Px&Plx&Lx) &Sq)E.
destruct(YUC x ev rec tail Px)as(hp&Hp).
destruct(Ye0w x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye0s x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ymy;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,Yl x ev 8=panSem.Word b1 ->Yl x ev 232=panSem.Word c1 -> (forall l',Yl x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py&Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+unfold Yl in*;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.
Theorem swap_byte_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l b:144<=b<=159 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=Ya2 s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvLog Q ev rec tail l z)by(intros z r Run Good;exact(swap_dispatch_packetLog Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Lemma xinv_positionsLog {F}(Q:state 64 F)(x y:state 64 F)root stack ev rec tail l i j sp rv:nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvLog Q ev rec tail l x ->evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvLog Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0&Sq)E;split;[exact(Yf9s x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx&Px&Plx&Lx).
destruct(YUC x ev rec tail Px)as(hp&Hp).
assert(Bk:forall b1 c1,Yl x ev 8=panSem.Word b1 ->Yl x ev 232=panSem.Word c1 -> (forall l',Yl x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.
Lemma xinv_positionedLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvLog Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->xinvLog Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(xinvLog_data Q u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsLog Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem extended_swap_packetLog {F}(Q:state 64 F)exchange(s t:state 64 F)root stack ev rec tail l:eval s Yar=Some(ValWord(n2w(YNP exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(en:=Ya2 s(n2w(YNP exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;destruct(Ye2B exchange)as(Route&Look).
apply(Yf9q en z _ _ _(xinvLog Q ev rec tail l)r Route Look eq_refl M(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:xinvLog Q ev rec tail l entry)by exact Live.
destruct exchange; [refine(Yf9p ev rec(xinvLog Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|refine(Yf9o ev rec(xinvLog Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinvLog Q ev rec tail l x)=>proj1(proj1(proj1 w))) |exact(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A) |exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedLog Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl) |exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw) |idtac].
}
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w(YNP exchange))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
  Theorem xinv_extended_bank_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp b:YrB b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(extended_swap_packetLog Q false s t root stack ev rec tail l Fetch M N Live Call).
+exact(extended_swap_packetLog Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetLog Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
exact(xinv_push_byteLog Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
*exact(xinv_static_byteLog Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End QbbJ.
Module QbbK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QmB QeY QaF FrameIterationWork Qa3 QbS Qbp QaP QQ Qbu Qbc Qay Qb4 QN Qao Qae.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import Qcm Qam QbXa QaJ Qbh QaT Qat Qaa Qab.
Lemma YgVe {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak x bs pl rows n bo arr tx log builder msg fence first ->Yn x hp ->YgNK x y tx ->exists a,w2n a+8<=w2n hp/\memory y a<>memory x a.
Proof.
intros(top&_&_&_&H&_&_&_&Tx&Fence&Msg&End&_)Ptr(spec&old&r&stop&broken&Kind&Hp&Slot& ((Low&Width&Stride&Rep) &_) &_&_&_&_&_&Damage).
unfold Yn in Ptr,H,Hp;rewrite Ptr in H,Hp;injection H as<-;injection Hp as<-.
destruct Damage as[Cell|(base&len&a&Seg& (Lo&Hi) &Diff)].
- exists(tx+n2w(record_offset spec))%w;split;[|exact Cell].
assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists a;split;[|exact Diff].
destruct(YcE x hp _ _ _ _ Rep Low Stride base len Seg)as(_&_&Bound);lia.
Qed.
Definition YgVf {F}(x y:state 64 F):Prop:=exists j,source_work YA YR x=Some j/\ (YbS x y j \/exists pc(op:word 8),eval x(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ x)pc)Yar=Some(ValWord(w2w op)) /\ ~Ye6(Ybp(YaZ x)pc)op).
Lemma YgVg {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf address lo:mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YR,s)=(None,t) ->YgNK s t tx ->YgVf s t.
Proof.
intros M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) &_)R Run Bad.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(Yaz YA YR s)as(j&W).
exists j;split;[exact W|].
destruct(Ym9 s t j(proj1 M)Run W)as[Finish|(pc&u&op&k&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
right;exists pc,op;refine(conj Pc(conj Fetch _));intro Priced.
pose proof R as(hp&_&_&_&H&_&Max&_).
destruct(YgVe s t _ _ _ _ _ _ _ _ _ _ _ _ hp R H Bad)as(a&Limit&Diff).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec(proj1 Xs))as Low.
destruct(YH0(Ybp(YaZ s)pc)u ev rec hp op Priced Fetch M Fr Low Gap(proj1(proj1 Xs))H Max Call)as(_&_&Keep).
apply Diff;rewrite(f_equal memory End:memory t=memory u);exact(Keep a Limit).
Qed.
End QbbK.
Module QbbL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QM7 QZ QmM Qb1 QaF Qaa Qap QaG QQ Qbc Qb4 QN Q8y Qf4.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma YgVh {F}(en out:state 64 F)ev rec(op:word 8): (Ytg en op \/Ys1 en op) ->eval en Yar=Some(ValWord(w2w op)) ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->YaE en ev rec ->evaluate(Yz,en)=(None,out) ->YF out ev/\Yl out ev 112=Yl en ev 112/\ (forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
Proof.
intros Short Fetch M Fe Gap Sx Call.
destruct(Yfev en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(_&Cells).
assert(Bank:YdX en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfet en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2l en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[exact(proj1(proj1 Wo))|split].
- unfold Yl;apply Cells;split.
+intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
+rewrite Off by lia;lia.
+intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
+intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros a High;apply Obs;split;[right;exact High|].
intro E;subst a;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbbL.
Module QbbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QV8 QbFw QMI Qf3 QVS QdX QeY QdM QaF Qaa QfB Qlh QQ Qbu Qbc QwM QBh Qgb QJ Qey Qmi QN Qau QG Qkh Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Lemma YgVi(op:word 8):Ylf op ->YfZp(w2w op)=true/\Y1V(w2w op)=true.
Proof.
unfold w2w;intros[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];vm_compute;split;reflexivity.
Qed.
Theorem YgVj input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfZp op=true ->Y1V op=true ->eval a Yar=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->forall x,YeP a ev x ->memory out x=memory a x.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
pose proof Ps as(Act&Tl&_).
destruct(YfZv input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YvG a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
  assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeY a p b len ->forall x,YD b len x ->w2n ws+640<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YEa a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YfC a ev rec Act)|exact(YfC a p r(Tl p r I))]).
destruct(YJt a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YD in Cw;split;lia. }
intros x A.
destruct(YAd a ev rec hp x(YfC a ev rec Act)Fe Hp A)as[X|X].
+destruct(YLi a ev rec hp x(YfC a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YVg a ev rec base(w2n cap)hp(YfC a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]]; [rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:Yna ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfZr input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
End QbbM.
Module QbbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QbFw QbbM QbXa Qf3 QbYS QZ QQf QdX QeY QdM QaF Qaa QaG Qlh Qbu Qbc QJ Qbh QaJ QN QG Qkh QaT Qae QdB Qa0 Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgVk(s t:S) (ev bs:word 64):Prop:=YF t ev/\ (forall hp,Yn s hp ->w2n hp<=w2n Yy ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\ (forall a,a=(ev+n2w 112)%w \/w2n ev+280<=w2n a ->memory t a=memory s a).
Lemma YgVl input ctxt s0 k(s t:S)root stack ev rec tail l(op:word 8)bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ylf op ->eval s Yar=Some(ValWord(w2w op)) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=scratchStart ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->YgVk s t ev bs.
Proof.
intros D start Site Read Fetch Bs Low N Live Call.
destruct(YgVi op Read)as(Check&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof(proj1 Live)as Sx.
pose proof(YcS s ev rec Sx)as Rec.
destruct(Y99 input ctxt s0 k s D Site)as(bsg&ws&Bsg&W&Fit).
rewrite Bs in Bsg;injection Bsg as<-.
destruct(YfZv input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fe Rec Gap(proj1 Sx)W Call)as((New&_) &_&Keep).
split;[exact New|split;[intros hp _ Max a Lo Hi;change(w2n Yy)with scratchStart in Max;apply Keep;lia|]].
intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yna ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(YfZr input ctxt s0 k s t ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj _ eq_refl))Call).
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia.
Qed.
Lemma YgVm(s t:S)ev bs tx:w2n bs<=w2n tx ->YgVk s t ev bs ->YgVk s t ev tx.
Proof.
intros Le(Act&Low&High);split;[exact Act|split;[|exact High]].
intros h H Max a L U;exact(Low h H Max a(N.le_trans _ _ _ Le L)U).
Qed.
Lemma YgVn(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->YF s ev ->YgVk s t ev tx -> (Yxn s msg bs ->Yxn t msg bs) /\~YgNK s t tx.
Proof.
intros(top&_&_&_&H&_&Max&BT&Tx&Fence&Msg&End&_)Order Ev(New&Low&High).
specialize(Low top H Max).
split.
- intros Located child Act.
unfold YF in Act,New;rewrite New in Act;injection Act as<-.
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr;unfold Yl;rewrite High by now left.
refine(conj Slot(conj _(conj Key Place))).
destruct Place as[->|Above];[rewrite Low by(rewrite Yq by(pose proof(w2n_lt top);lia);lia)|rewrite High by now right];exact Field.
- intros(spec&hp&r&stop&broken&Kind&Hp&Slot& (Ready&_) &_&_&_&_&_&Damage).
unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
destruct Damage as[Cell|(base&len&a&Seg& (Lo&Hi) &Diff)].
+assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt top);lia);lia.
+assert(Mem:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Order spec _ Mem Slot)as Floor.
pose proof(YtX s top r base len Ready Seg)as Bound.
destruct Ready as(Base&_&Stride&Rep).
destruct(YcE s top _ _ _ _ Rep Base Stride base len Seg)as(_&_&Upper).
apply Diff;apply Low;lia.
Qed.
End QbbN.
Module QbbO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q1E QbbN QbSi QbSG QbDe QdX QdM QaF Qaa Qah Qfp QQ Qbu Qbc QJ Qey QN QG Qkh QbEZ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgVo input ctxt s0 k(s t:S)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->(op=64 \/op=92) ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yg9V s bs tx msg fence first ->evaluate(Yz,s)=(None,t) ->YgVk s t ev tx.
Proof.
intros D start Site Test Fetch M N Live Chain Prefix Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 Live)as Sx.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct(lookup_effects input ctxt s0 k s t ev rec op bs tx msg fence first D Site Test Fetch M Fe Gap Sx Prefix Call)as((Ok1&Ok2) &_&_&Low).
split.
- destruct Test as[->| ->].
+pose proof(YfMA input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity)Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
+pose proof(YfTD input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
- split;[intros hp Ptr _ a L U;apply(Low hp Ptr);[lia|exact U|right;lia]|].
pose proof Prefix as(P& (h&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&_) &_).
change(w2n Yy)with scratchStart in Hi.
intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yna ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
destruct Test as[->| ->].
+exact(YfM5 start s t ev rec x bs(n2w 64)M0 Site ancestor_byte_checked Fetch Fe Gap Cls Hd Bs ltac:(lia)ltac:(right;lia)Cell Call).
+exact(YfT0 input ctxt s0 k s t ev rec x D Site Fetch M Fe Gap Cls Hd ltac:(lia)Cell Call).
Qed.
End QbbO.
Module QbbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qhr Qb56 QbbH QbWw QE5 QbDe QVS Qag QdX QeY QdM QaF Qaa QfB QaG QaE Qfp QQ Qbu Qbc QdT Qhq QBh QN Qkh Qae QwM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Definition YgVp {F}(a out:state 64 F)ev rec:=forall x,Yna ev rec x ->Yfq ev rec x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w -> (forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x.
Lemma YgVq {F}(a out:state 64 F)root stack ev rec tail l hp:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yn a hp ->YgVp a out ev rec -> (forall x,YeP a ev x ->w2n x+8<=w2n hp ->memory out x=memory a x) ->forall x,YeP a ev x ->memory out x=memory a x.
Proof.
intros N Live Hp Cells Wint.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YvG a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
intros x A.
destruct(YAd a ev rec hp x(YfC a ev rec Act)Fe Hp A)as[X|X];[exact(Wint x A X)|].
pose proof(YVg a ev rec base(w2n cap)hp(YfC a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfM9 ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x).
{ intros i I;unfold Ymy;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(Cells x Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
Qed.
Lemma YgVr {F}(start a out:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->eval a Yar=Some(ValWord op) ->evaluate(Yz,a)=(None,out) ->storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge a bs pl rows n bo arr tx log buf address msg fence first lo ->YVs op=true ->YF out ev -> (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) -> (forall x,w2n x+8<=scratchStart ->memory out x=memory a x) ->YgVp a out ev rec ->Yge out bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After M N Live Fetch Call(ws&item&L&_&_&_&_& (Cache&_) &_)Head Check Active Keys Wint Cells.
pose proof Cache as(hp&Hp&Al&Hi&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(YgVd a out ev rec hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head(proj1(proj1 Sx))Active Act _ _(YVB a out _ M Fetch Check Call) (Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Call) (ex_intro _ ws(ex_intro _ item Cache))Before After).
2:{ constructor;[exact Hp|unfold Yn;rewrite Keys by(clear;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|intros x I;apply Wint;lia]. }
apply(YgVq a out root stack ev rec tail l hp N Live Hp Cells).
intros x _ Bound;apply Wint;lia.
Qed.
End QbbP.
Module QbbQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb56 QbbP QfY QbSq QbSn Ql5 Qb1 QaF Qap QbD Qnd QYS QQ Qnf Qbc QfW QJ QN QG Qku Qmc Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma YgVs input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Ynd s v -> ~(v=81 \/exists rev,v=YN4 rev) ->QYS.Y7Y s ->mapped s ->YZ s ->YaE s ev rec ->Yad s ev ->eval s Yar=Some(ValWord(n2w v)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(Yz,s)=(None,t) ->YVs(n2w v)=true/\YgVp s t ev rec.
Proof.
intros Decl Site Kind Other Kready M A X Buf Fetch Fr Lo Gap Call.
split.
{ destruct Kind as[->|[(Copy&_)|[Eq|[Rev|(Store&_)]]]].
- apply YgBL;clear;cbn;tauto.
- apply YgBL;clear - Copy;cbn;intuition congruence.
- exfalso;apply Other;now left.
- exfalso;apply Other;now right.
- destruct Store as[->| ->];[exact(YgB9 true)|exact(YgB9 false)]. }
pose proof(proj1 X)as St;pose proof(proj1 St)as E.
intros x Cls Out Rx N32 N40 _ Cp.
destruct Kind as[->|Kind].
- exact(YfWx input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy&Ready)|Kind].
+destruct(Ywc s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
*exact(YfOc input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfOc input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfOK input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
*exact(YfUS input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+destruct Kind as[Eq|[Rev|(Store&Check)]].
*exfalso;apply Other;now left.
*exfalso;apply Other;now right.
*destruct(Ye2p s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
-- exact(YfNY s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(YfNO s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
End QbbQ.
Module QbbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbbN QbbP QbbQ QfY Qaw QdX QeY Qb1 Qan QaF Qaa Qap QbD Qah Qmq QQ Qmb Qbc QdT Qhq QfW QJ QN QG Qkh Qae Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgVt input ctxt s0 k(s t:S)ev rec(op:word 8) (bs hp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ynd s(w2n op) ->eval s Yar=Some(ValWord(w2w op)) ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->mapped s ->YZ s ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->YgVk s t ev bs.
Proof.
intros D start Site Read Fetch Ptr Max Low M Arena Buf Fe Gap Sx Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YVU start s M0(Yaa guestAst _ s0 D)Site)as KR.
pose proof(YcS s ev rec Sx)as Rec.
assert(Cells:YgVp s t ev rec).
{ destruct(classic(w2n op=81 \/exists rev,w2n op=YN4 rev))as[Basic|Other].
2:{ exact(proj2(YgVs input ctxt s0 k s t(w2n op)ev rec D Site Read Other KR M Arena Sx Buf Fetch Fe Rec Gap Call)). }
change(eval s Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Basic as[Eq|(rev&Eq)];rewrite Eq in Fetch.
- intros a Cls Hd Ra N32 N40 _ Cell.
exact(YfMQ s t ev rec a Fetch M Fe Gap Cls Hd Ra N32 N40 Buf Arena Cell Call).
- intros a Cls Hd Ra N32 N40 Out Cell.
exact(YfNw input ctxt s0 k s t rev ev rec a D Site Fetch M Fe Gap Cls Hd Ra N32 N40 Out Buf Arena Cell Call). }
destruct(YgEV input ctxt s0 k s t(w2n op)ev rec hp D Site Read KR M Arena Sx Buf Fetch Fe Rec Gap Ptr Max Call)as(St1&_&Mem).
split;[exact(proj1 St1)|split].
- intros h H _ a L U;unfold Yn in H;rewrite Ptr in H;injection H as<-;apply Mem;lia.
- intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yna ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(Cells x Cls Hd ltac:(lia) (Ne 32 ltac:(lia)ltac:(lia)) (Ne 40 ltac:(lia)ltac:(lia))_(conj Sx(conj _ eq_refl))).
+intros i I;unfold Ymy;cbn[YT7 List.In]in I;lia.
+intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia.
Qed.
End QbbR.
Module QbbS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import BBCopy QbTD QbTG QbTH QI8 QZ QdM Qco QaF Qaa QaG QbD QeR QQ Qbu Qbc QJ Qab QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgVu(start s u t:S)root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached QG.entry_call start Yz s ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->YZ s ->YeD s ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ykl s bs tx msg fence first ev ->evaluate(Yz,s)=(None,u) ->Yj t=Yj u ->YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) /\ (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End.
pose proof X as(((Ev&_) &_) & (Act&_) &_&L).
pose proof(YgDY s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act L Res Lay)as Storage.
destruct(Ywc s ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
destruct(YgDR start s u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms Nest X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as((New&_) &_&_&Keep&Slots&_).
assert(Mem:memory t=memory u)by exact(f_equal(@memory _ _)End).
split;[change(YF(Yj t)ev);rewrite End;exact New|].
split;[unfold Yl;rewrite Mem;exact(Slots 112(or_introl eq_refl))|].
split;[|rewrite Mem;exact Keep].
intros a Above;rewrite Mem.
destruct(YgDJ start s u root stack ev rec tail l op _ _ M Site Range Fetch Ms Nest X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as((_&High) &_).
apply High;split;[now right|].
destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
intro Eq;rewrite Eq,Yq in Above by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QbbS.
Module QbbT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import BBCopy QbbS QbXa QI8 QbYS QZ QdM QaF Qaa QaG QbD QQ Qbu Qbc QJ Qab QcF QaJ QN Qau QG QaT QbE Qa0 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgVv(start s u t:S)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached QG.entry_call start Yz s ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->YZ s ->YeD s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ykl s bs tx msg fence first ev ->evaluate(Yz,s)=(None,u) ->Yj t=Yj u -> (Yxn s msg bs ->Yxn t msg bs) /\~YgNK s t tx.
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy(hp&old&fresh&warm&Lay)Res Call End.
pose proof(proj1(proj1(proj1 X)))as Ev.
destruct(YgVu start s u t root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End)as(New&Slots&High&Keep).
destruct Lay as(Ptr&_&_&_&Fit&FM&Top&Bound&_&_&_&Tx&_&Group&_).
split.
- intros Located child Active.
unfold YF in Active,New;rewrite New in Active;injection Active as<-.
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans Slots Slot)(conj _(conj Key Place))).
unfold Yl;destruct Place as[->|Above].
+rewrite Keep;[exact Field|right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+rewrite High by exact Above;exact Field.
- intros(spec&h&r&stop&broken&Kind&H&Slot& (Ready&_) &_&_&_&_&_&Damage).
destruct Damage as[Cell|(base&len&a&Seg&W&Diff)].
+assert(Small:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold Yl;apply Keep;right;left;unfold YD.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&row&post&Eq&Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Field;rewrite Slot in Field;injection Field as Same.
pose proof(Yba s h hp r row Ready(proj1(proj1 Group row InRow))Same)as Id;subst row.
apply Diff;apply Keep;right;right;right;exists r,base,len;auto.
Qed.
End QbbT.
Module QbbU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbbK QlP QJ QG Qcm Qam QmB QbbI QbYS FrameIterationWork QbS QaG QQ Qbu Qbc Qay Qb4 Qab QaJ QN Qao.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QoY QbSG QbbO QeJ QbbR QfY QbD Qar Qan Qad QaF Qf3 QbbN QbXa QdB.
Import QbbT Qp2 QoZ BBCopy Qah QEa Qfu.
Definition YgVw(s t:S):Prop:=exists j,source_work YA YR s=Some j/\ (YbS s t j \/ ~YbS s t j/\exists pc(op:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w op)) /\ ~Ye6(Ybp(YaZ s)pc)op/\ List.In(w2n op)Yf2/\ ~ (160<=w2n op<=164)).
Lemma YgVx input ctxt s0 k(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR s ->mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->w2n YG<=w2n bs ->YZ s ->YeD s ->log_ready s bs tx msg fence first -> (forall v,~YgBX s v) -> (forall e,YF s e ->Yad s e) ->evaluate(YR,s)=(None,t) -> ((Yxn s msg bs/\~Yxn t msg bs) \/YgNK s t tx) ->YgVf s t ->YgVw s t.
Proof.
intros D start Site M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &Prefix&_)R Order Sponge Arena Copy Logs Ranges Buf Run Bad(j&W&Cases).
exists j;split;[exact W|].
destruct(classic(YbS s t j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
destruct Cases as[Done|(pc&op&Pc&Fetch&Other)];[contradiction|].
exists pc,op;refine(conj Pc(conj Fetch(conj Other _))).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(Ym9 s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybp(YaZ s)pc)in*.
pose proof R as(hp&_&_&_&Ptr&_&Max&BT&Tx&Fence&Msg&Bound&Bs&_).
change(w2n Yy)with scratchStart in Max.
pose proof(Yk6 _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
assert(NotLog:~(160<=w2n op<=164)).
{ intro Range.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YgVv start en u t root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log builder msg fence first M0 Dispatch Range Fetch M Nest Xs(Buf ev Ev)Arena Copy(YxO s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl R) (Yta s en bs tx msg fence first ev eq_refl(Logs ev Ev))Call End)as(Target&Marks).
destruct Bad as[(Before&After)|Damage];[exact(After(Target Before))|apply Marks].
destruct Damage as(spec&h&r&stop&broken&Kind0&H&Slot&Tr&Rest).
exists spec,h,r,stop,broken;refine(conj Kind0(conj H(conj Slot(conj _ Rest)))).
exact(Yfc s en h r Tr eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
split;[|exact NotLog].
apply NNPP;intro Excluded.
assert(Kind:(w2n op=64 \/w2n op=92) \/Ylf op \/Ynd s(w2n op)).
{ apply NNPP;intro No.
assert(Case:YIE(w2n op))by(exact(YgBh _ op(fun A=>No(or_intror(or_introl A))) (fun B=>No(or_introl(or_introl B)))(fun T=>No(or_introl(or_intror T)))Other)).
destruct(YgEY s _(fun B=>No(or_intror(or_intror B)))Case)as[Writers|(_&Fail)].
- exact(Excluded Writers).
- exact(Ranges _ Fail). }
assert(Fields:YgVk en u ev tx).
{ destruct Kind as[Lookup|Rest].
{ exact(YgVo input ctxt s0 k en u root stack ev rec tail l(w2n op)bs tx msg fence first D Dispatch Lookup Fetch M Nest Xs(Yib s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill)))) (owned_packet_frame s en _ _ _ _ _ eq_refl Prefix)Call). }
apply(YgVm en u ev bs tx ltac:(lia)).
destruct Rest as[Ar|Mem].
- exact(YgVl input ctxt s0 k en u root stack ev rec tail l op bs D Dispatch Ar Fetch Bs ltac:(lia)Nest Xs Call).
- destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
exact(YgVt input ctxt s0 k en u ev rec op bs hp D Dispatch Mem Fetch Ptr Max Sponge M Arena(Buf ev Ev)Fe Gap(proj1 Xs)Call). }
destruct Fields as(Active&Low&High).
assert(Keep:YgVk s t ev tx).
{ split;[change(YF(Yj t)ev);rewrite End;exact Active|].
split.
- intros h H MaxH a L U;rewrite(f_equal memory End:memory t=memory u);exact(Low h H MaxH a L U).
- intros a A;rewrite(f_equal memory End:memory t=memory u);exact(High a A). }
destruct(YgVn s t ev bs pl rows n bo arr tx log builder msg fence first R Order Ev Keep)as(Target&Marks).
destruct Bad as[(Before&After)|Damage];[exact(After(Target Before))|exact(Marks Damage)].
Qed.
End QbbU.
Module QbbV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbZD QM7 QbTN QT QU QgH QdX QV9 Qan QaF Qah QaV Qfp QtB QdJ QQ Qba Qbu Qbc QeU Qac Qai Qay QJ QaU Qab Qaj Qgz QY QN QJ8 QG Qao Qkh QfP.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgVy input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yna ev rec addr ->Yfq ev rec addr ->YO2 ev addr ->w2n rec<=w2n addr ->cellP s ev rec addr(memory s addr) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yx _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct YzL as(Cc&Ka&Kc).
exact(YgRu false input ctxt s0 k _ Yka YBD h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct YzL as(Cc&Ka&Kc).
exact(YgRu false input ctxt s0 k _ Yka QiD.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(YgRu true input ctxt s0 k _ YAy size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main sys en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main sys en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QbbV.
Module QbbW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QXY QbbV QZ QT QeY Qan QaF Qaa QaG QbD Qah QQ QbF Qba Qbu Qbc Qai QJ QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Lemma YgVz input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YeD s ->Yad s ev ->YZ s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main Kind Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Live as(N&J& ((Ev&Cur&Empty&St) &L) &Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(YcS s ev rec Sx)as Rec.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct(Ywc s ev Buf Arena(Copy ev Ev))as(H32&_&_&Align&_).
assert(Price:exists code,YVa code=(n2w op:word 64)).
{ destruct Kind as[->|[->| ->]];[exists ReadBalance|exists ReadHash|exists ReadSize];reflexivity. }
destruct Price as(code&Id).
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Site(surjective_pairing(evaluate(main,sys)))Call))as Low.
destruct(YgEz code input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D M Sys Site Time Copy Buf Live Floor U P ltac:(now rewrite Id)Call Low(ex_intro _ _(conj H32 Align)))as(((New&_) &Obs) &_).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,Yq in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold Yl.
refine(YgVy input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ D Kind Sys Site U P Time Floor Order N Rec J Ix L _ _ _ _(conj Sx(conj _ eq_refl))Fetch Call).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- destruct St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&_).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;rewrite Off by lia;lia.
Qed.
End QbbW.
Module QbbX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy QbbW QmB QbYS QZ QT Qan QaF Qcm FrameIterationWork QbS Qam QaG QbD Qzs QoL QQ Qbc Qai Qay QoY QlP QJ Qab QY QN QG Qao Qar.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgW0(s t:S)msg:Prop:=forall j pc(op:word 8),source_work YA YR s=Some j -> ~YbS s t j ->eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w op)) ->w2n op=49 \/w2n op=63 \/w2n op=59 -> (exists ev,YF s ev/\Yl s ev 112=panSem.Word msg/\ YF t ev/\Yl t ev 112=panSem.Word msg) /\ Yl t msg 32<>Yl s msg 32.
Lemma YgW1 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->YZ s ->YeD s ->(forall e,YF s e ->Yad s e) ->evaluate(YR,s)=(None,t) ->Yxn s msg bs ->~Yxn t msg bs ->YgW0 s t msg.
Proof.
intros D start main Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)Joint Arena Copy Buf Run Located Bad j pc op W Non Pc Fetch Kind.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(Ym9 s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybp(YaZ s)pc)in*.
pose proof(Yk6 _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YpY bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YF s child)in E';unfold YF in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k en bs tx D(reached_trans _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
destruct(YgVz input ctxt s0 k sys en u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Sys Dispatch U P Time Floor Order(conj Nest(conj(conj Xs(conj(Yib s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))(conj(conj(proj1 Live)L)Ix)))Copy(Buf ev Ev)Arena Fetch Call)as(New&Ptr&High).
assert(Et:YF t ev)by(change(YF(Yj t)ev);rewrite End;exact New).
assert(Keep:Yl t ev 112=Yl s ev 112)by(unfold Yl;rewrite(f_equal memory End:memory t=memory u);exact Ptr).
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
assert(Diff:Yl t pm 32<>Yl s pm 32).
{ intro Same;apply Bad;intros child Act.
unfold YF in Act,Et;rewrite Et in Act;injection Act as<-.
exists pm,addr;exact(conj(eq_trans Keep Slot)(conj(eq_trans Same Field)(conj Key Place))). }
destruct Place as[->|Above].
- split;[exists ev;rewrite Keep;auto|exact Diff].
- exfalso;apply Diff;unfold Yl;rewrite(f_equal memory End:memory t=memory u);exact(High _ Above).
Qed.
End QbbX.
Module QbbY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QI5 QbbU QmB QbbE QbbX QT Qan QaF Qcm FrameIterationWork QbS Qam QaG Qzs QoL QQ Qbc Qai Qay QoY QlP QJ QY QN QG Qao.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgW2(s t:S):Prop:=exists j pc(op:word 8),source_work YA YR s=Some j/\ ~YbS s t j/\eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w op)) /\ (w2n op=49 \/w2n op=63 \/w2n op=59).
Definition YgW3(s t:S):Prop:=YgVw s t/\~YgW2 s t.
Lemma YgW4(s t:S)tx msg:YgVw s t ->YgW0 s t msg -> (YgW2 s t ->Ygc s t tx msg) ->YgW3 s t.
Proof.
intros Res Root Keep;split;[exact Res|intro Hit].
pose proof(proj1(Keep Hit))as Same.
destruct Hit as(j&pc&op&W&Non&Pc&Fetch&Kind).
exact(proj2(Root j pc op W Non Pc Fetch ltac:(tauto))Same).
Qed.
Lemma YgW5 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->evaluate(YR,s)=(None,t) ->YgW2 s t ->Ygc s t tx msg.
Proof.
intros D start main Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)Joint Run(j&pc&op&W&Non&Pc&Fetch&Kind).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(Ym9 s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybp(YaZ s)pc)in*.
pose proof(Yk6 _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YpY bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YF s child)in E';unfold YF in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k en bs tx D(reached_trans _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
pose proof(YgVW input ctxt s0 k sys en u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Sys Dispatch U P Time Floor Order Nest Lo(conj Xs(conj(Yib s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))Ix L Fetch Call)as Effect.
exact(YhC s en t tx msg(YgX s en tx msg eq_refl) (YhC en u t tx msg(proj2 Effect) (YgX u t tx msg End))).
Qed.
End QbbY.
Module QbbZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QbYl Qbb4 QT QU QgH QdX QaF Qap QaG QaV Qfp QQ Qbc Qay QJ Qab Qaj QtD Qgz QN QJ8 Qao QfP.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YgW6 {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:List.In op YDf ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yfq ev rec addr ->let Q:=YIG bs pl rows n bo arr tx log builder msg fence first a in(forall h y r,reached main start(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->Q y/\cellP y ev rec addr(memory a addr)) ->evaluate(Yz,a)=(None,out) ->Q out/\YF out ev/\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x/\cellP x ev rec addr(memory a addr) ->Q y/\cellP y ev rec addr(memory a addr)).
{ intros x y SF(I&St);split;[exact(YgVF bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z/\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(I& ((E&_) &_) &_&Same).
exact(conj(YgVF bs pl rows n bo arr tx log builder msg fence first a z(set_locals(locals a)z)eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz& ((Ez&Cz&Bz&Sz) &_) &_&Same).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
destruct(Ypr entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv&Keep).
split.
2:{ split.
- unfold YF;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(YgVF bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(YgVG bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+intros key I;apply Keys;apply in_or_app;now left.
+intros loc Hi;apply Words;lia.
Qed.
End QbbZ.
Module Qbba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfa QVo Qgu QZ QT QU QoG Qaa Qap QaG QaV Qbo QQ Qbc Qfx QJ Qab QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
  Theorem YgW7 {F} root(start s t:state 64 F)ev msg target r(P:state 64 F->Prop):reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev -> (w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yl s ev 112=Word msg ->Yl s msg 32=Word target -> (forall x,P x ->YF x ev) -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall stmt x y o fuel,Yeo(effect_function YcN fuel)stmt=true ->mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaX o ->P y) -> (forall en z v,reached root start(Yh guestFn_get_account)en ->Ya en(strlit "addr")target ->P en ->evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yah r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YrS,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase YrS s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase YrS s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yl mid ev 112=Word msg).
{ unfold Yl;rewrite(YfZh s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid msg 32=Word target).
{ unfold Yl;rewrite(YfZh s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YF3]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YF3])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZi mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YF3](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YI _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yip(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End Qbba.
Module Qbbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbFs QbYl Qlu QbZD QEb Qbb4 Qbba QZ QT Qkq Qan Qah QrX QmG Qf8 QaV Qfp QtB QdJ QdE QQ Qba Qbu QeU Qac Qai QJ QaU Qaj QY QN Qkc QG Qkh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YgW8 input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Ycv bs target ->Yna ev rec addr ->w2n rec<=w2n addr ->let P:=fun s=>cellP s ev rec addr(memory h addr) /\ YIG bs pl rows n bo arr tx log builder msg fence first h s/\rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Cl High P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YgW7 body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cell&Rows&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cellP_data x y ev rec addr _(f_equal(@Yx _)F)Cell)|].
split;[exact(YgVF bs pl rows n bo arr tx log builder msg fence first h x y F Rows)|].
exact(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cell&Rows&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Y56 stmt x y ev rec fuel o addr _ Check Mx Fr Gap Cl Cell Call Flow)|].
split;[exact(YgVI bs pl rows n bo arr tx log builder msg fence first stmt h x y ev rec fuel o Check Mx Fr St Call Flow Rows)|].
exact(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cell&Rows&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yet en bs tx target).
{ destruct TK as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
pose proof(proj2(YgMW input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key))as Keep.
split;[exact(YOS en z ev rec addr _ Fr Gap High Cell(proj1(proj1 Jz))Keep)|].
split.
{ refine(Y6n bs pl rows n bo arr tx log builder msg fence first h en z Rows _).
exact(YgQg input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor target Kp Kb Key(proj1 Rows)). }
split.
+exact Jz.
+exact(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End Qbbb.
Module Qbbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbYl QbX9 QbbZ Qbbb QZ QT QdX Qan QaF Qaa QaG Qah Qfp QtB QdJ QQ Qba Qbu QeU Qac Qai QJ Qaj QY QN QG Qkh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YgW9 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->Yz8 s ev msg bs ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->YIG bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\memory t x=memory s x.
Proof.
intros D start main body Sys At U V Time Floor Order N(cm&target&C&Target&TK&Place)Lo J Ix L Fetch Call x Where.
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 L)as(hp&_&_&_&_&_&Top&_&_&_&Msg&Bound&_).
change(w2n hp<=scratchStart)in Top;lia. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof(proj1(proj1 J))as Sx.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yna ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
refine(YgW6 main sys s t ev rec 71 x bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Gap Lo Hd _ Call).
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(YgQb bs pl rows n bo arr tx log builder msg fence first h h(proj1 Lh)eq_refl)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
assert(Chx:cellP h ev rec x(memory h x))by(rewrite Mem;exact(cellP_data s h ev rec x _(f_equal(@Yx _)Eq)Cell)).
destruct(YgW8 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b x D Sys Site U V Time Floor Order N Lim Ch Th TK Cls ltac:(lia) (conj Chx(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))))Run Good)as(Cy&By&Jy&_).
rewrite Mem in Cy.
exact(conj(Y6n bs pl rows n bo arr tx log builder msg fence first s h y(YgQb bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)By)Cy).
Qed.
End Qbbc.
Module Qbbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QaD QI5 QZ QT QU QJ2 Qaa QaE QiN QQ QcF Qm5 Qs2 Qbh QaJ QN Qau Qat Qb9j QaT Qae QbE Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YgWA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->(forall spec,call_mark spec ->record_offset sp<>record_offset spec) ->Yl s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Ygc s t tx msg.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Post Sp Off Field M T Body.
destruct(Ybv _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\ forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->YD b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yau(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Ylk s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End(proj1(YfV _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(Ywu s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YD,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YD b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
refine(YgNN s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold Yl;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Yba s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yo item<>Yo q).
{ rewrite map_app in ND;pose proof(proj1(YOZ _ _ ND))as Dist;rewrite map_app in Dist.
exact(Yf3m s tx _ _ Tx(proj2(YOZ _ _ Dist))sp spec _ _ Sp Member(Off spec Kind)Sl(proj1 Binding)). }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.
Lemma YgWB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp next:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->YUo s t hp next log ->Ygc s t tx msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&TF&FM&MF&FH&_&_&_&Tx&_&Group&_)Post Hp After D B W.
unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
refine(YgNN s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold Yl;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Yba s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(proj2(proj1 Group q I)log YP b len Own Seg)as Apart.
unfold YD in Cell;unfold YU in Apart;apply W;lia.
Qed.
End Qbbd.
Module Qbbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qlu QbNs QZn Qas QZ QT Q9Y QU QQq Qwr Qvo Qaa QaE QiN QnT QQ Qhl Qac QbO QJ Qab QcF Qb3h Qb8s QbM8 QlH Qks Qajr Qnc QaR QN Qau Qat QG Qaz QaT Qae Qfu QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YVh {F}(s t:state 64 F)bs tx msg fence first owns:Yj t=Yj s ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Eq Rt.
apply(Yji s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(Yj t)a=memory s a);now rewrite Eq.
Qed.
Lemma YgWC {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns:mapped s ->Y7 s bs tx msg fence first owns ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->owns log YP ->YvC s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yl s tx 64=Word tab ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->memaddrs en=memaddrs s ->be en=be s ->YUo s en hp top log ->Y7 en bs tx msg fence first owns/\Yn en top/\Yl en tx 64=Word tab/\exists r,Yo r=tab/\YaT en top r.
Proof.
intros M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Ydo s hp h H Ptr)as Eq;subst h.
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YZm s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+unfold Yl;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(Y0U en hp top r);[|exact(proj1 Span)].
apply(Yfc s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjz s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YD,YU in*;lia.
Qed.
Theorem YgWD {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbN s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yfz s t bs tx msg fence first.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:Y7 s bs tx msg fence first owns)by exact(YrV s bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(Own:owns log YP)by(right;left;left;unfold YbE;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEM QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
assert(Buf:owns(YE bs)64)by(right;left;left;unfold YbE;right;right;right;left;left;left;split;reflexivity).
destruct(Yf1T en fin bs tx msg fence first(Build_record_table 64 52 56 8)tab(YE bs)value rv owns ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto) (path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (YfwV en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)Se Te Ke Ve Ev)as(Pfin&_).
exact(YVh fin t bs tx msg fence first owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfrL QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YZm s t bs tx msg fence first hp hp owns log Pair H _ Al(conj(N.le_refl _)Lim)Before After Own _ _ Dom Byte _).
*unfold Yn;rewrite Glob;exact H.
*now rewrite Glob.
*now rewrite Glob.
*intros a _ _;now rewrite Mem.
+destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
apply(YVh fin t bs tx msg fence first owns Ft).
refine(proj1(Yf0q en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields(Build_record_table 64 52 56 8)tab rv owns ltac:(intros;now right)Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te Ev _)).
intros _ h q _((_&Field) &_)Ready;change(Yl en tx 64=Word(Yo q))in Field;rewrite Se in Field.
assert(q=r)by(apply(Yba en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End Qbbe.
Module Qbbf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QI5 Qbb7 Qbbd Qbbe Qas QZ QT QU Qvo QaE QQ Qac QJ QgY QbM8 QlH QaJ QN QG Qaz QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgWE {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbN s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ygc s t tx msg.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEM QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(YhC s en t tx msg(YgWB s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp next R Pen H After De Be Jf)_).
refine(YhC en fin t tx msg _(YgX fin t tx msg Ft)).
refine(YgWA en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen(Ycu t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfrL QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YgVL s t tx msg Same Dom Byte).
+destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(YhC s en t tx msg(YgWB s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp next R Pen H After De Be Jf)_).
refine(YhC en fin t tx msg _(YgX fin t tx msg Ft)).
refine(YgWA en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen(Ycu t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End Qbbf.
Module Qbbg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QI5 QFa Qbbf QbO3 Qas QU QME QwW Qvo QgJ QaE QQ Qk2 Qaf Qaq QbME QJ QgY QaJ QN QG Qaz QaA QanS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YgWF {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=Yfwr::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YE bs) ->YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Ygc u t tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeVt u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfwq u f Yfwr rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yc2 u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(YhC u en _ tx msg(YgX u en tx msg eq_refl)_).
refine(YhC en z _ tx msg _(YgX z(empty_locals(set_locals(locals u)z))tx msg eq_refl)).
refine(YgWE start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycu(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qk2.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVv)as ->.
destruct(YfrR false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVw)as ->.
right;exact(conj Visit Body).
Qed.
End Qbbg.
Module Qbbh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbt Qbf QaB QI5 QbaB QFa QbO5 QbIo QbFi Qbbg QeS Qas QT QU Qyx Qeu Qwr Qvo QnC QgJ QaE QQ Qba Qax Qac QJV Qk2 QJ QgY QY QaJ QN SiteTracker QG Qaz Qbz QIJ Qae Qad.
Import QC5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Theorem YgWG {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YAC e ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Ygc e t tx msg.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YAC Yh guestFn_set_transient_storage body]in Run.
destruct(Yxm YAC e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVz)as ->.
destruct(YjU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YGf(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YD2 e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YgU2 e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia) (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-Ygc _ ?last _ _=>pose proof(Ycu last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;refine(YhC e t2 last tx msg _(YgX t2 last tx msg eq_refl))end.
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(YhC e x2 t2 tx msg Pair2 _).
exact(YgWF start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yed _ _ _ _ _ _ _ _ Yey D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(Yd8(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaG(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeTd _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply YeLJ;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(stop:=Yac h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YxN x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yac;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-Ygc _ ?last _ _=>pose proof(Ycu last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;refine(YhC e t4 last tx msg _(YgX t4 last tx msg eq_refl))end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(YhC e x2 t4 tx msg Pair2 _).
refine(YhC x2 x5 t4 tx msg _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(YgNO x2 x5 bs pl rows n bo arr tx log builder msg fence first h RM2 RM5 _(eq_trans D5 D4') (eq_trans B5 B4) (fun a _=>Keep a)).
unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YgWF start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qbbh.
Module Qbbi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QlK Qfa Qbf QbYl QbZD QI5 QbO9 Qtq QMm QbO7 Qbb4 QFa QbIn Qbbh QbO6 QbIq QbOa QbIp Qas QZ QT Qa4 QD2 Qvo Qaa Qap QFc QgJ QaE QaV Qfp QsI QQ Qba Qzo Qf2 Qac QdF Qk2 QJ Qaj Qfz Qb5m QY QN Qau QzW SiteTracker QG QMy Qkh Qaz Qbz Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgWH {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab) ->scratchStart<=w2n rec ->(Yna ev rec addr/\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->YIG bs pl rows n bo arr tx log builder msg fence first h t/\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YD tx 72(tx+n2w 64)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YD in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\YIG bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ exact(YgVH bs pl rows n bo arr tx log builder msg fence first h x y(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x)))))PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(YzW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
pose proof(YgQb bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(YgVG bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YD9 _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YxN x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y5j x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof(Y5j x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(proj1 PairX)as(top&_&_&_&Ptr&_).
refine(Y6n bs pl rows n bo arr tx log builder msg fence first h x z PairX(YgQc bs pl rows n bo arr tx log builder msg fence first x z top(proj1 PairX)RMz Ptr D B _)).
intros;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YOS x z ev rec addr _ Fr Gap(proj2 Clear)Current(YKu x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeW8 h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YOS x z ev rec addr _ Fr Gap(proj2 Clear)Current(YKu x z ev rec Fr Gap(Yfh8 x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ At))as Hit.
destruct(Yfwu start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YfyY bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(Yc2 x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Y6n bs pl rows n bo arr tx log builder msg fence first h x z PairX(conj RMz _)).
refine(YhC x en z tx msg(YgX x en tx msg eq_refl)_).
exact(YgWG start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(Yc2 x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qbbi.
Module Qbbj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbYl QbbZ QFa Qbbi Qas QZ QT Qag QZl QdX QwK QRA QKZ QazB QazA QD2 QKm Qvo QaF Qaa Qap QaG QazD Qzs QaE Qaxd Qfp QQ Qbc Qac Qai Qct Qaf Qc4 QJ Qaj QY Qaxc QN QG Qkh QaT QdB.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YgWI input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya9 s ev rec ->Yb7 s tx ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) -> (Yna ev rec addr/\w2n rec<=w2n addr) ->Yfq ev rec addr ->cellP s ev rec addr(memory s addr) ->YIG bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeWY input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(YgW6 main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 9)Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiU s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YgWH start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
exact(Y6n bs pl rows n bo arr tx log builder msg fence first s h y(YgQb bs pl rows n bo arr tx log builder msg fence first s h R Eq)Reg).
Qed.
Theorem YgWJ input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Y3b s ev rec ->Yb7 s tx ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->YIG bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\memory t x=memory s x.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call x Where.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yna ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YgWI input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Fields Rows Fetch Call(conj Cls RxBound)Hd Cell).
Qed.
End Qbbj.
Module Qbbk.
Import QnM Qac Qb4 QeJ Qba6 QI8 Qp2 Qb8m QqS Qbap QA1 Qup Qbaw QE5 QbWs QnJ QdZ QZl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy QI5 Qbb3 QbbF QbbU QbXa QbbY QmB Qbbc QFa QbYS Qbbj Qas QZ QT Qaw Qan Qvo QaF Qcm FrameIterationWork QbS Qam QaG QbD Qah Qzs QaE QoL QtB QQ Qbu Qbc Qai Qay QoY QlP QJ Qab QY QN QG Qao Qaz QdB Qar.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgWK(s:S)bs pl rows n bo arr tx log buf(address:word 64)msg fence first:Prop:=exists head cell dir floor packet stop,YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s/\ w2n log<=w2n bo/\w2n bo+88<=w2n arr/\w2n log<=floor/\w2n tx+72<=w2n address.
Definition YgWL(s t:S):Prop:=exists j pc(op:word 8),source_work YA YR s=Some j/\ ~YbS s t j/\eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w op)) /\ (w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255).
Lemma YgWM input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log msg fence first buf address lo items kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->YZ s ->YeD s ->(forall e,YF s e ->Yad s e) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yb7 s tx ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->w2n YG<=w2n pl ->Ybe start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgWK s bs pl rows n bo arr tx log buf address msg fence first ->YbF s msg ->YgC s tx -> (forall e,YF s e ->Ykl s bs tx msg fence first e) ->evaluate(YR,s)=(None,t) ->Yxn s msg bs ->YgWL s t ->Ygc s t tx msg/\Yxn t msg bs.
Proof.
intros D start main builder Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)Joint Arena Copy Buf KeyGap After Fields Rows SP Nib Kpl PL Kglobal Layout Context85 Warm Marks ResLog Run Located(j&pc&op&W&Non&Pc&Fetch&Kind).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(Ym9 s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybp(YaZ s)pc)in*.
pose proof(Yk6 _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YpY bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YF s child)in E';unfold YF in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k en bs tx D(reached_trans _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch.
assert(J:rj_inv en ev rec tail l bs tx msg fence first en).
{ exact(conj Xs(conj(Yib s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl))). }
assert(Both:Ygc en u tx msg/\YF u ev/\Yl u ev 112=Yl en ev 112/\ (forall x,w2n ev+280<=w2n x ->memory u x=memory en x)).
{ destruct Kind as[Kind|[Kind|[Kind|[Kind|[Kind|Kind]]]]];rewrite Kind in Fetch.
- pose proof(YgW9 input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Dispatch U P Time Floor Order Nest(Located ev Ev)Lo J Ix L Fetch Call)as Effect.
destruct(Effect _(or_introl eq_refl))as((_&Records) &Act&Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x(or_intror Above))))))).
- split.
+exact(proj2(YgVY input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy(Buf ev Ev)Sys Dispatch U P Time Floor Order Nest Lo J Ix L Fetch Call)).
+exact(YgVE input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D KeyGap After Sys Dispatch U P Time Floor Order(conj Nest(conj J(conj(conj(proj1 Live)L)Ix)))Copy(Buf ev Ev)Arena Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(Yc2 s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After eq_refl Rows)as Ren.
pose proof(YgWJ input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items D M0(Qaw.Yaa guestAst _ s0 D)Sys Dispatch Cut U P After Fe Gap Lo(proj1 Xs)Fields Ren Fetch Call)as Effect.
destruct(Effect _(or_introl eq_refl))as((_&Records) &Act&Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x(or_intror Above))))))).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ywc s ev(Buf ev Ev)Arena(Copy ev Ev))as(Len&_&_&Mod&_).
exact(YgV2 input ctxt s0 k lower sys en u bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb D M0(Qaw.Yaa guestAst _ s0 D)Sys Dispatch Time U P SP Nib Kpl PL Fr Sep(conj Live(ex_intro _ _(conj Len Mod)))L(proj1 Ix) (Located ev Ev)Fields Warm(YgNJ s en tx eq_refl eq_refl eq_refl Marks)Kglobal(Yj6 start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)Fetch Call).
- destruct Context85 as(head&cell&dir&floor&packet&stop&Gs&O&BA&Low&Older).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ywc s ev(Buf ev Ev)Arena(Copy ev Ev))as(Len&_&_&Mod&_).
pose proof(YjX input ctxt s0 k sys _ s D Sys Site)as HandlerOrigin.
assert(LocalG:YbG s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Gs)(conj(proj1(proj2 Gs))(fun _ _=>eq_refl))). }
exact(YgUw input ctxt s0 k lower sys s en u bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M0(Qaw.Yaa guestAst _ s0 D)Sys Dispatch Time U P SP Nib HandlerOrigin Kpl PL Fr Sep(conj Live(ex_intro _ _(conj Len Mod)))L(proj1 Ix) (Located ev Ev) (Ycz s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl LocalG)KeyGap After O BA Low Older(YgNJ s en tx eq_refl eq_refl eq_refl Marks)Kglobal(Yj6 start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(YgTv input ctxt s0 k main sys en u start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Sys U P(path_mapped _ _ _ _ M0 Sys)Dispatch Fetch(conj Nest(conj J(conj(conj(proj1 Live)L)Ix))) (Located ev Ev)Order Floor Time(Yj6 start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout) (Y8f msg tx s en eq_refl(conj Warm Fields)) (YgNJ s en tx eq_refl eq_refl eq_refl Marks) (Yta s en bs tx msg fence first ev eq_refl(ResLog ev Ev))Call). }
destruct Both as(Records&Act&Slot&High).
pose proof(YhC s en t tx msg(YgX s en tx msg eq_refl) (YhC en u t tx msg Records(YgX u t tx msg End)))as R.
split;[exact R|].
assert(Et:YF t ev)by(change(YF(Yj t)ev);rewrite End;exact Act).
intros child Active;unfold YF in Active,Et;rewrite Et in Active;injection Active as<-.
destruct(Located ev Ev)as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;split;[unfold Yl in Slot|-*;rewrite(f_equal memory End:memory t=memory u),Slot;exact Ptr|].
split;[|exact(conj Key Place)].
destruct Place as[->|Above];[rewrite(proj1 R);exact Field|].
unfold Yl;rewrite(f_equal memory End:memory t=memory u),(High _ Above);exact Field.
Qed.
  Definition YgWN(s t:S):Prop:=exists j,source_work YA YR s=Some j/\ (YbS s t j \/ ~YbS s t j/\exists pc(op:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w op)) /\ ~Ye6(Ybp(YaZ s)pc)op/\ (w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250)).
Lemma YgWO s t:YgW3 s t ->~YgWL s t ->YgWN s t.
Proof.
intros((j&Work& [Clean|(Non&pc&op&Pc&Fetch&Price&Writer&NoLog)]) &NoRead)NoLocal.
- exists j;split;[exact Work|now left].
- exists j;split;[exact Work|right;split;[exact Non|]].
exists pc,op;refine(conj Pc(conj Fetch(conj Price _))).
assert(A:~(w2n op=49 \/w2n op=63 \/w2n op=59)).
{ intro H;apply NoRead;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
assert(B:~(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255)).
{ intro H;apply NoLocal;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
cbn[Yf2 List.In]in Writer;lia.
Qed.
End Qbbk.
Module Qbbl.
Import QbYT QbYS Qae QI5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QcO QU QbSF Qbbk Qgl Qdz QT FrameIterationWork QaF QbS QsB Qcs QfD Qam QaP QQ Qb7 Qbc Qac QaC Qb4 QaZ Qab QlP QJ QN QAF Qa3 Qm2 Qlx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YgWP(s t:S)tx msg bs:Prop:=exists mid fin ep en z,reached YR s Ybo mid/\Yj mid=Yj s/\ Ya mid(strlit "done")(n2w 1) /\evaluate(Ybo,mid)=(None,fin) /\ Yj t=Yj fin/\clock t=clock fin/\ evaluate(epilogue_call,mid)=(None,ep) /\eval ep Yl5=Some(ValWord(n2w 0)) /\ reached Ybo mid Ygx ep/\evaluate(Ygx,ep)=(None,fin) /\ Yj en=Yj ep/\reached Ygx ep Qcs.finish_body en/\ Ygc s en tx msg/\Ygc z t tx msg/\ (Yxn z msg bs ->Yxn t msg bs) /\ ((exists rv,evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) /\Yj fin=Yj z) \/ (exists exn,evaluate(Qcs.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\ exists h u,Yj h=Yj z/\evaluate(Yyh,h)=(None,u) /\Yj fin=Yj u)).
Definition YXH(s t:S):Prop:=exists pc(op:word 8)u,let en:=Ybp(YaZ s)pc in eval s(Ybc(strlit "ev")0)=Some pc/\eval en Yar=Some(ValWord(w2w op)) /\ ~Ye6 en op/\ (w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250) /\ reached YR s Yz en/\evaluate(Yz,en)=(None,u) /\ Yj t=Yj u.
Theorem YgWQ(s t:S)tx msg bs:mapped s ->evaluate(YR,s)=(None,t) ->Yam Yap t=true -> (forall mid ep,Yj mid=Yj s ->evaluate(epilogue_call,mid)=(None,ep) ->Ygc mid ep tx msg) ->Ycs t -> (exists hp,Yn t hp/\w2n hp<=scratchStart/\w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp) ->YgWN s t ->YgWP s t tx msg bs \/YXH s t.
Proof.
intros M Run Again Restore Stack Heap(j&W& [(mid&fin&k&Select&Done&Frame&Finish&_&End&_)| (Non&pc&op&Pc&Fetch&Price&Kind)]).
- left.
pose proof(reached_root YR s)as Iter.
destruct(YbN2 _ _ _ _ _ _ _ _ Iter Run)as(x&y& [= <-] &Sq&Body&Final).
destruct(Ya5 _ _ _ _ Body)as(m&A&B).
change(evaluate(Yex,YaZ s)=(None,m))in A.
rewrite Select in A;injection A as<-.
change(evaluate(Ybo,mid)=(None,y))in B.
rewrite Finish in B;injection B as<-.
assert(Site:reached YR s Ybo mid).
{ eapply reached_child;[exact Sq|apply seq_right_run;exact Select]. }
assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Final in Again;destruct(Yfo _ Again)as(ww&Test&Pos&_).
pose proof(YcJ s fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
destruct(YeuV mid fin Done Finish)as(ep&_&Epi& [(Stop&_)|(Test&At&Arm)]);[contradiction|].
pose proof(YI _ _ _ _ Epi(path_mapped _ _ _ _ M Site))as Me.
destruct(Yg9P ep fin Me Arm)as(en&z&Same&Visit&Exit).
pose proof(YhC s mid en tx msg(YgX s mid tx msg Frame) (YhC mid ep en tx msg(Restore mid ep Frame Epi)(YgX ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:Ygc z t tx msg/\ (Yxn z msg bs ->Yxn t msg bs)).
{ destruct Exit as[(v&R&Eq)|(ex&R&h&u&H&Catch&U)].
- apply(YgPr z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
left;exact(eq_trans End Eq).
- apply(YgPr z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj(f_equal(@clock 64 _)Final) (conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit(conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
- right.
destruct(Ym9 s t j(proj1 M)Run W)as[Clean|(q&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
exists pc,op,u;exact(conj Pc(conj Fetch(conj Price(conj Kind(conj(Yk6 _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W Non Pc)(conj Call End)))))).
Qed.
End Qbbl.
Module Qbbm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qau Qae QZ QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaJ QcF.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaE Qb55 QzU QaR Qb9S Qyg Qb51 QUD Qdz QQ QaD Qb50 QN Qab.
Local Opaque evaluate Yi.
Import QbFl Qvo Qml QcD Qas QbZ QyT QE5 QbOf Qup QQ Qag Qo3.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R:= (fun s prior=>YsC s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Local Abbreviation Rows:= (fun s L=>YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Lemma YgWR prior:R y prior ->YUH lo prior ->exists L,Rows y L/\ (forall r,List.In r L ->YgF prior(Yo r)).
Proof.
intros State Floor.
pose proof State as(rn&rows0&Key&Cap&Dir&Hist&RM&OH&Ext&Cover).
destruct(YfZU prior rows0)as(L&I).
exists L;split.
2:{ intros q InL;exact(proj2(proj1(I q)InL)). }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+intros q Hit;exact(Each q(Sub q Hit)).
+intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.
Lemma YgWS prior:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(epilogue_call,x)=(None,y) ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Run Rm.
destruct(Y9Y x y(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
+exact(YLw x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+apply(YLw w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YLw x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yes5 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
Lemma YgWT prior owns b len:R x prior ->Y7 x bs tx msg fence first owns ->owns b len ->YLa x y log -> (forall h q,Yn x h ->Ybl x h q ->YgF prior(Yo q) ->forall c k,YV q c k ->YU b len c k) -> (forall a,YD b len a ->memory y a=memory x a) /\ (forall h q,Yn y h ->Ybl y h q ->YgF prior(Yo q) ->forall c k,YV q c k ->YU b len c k).
Proof.
intros Rm Rt O Pass Clear.
assert(Sep:YGC x tx log b len).
{ intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn&inners&N&_& (_&outer&_&_&_&Id& (_& (_&SlotO) &_) &_) &Hist&_).
rewrite Name in N;injection N as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite Slot in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ d m S).
}
pose proof(Yf2b x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(YgF prior)Rm Rt O Sep(fun _ T=>T)Clear)as G.
destruct Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
destruct(Pass b len _ Lo Size FitAll G)as(Next&Keep).
split;[exact Keep|]. intros hp r;exact(Yf2d y log b len _ hp r Next).
Qed.
End Replay.
Import Parameters.
Theorem YgWU {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->evaluate(epilogue_call,x)=(None,y) ->Yk4 x y ->YLa x y log ->Ycb x y bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\ exists ws item,Yay x ws item/\Yay y ws item/\YlC pl bs msg item.
Proof.
intros M Low Before After Ord Run(_&_&Dom&Mono)Pass Preserve(ws&item&L&Work&PW&Placed&Loc&C&Gap&prior& (rn&State) &Floor).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=YnU ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YG4 x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:YsC x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)by(exists rn,L;exact State).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(YgWS x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia)Ord Low Reg Before After Run Rx)as Ry.
destruct(YgWR y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/YoH ws item b len -> (forall a,YD b len a ->memory y a=memory x a) /\ (forall top r,Yn y top ->Ybl y top r ->YgF prior(Yo r) ->forall c k,YV r c k ->YU b len c k)).
{ intros b len O.
refine(YgWT x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Yba x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YU,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+pose proof(Gap c k b len ltac:(do 7 right;exists r;auto)S)as Clear.
unfold YU in*;tauto. }
assert(New:Yay y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(Yjd x y hp stop ws item Cache Grow _ Dom Byte _).
+exact(Yao _ _(proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj(proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YD,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YRo y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold YU in*;tauto.
Qed.
End Qbbm.
Module Qbbn.
Import Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcD QmW Qiq Qas QT Qag FrameIterationWork Qa3 Qap Qbp QeR QaP QQ QaH Qb4 QJ Qab QN Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import QyT QE5 QFa Qb56 QaE.
Import Qgl QaA QgH Qh6 QbQ Qb4 QN QQ QtD Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA1 Qb5 QaG Qb51 Qas QaE Qdu QbWs.
Lemma YgWV {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->Ycs t ->evaluate(Yyh,s)=(None,t) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Ms Stack Run Storage.
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(YnY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yvn en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
assert(J:forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(Yj6 start u(set_locals(locals s)u)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl).
destruct(Yj6 start s en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Storage)as(ws&item&Ls&Work&PW&Placed&Loc&Cx&SepL&Rows).
clear A. pose proof Cx as((h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory en a)by(intros;apply Words;change(w2n Yy)with scratchStart in Max;lia).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yn u hp)by(unfold Yn;rewrite Keys;[exact H|unfold Yjt,Ynv;cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhg en u ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cx Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(YxN en u hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;unfold Yjt,Ynv;cbn;tauto|apply Keys;unfold Yjt,Ynv;cbn;tauto|exact D|exact B|exact W]. }
split.
+exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(Yjd en u hp hp ws item R(N.le_refl _)_ D B _).
*set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao(strlit "ws")allow _(YnY,en)(proj1 Ms)_ _ _ Body);vm_compute;reflexivity.
*intros c len q Seg Fit;apply W.
pose proof(Yl7 en hp ws item L R c len Seg)as(_&_&End).
unfold YD in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(Ysg en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
*apply Keys;unfold Yjt,Ynv;cbn;tauto.
*apply Keys;unfold Yjt,Ynv;cbn;tauto.
*intros q Cell;apply W;exact(YuH en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.
End Qbbn.
Module Qbbo.
Import Qab QU QaG QJ QAJ QvD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QN Qap QQ QaQ Qb2 QoL QrX QbD QA1 QBa Qas QbOs QdU QZ QT QbS3 QbOt QbS4 QPW Qc8 QL9 Qcs Qey QfB QY5 Qct Q1J QtD Qdu Qb5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbWt QE5 QaE QtL.
Theorem YgWW {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ya9 s child rec ->Yju s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YX7 s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcG s parent previous ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->Ywe s parent fence -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->C s -> (forall u,Yj u=Yj(YfY s parent previous) ->reached finish_body s YeJ u ->YF u parent ->Ya u(strlit "kind")kind ->Ya u(strlit "child")child ->Ya u(strlit "msg")message ->mapped u ->G u ->C u ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ycx u bs tx msg fence first[(parent,previous)] ->YcG u parent previous ->Ywe u parent fence ->forall p v o,(p=YjW \/p=YlG) ->reached finish_body s p u ->evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->C v) ->C t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
intros Layout Before After Cs Arms.
refine(YgLn initial bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After s t child rec parent previous kind message result M Cs Stack Link Kind Fr Flow Run _).
intros u Frame At Ev Ki Ch Ms Off Size Mu Lu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
split;[exact(Arms u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok)|].
intro Eq;subst o.
exact(Yg8y head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm).
Qed.
End Qbbo.
Module Qbbp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcD Qb56 QyT QFa QE5 QbWt Qas QZ QCd Qa4 QUR Q7x QDD QzB Qap Qakt QrX QaE Qbo QeR QQ QU4 QAJ Qka QvD QSY QbEX QN Qau QMy Qae Qby QSt Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import QcD Qb56 QyT QFa QE5 QbWt Qas QZ QCd Qa4 QUR Q7x QDD QzB Qap Qakt QrX QaE Qbo QeR QQ QU4 QAJ Qka QvD QSY QbEX QN Qau QMy Qae Qby QSt Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcD Qb56 QyT QFa QE5 QbWt Qas QZ QCd Qa4 QUR Q7x QDD QzB Qap Qakt QrX QaE Qbo QeR QQ QU4 QAJ Qka QvD QSY QbEX QN Qau QMy Qae Qby QSt Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section ReturnStorage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YgWX(a b:state 64 F)hp stop:table_heap_frame a b hp stop -> (forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->Layout a ->Layout b.
Proof.
intros Frame Keep(ws&item&Ls&Work&PW&Placed&Loc&C&SepL&Rows).
pose proof Frame as[Ptr Hb Align Span BG TG D B W].
pose proof C as((h&H&A&Cap&L&R) &KeyAway&BufAway&ptr&old&fresh&warm&Lay&Sep).
pose proof Lay as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in Ptr;rewrite H in Ptr;injection Ptr;auto).
assert(ptr=hp)by(unfold Yn in Ptr;rewrite P in Ptr;injection Ptr;auto).
subst h ptr.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhg a b ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(YxN a b hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Ls Rows Frame(fun k I=>Keep k(or_intror I))Before After). }
split.
+exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj L _)))).
refine(Yjd a b hp stop ws item R(proj1 Span)_ D B _).
*apply Keep;now left.
*intros c len q Seg Fit;apply W.
pose proof(Yl7 a hp ws item L R c len Seg)as(_&_&End).
unfold YD in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists stop,old,fresh,warm;split;[|exact Sep].
refine(Ysg a b bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Hb Align Span BG TG D B _).
intros q Cell;apply W;exact(YuH a bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay q Cell).
Qed.
Lemma YgWY(s t:state 64 F)ev rec:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(Yqd,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(YfS8 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgWX s t hp top _ _ Ls).
2:{ intros k I;refine(YbU k _(YbM k 8)Yqd _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yrv;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YWg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Ydeg s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem YgWZ(s t:state 64 F)p ev rec r: (p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->Layout s ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Layout t.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YgWY s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt0(YBg p)u t ev rec 1 r(YdfJ p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
apply(YgLh start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t D B);[|exact Low|exact GU].
intros k I;refine(YbU k _(YbM k 8)(YBg p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
End ReturnStorage.
End Qbbp.
Module Qbbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QaD Qb9V Qb9Z Qb90 QjU Qb2 QT Qa4 QU Qve Qwr Qvo Qap QaE QQ QbEB Qay QcF Qb8x QN Qau Qat Qao Qae QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgWa {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L child bound account storage ret:mapped s ->w2n log+YP<=w2n tx ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Ch Fr Access Links Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yaz YA(Yh guestFn_rollback_child_access)s)as(k&Work).
destruct(YfRA s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Work)as(_&Own&Keep&_&hp&o&f&Initial&Cold).
pose proof Initial as(H&_&_&_&_&_&_&_&_&_&_&Bind&_&Gr0&_).
assert(Mutable:Yf30 s t tx hp).
{ intros off r I Slot R b len a Seg Cell.
destruct(YY2 off I)as(spec&Tin&_&Eq);subst off.
destruct(Ybv s tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q(o++f))by(apply in_or_app;right;rewrite E;apply in_elt).
assert(q=r)by(apply(Yba s hp hp q r(proj1(proj1 Gr0 q(in_or_app _ _ _(or_introl Iq))))(proj1 R));congruence).
subst q;apply Cold;do 3 right;exists r,b,len;auto. }
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbU key _(YbM key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Keys;exact H).
pose proof(N.le_refl(w2n hp))as Grow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf2j s t bs pl rows n bo arr tx log builder msg fence first L hp hp RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Ydo t hp top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf31 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf12 t hp _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name _;apply Keys.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End Qbbq.
Module Qbbr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qbbq Qml QcD QyT QE5 QbWs QbWt Qas QjU Qb2 QJn QT Qa4 QU Qx5 QDD Qap QaG QaE QQ Qka QvD QbEB Qay Qab QN Qau Qao Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YgWb(s t:state 64 F)child bound account storage ret:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Run(ws&item&L&Work&PW&Placed&Loc&C&Gap&Rows).
pose(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yaz YA(Yh guestFn_rollback_child_access)s)as(k&Debit).
destruct(YfRA s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)as(_&Own&Keep&_).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbU key _(YbM key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
pose proof(proj1 C)as(_&_&_&_&Base&_);unfold sourceBase in Base.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;right;right;right;right;right;split;reflexivity.
+unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _(proj1(proj2 C))(proj1(proj2(proj2 C)))Own).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(proj1 C)as(hp&H&A&Cap&Low&R).
exists hp;split;[unfold Yn;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(Yjd s t hp hp ws item R(N.le_refl _) (Keys _)D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
- exact(YgWa s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L child bound account storage ret M After Rows Ch Fr Access Links Run).
Qed.
Lemma YgWc(s t:state 64 F)child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->evaluate(YiJ,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Move:forall a b:state 64 F,Yj b=Yj a ->Layout a ->Layout b).
{ intros a b;apply(Yj6 start a b bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
apply(Move last(set_locals(locals s)last)eq_refl).
exact(YgWb en last child bound account storage ret M Name Fr(Yi5 s en bound child account storage eq_refl Access)Links Body(Move s en eq_refl L)).
Qed.
Lemma YgWd(s t:state 64 F)ev:mapped s ->YF s ev ->YH ev ->evaluate(Yo9,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Ev Fr Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YgLh start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t D B).
- intros k I;refine(YbU k _(YbM k 8)Yo9 _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
- intros a Bound;apply(YNQ s t ev None(proj1 M)Ev Run).
intros i I;apply Yrv;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia].
Qed.
End Storage.
End Qbbr.
Module Qbbs.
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
Import QE5 Qbbp Qbbr Qas QjU Qb2 QZ QCd QV7 QU QDD Qaa Qap QaG QbD QrX QaE QoL QQ QvD Qay QN Qao QVK QcU QSt.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Theorem YgWe {F}(start s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->C u ->evaluate(YjW,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->C t.
Proof.
intros builder C BL LT Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Cu Run Flow.
assert(Valid:YAa u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YdfL a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf6c a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yl c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNQ a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YfF u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u bound x Mem Dom Be Ra)(conj(Yh6 s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgWc start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a child bound x y M Name Fc Ru(YoC s u child msg Mem Links)Roll Cu)as Ca.
pose proof(YgWd start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT a c parent Ma Act Fr Account Ca)as Cc.
exact(YgWZ start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT c t YAM parent previous r(or_introl eq_refl)Mc Fr Ic FC Cc End Flow).
Qed.
End Qbbs.
Module Qbbt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QbOs QbOt QU Qmt Qmj Qap QfB QrX QUO QQ Qka QRk QCn QY5 Q8g Qey QN QbAg Q74 QPS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YgWf {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcG u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->forall hp old fresh warm,YZ9 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->evaluate(Ydt,u)=(None,t) ->forall q, (YfzO bs tx msg((old++fresh)++warm)parent fence q \/ (w2n q+8<=w2n hp/\forall b len,YcF u parent b len ->w2n q+8<=w2n b \/w2n b+len<=w2n q)) ->memory t q=memory u q.
Proof.
intros C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Run q Q.
set(Extra:=fun a:word 64=>w2n a+8<=w2n hp/\forall b len,YcF u parent b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
set(R:=fun a=>YfzO bs tx msg((old++fresh)++warm)parent fence a \/Extra a).
assert(Sites:YjJ u parent R/\Yws u R).
{ refine(YfzR u child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Extra R(fun _ H=>H) (fun _ H=>proj1 H)_ _).
- intros l data cap Slot Data Cap Fit Low a(_&Away).
apply(Away data(8*cap));right;exists l,cap;auto 8.
- intros b len Seg a(_&Away);apply(Away b len);now left. }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
pose proof(Yf76 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[[B|B]|[B _]];[exact(Yf7E u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia|now left]. }
assert(Away:forall a,R a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[[[Read| ->]|Low]|[Low _]].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all:change(w2n hp<=scratchStart)in Limit;split;[intros i J;apply Yrv;[exact Fr|cbn in J;intuition lia|lia]|apply Yrv;[exact Fr|lia|lia]]. }
exact(Yf7a u t parent child hp R M Fr Gap(proj1(proj1 I))Ch Ptr Limit Band(or_introl(or_introl(or_intror eq_refl)))Away(proj1 Sites)(proj2 Sites)Run q Q).
Qed.
End Qbbt.
Module Qbbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QaD QcD Qju Qhe QbTI QyT QbOf QbOK QE5 QbOt Qbbt Qas QZ Qa4 QU Qmt QQy Qwr Qvo Qmj Qap QfB QrX QaE QnT QeR QQ QY5 QbR Qey Qbh QaJ QN Qau Qat QbAX Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaD QcD Qju Qhe QbTI QyT QbOf QbOK QE5 QbOt Qbbt Qas QZ Qa4 QU Qmt QQy Qwr Qvo Qmj Qap QfB QrX QaE QnT QeR QQ QY5 QbR Qey Qbh QaJ QN Qau Qat QbAX Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YgWg {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,YgDc bs tx msg log(L++(old++fresh)++warm)a ->memory t a=memory s a) ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r&b&len&I&Seg&Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(Yf2u s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydn t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydo t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yz4 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yz4 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yz4 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
Definition YgWh {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:=exists ws item L,Ya1 start ws/\w2n pl+64<=w2n ws/\ Ycm s ws bs/\YlC pl bs msg item/\ YbV s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yhz bs pl bo tx log msg fence L item/\ YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ Yau(YcF s parent)item/\ (forall r,List.In r L ->Yau(YcF s parent)r).
Theorem YgWi {F}(start s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->YeN s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcG s parent previous ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->Ywe s parent fence ->w2n log+YP<=w2n tx ->YgWh start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(Ydt,s)=(None,t) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After(ws&item&L&Work&PW&Placed&Loc&Prefix&Gap&Rows&ItemAway&RowAway)E.
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgWf s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf74 s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbU k _(YbM k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yau(YcF s parent)r ->forall b len a,YV r b len ->YD b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YD in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
refine(YgWg s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
+apply Early;unfold YD in B;lia.
+apply Early;unfold YD in T;lia.
+apply LK;right;right;now left.
+apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcE s hp _ _ _ _ Rep Base Wide b len S)))).
+apply Early;unfold YD in J;lia. }
split.
+destruct Cache as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yjd s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YD in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(Yl7 s hp ws item Low C0 b len(or_intror Seg))))).
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte LK).
Qed.
End Qbbu.
Module Qbbv.
Import QZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW Qas QT FrameIterationWork Qa3 Qap Qbp QaP QaH QJ Qab QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import QFa Qb56 QaE.
Import QN Qap QJ QaQ QA1 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qby Qdu QPW QbRL Qmj Qvo Qmi QbWt QcF Qat.
Lemma switch_packet_live {F}(a b:state 64 F)parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yj b=Yj(YfY a parent previous) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->packet_live a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live b b parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Eq Before After Live.
destruct(YN6 a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L&Rows&Clear).
assert(Mem:memory b=memory a)by exact(f_equal(@memory _ _)Eq).
assert(Keep:forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Eq:globals b=globals(YfY a parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,Ynv,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Keys:forall k,List.In k Ynv ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(Post:YbN b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
{ pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&wm&Ptr&Al&Max&_) &_) &_).
refine(YxN a b hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact Ptr|unfold Yn;rewrite Keys;[exact Ptr|cbn;tauto]|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|intros;now rewrite Mem].
- intros k I;apply Keep;right;apply in_or_app;now right. }
destruct Post as(prior& (rn&State) &Low).
exists prior;split;[exists rn,L;exact State|split;[exact Low|]].
intros hp r P R Reg.
destruct State as(_&_&_&_& (top&os&fs&wm&Lay) &_&Ext&Cv).
destruct(Cv _ Reg)as(q&J&Addr).
pose proof(proj1(proj1(proj1(Ext top os fs wm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
assert(q=r)by exact(Yba b top hp q r Q R Addr);subst q.
intros base len c k Alloc;apply(Clear r J base len c k).
unfold YcF,YeY,Yl in*;now rewrite Mem in Alloc.
Qed.
End Qbbv.
Module Qbbw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qju Qhe QbOf QE5 Qas Qwr Qmj Qap Qat.
Open Scope N_scope.
Import Qbbu QbOo Qbbm QbRL Qb50 QcF.
Lemma YgWj {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo -> (forall ws item,Ycm s ws bs ->YlC pl bs msg item ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yau(YcF s parent)item) ->YgWh start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder(ws&item&L&Work&PW&Pl&Loc&C&Gap&prior& (rn&State) &Floor) (other&Live&_&Clear)Sep.
destruct(YfzC s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior other(ex_intro _ rn(ex_intro _ L State))Live)as(small&Meet&Spec).
assert(Low:YUH lo small)by(intros p R;exact(Floor p(proj1(proj1(Spec p)R)))).
destruct(YgWR s bs pl rows n bo arr tx log address builder msg fence first lo small Meet Low)as(L' &Rows&Only).
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(ExtY top os fs wm Layout)))as Each.
exists ws,item,L';refine(conj Work(conj PW(conj Pl(conj Loc(conj C(conj _(conj Rows(conj(Sep ws item Pl Loc C)_)))))))).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
destruct State as(_&_&_&_&_&_&Ext&Cv).
destruct(Cv _(proj1(proj1(Spec _)(Only r I))))as(q&J&Eq).
pose proof(proj1(proj1(proj1(Ext top os fs wm Layout))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(Each r(in_or_app _ _ _(or_introl I))))as R.
assert(q=r)by exact(Yba s top top q r Q R Eq);subst q.
apply(Gap b len c k);[do 7 right;exists r;auto|exact S].
- intros r I;exact(Clear top r(proj1 Layout)(proj1(Each r(in_or_app _ _ _(or_introl I)))) (proj2(proj1(Spec _)(Only r I)))).
Qed.
End Qbbw.
Module Qbbx.
Import QDD Qab QU QaG QJ QAJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QN Qap QQ QaQ QrX QbD QA1 Qas QbOs QZ QT QbOt QbS4 QPW Qc8 Qcs Qey QfB QY5 Qct Q1J.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbWt QE5 QaE QtL Qmt QbS0 Qbbo Qbbs Qbbp QI8 QzB Q74 QCd Qbbu Qmj Qbbv Qbbw QbRL Qat Qhe QbOf Qju.
Section Child.
Context {F:Type}(initial head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Definition YgWk(s:state 64 F):Prop:=forall child rec parent previous kind message,Ya9 s child rec ->Yju s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YH parent ->Ykl s bs tx msg fence first parent ->forall u,Yj u=Yj(YfY s parent previous) ->reached finish_body s Ydt u ->YF u parent ->Ya u(strlit "child")child ->mapped u ->G u ->C u ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ycx u bs tx msg fence first[(parent,previous)] ->YcG u parent previous ->Ywe u parent fence ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->forall c,evaluate(Ydt,u)=(None,c) ->forall ws item,Ycm u ws bs ->YlC pl bs msg item ->YbV u ws item kb bs pl rows n bo arr tx log builder msg fence first -> ~Yau(YcF u parent)item ->C c.
Theorem YgWl(s t:state 64 F)result:mapped s ->G s ->C s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yg8o bs pl rows n bo arr tx log buf msg fence first s -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) -> (forall rec parent,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->memory s rec=panSem.Word parent ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)) ->YgWk s ->C t.
Proof.
intros M Gs Cs BL LT Pl Bo(Joint&child&rec&parent&previous&kind&message&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog)Flow Run Live Merge.
refine(YgWW head s t child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo Chain Pk Logs Floor Flow Run BL LT Cs _).
intros u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YgWe initial s u v child parent previous o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb BL LT Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu Zero ltac:(now rewrite Mem,Dom,Byte)Lu Arm Ok).
- unfold YlG in Arm,Site.
destruct(Yqn Ydt YuE _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&End).
pose proof(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as LogsU.
assert(Lc:C c).
{ destruct(classic(C c))as[Done|Bad];[exact Done|].
pose proof(switch_packet_live s u parent previous bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Frame BL LT(Live rec parent(proj1(proj2 Stack)) (proj1 Link)))as Safe.
assert(Layout:YgWh initial u parent bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
{ refine(YgWj initial u parent bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Lu Safe _).
intros ws item Placed Loc Prefix;apply NNPP;intro Conflict;apply Bad.
exact(Merge child rec parent previous kind message Stack Link Kind Above Fr Rlog u Frame(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Ev Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ ws item Placed Loc Prefix Conflict). }
exact(YgWi initial u c child parent previous bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Mu Fr Above Ch Iu Cu Pu LogsU Fu LT Layout Succ). }
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu LogsU Fu)as Sites.
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yl c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YB3;cbn;tauto);exact Zero).
exact(YgWZ initial bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb BL LT c v YuE parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Ic ZeroC Lc End Ok).
Qed.
End Child.
End Qbbx.
Module Qbby.
Import Qct Qaj QbJ QbRN Q2V Qb9S Qb55 Qb91 QbZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QN QQ QA1 Qas QT Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaR QbS0 QcE QZ Qup Qno QaE Qab QJ QzL QcK Qgl FrameIterationWork Qdz QsB Qm2 Qb4 QU QfD Qlx.
Import QbSF QE5 QbWs Qbbm Qbbn Qbbx QmB QbSK QmW QI8 Qb2 Qc8 QBa QaQ QoL QaD QbWu.
Section StorageFinish.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start(F:=F).
Let Layout:= (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Definition YgWm(x:state 64 F):Prop:=forall child rec parent previous kind message rest,YaC x child rec((parent,previous)::rest) ->Yju x rec parent previous kind message ->kind<>n2w 2 ->Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykl x bs tx msg fence first parent.
Definition YgWn(x y:state 64 F):Prop:=forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo x Ygx ep ->evaluate(Ygx,ep)=(None,y) ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->mapped en ->G en ->Layout en ->Yk4 x en -> ((exists rv,result=panSem.Return rv/\Yj y=Yj z) \/ (exists exn,result=Exception(strlit "EvmErr")exn/\exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->Layout z \/ (YgWm x/\ (forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yl en ptr 16=panSem.Word(n2w 2) ->Layout z) /\ (Yg8o bs pl rows n bo arr tx log buf msg fence first en -> (exists child rec parent prev rest,YaC x child rec((parent,prev)::rest) /\YgLp x parent msg) ->YgWk start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb en)).
Theorem YgWo(x y:state 64 F):mapped x ->G x ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->~Ya y(strlit "go")(n2w 0) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (exists pre,Yj x=Yj(dec_clock pre) /\clock x<=clock pre/\ Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\ Yb4 start pre/\ YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)) ->Ycs y ->Layout x ->YgWn x y ->Layout y.
Proof.
intros M Gx Lx Fit Before After Low Addr Done Run Go Pl Bo(pre&X&Cut&Sep&Buffer&Joint)Stack Cx Child.
destruct(YeuV x y Done Run)as(ep&_&Epi& [(Stop&_)|(Test&At&Arm)]);[contradiction|].
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YgWU start x ep bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb M Low Before After Addr Epi High Pass Pres Cx)as(Ce&ws&item&Old&New&Loc).
pose proof(YI _ _ _ _ Epi M)as Me.
destruct(Yg9P ep y Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact Me).
pose proof(YpL x ep en High(Ynq ep en Same))as Hentry.
assert(Move:forall a b:state 64 F,Yj b=Yj a ->Layout a ->Layout b).
{ intros a b;apply(Yj6 start a b bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After). }
assert(Cen:Layout en)by exact(Move ep en Same Ce).
assert(Body:forall result, ((exists rv,result=panSem.Return rv/\Yj y=Yj z) \/ (exists exn,result=Exception(strlit "EvmErr")exn/\exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->Layout z).
{ intros result Flow Eval.
destruct(Child ep en z result Epi Test At Arm Same Visit Men Gen Cen Hentry Flow Eval)as[Direct|(Fields&Create&Msg)];[exact Direct|].
pose proof(YtZ start pre x X Cut Buffer)as Bank.
destruct(YB0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
assert(Saved:Yg8r bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)).
{ split;[exact(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(YBX x ep en bs tx msg Replay(YAX ep en bs tx msg Same))as Ext.
pose proof(YpV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfr x ep en bs tx msg fence first Pres(Ya0 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf1H x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg8p bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf2c x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct(Yg8u bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(YesH x ep en log Same Pass)Seed(Yg8s bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Saved))as[(Entry&Back)|(ptr&Cur&Tag)];[|exact(Create ptr Cur Tag)].
refine(YgWl start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb en z result Men Gen Cen Before After Pl Bo Entry _ Eval _ _).
3:{ intros child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ w q Place Where Prefix Conflict.
pose proof(proj1(proj2 St))as Cur.
destruct(Back rec parent Cur(proj1 Link))as((kid&prev&rest&Chain) &Preserved).
assert(BeforeMsg:w2n bs<=w2n msg).
{ pose proof Prefix as(_&_&_&hp&os&fs&wm& (_&_&_&BT&TF&FM&_) &_);lia. }
assert(Bad:YgLp x parent msg).
{ exact(YgLq x ep en u parent previous bs tx msg fence first pl ws item Same Frame Old New Loc BeforeMsg Rlog Cu(fun b len A=>proj1(Preserved b len A))w q(proj1 Prefix)Conflict). }
exact(Msg Entry(ex_intro _ kid(ex_intro _ rec(ex_intro _ parent(ex_intro _ prev(ex_intro _ rest(conj Chain Bad))))))child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ w q Place Where Prefix Conflict). }
2:{ intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child&prev&rest&Chain) &Preserved).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(Yg6N x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same(YesH x ep en log Same Pass)Preserved(All child rec _ Chain parent prev(or_introl eq_refl))). }
destruct Flow as[(v&E&_)|(v&E&_)];[left|right];exists v;exact E. }
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&H&Catch&U)].
- exact(Move z y Frame(Body _(or_introl(ex_intro _ rv(conj eq_refl Frame)))Return)).
- pose proof(Body _(or_intror(ex_intro _ exn(conj eq_refl(ex_intro _ h(ex_intro _ u(conj H(conj Catch U)))))))Throw)as Cz.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Throw Men)).
apply(Move u y U).
refine(YgWV start h u bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Mh _ Catch(Move z h H Cz)).
destruct Stack as(ev&rec&Fr&Lo&Gap&St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(YiU y u ev rec);[|exact St].
change(Yx(Yj u)=Yx(Yj y));now rewrite U.
Qed.
End StorageFinish.
End Qbby.
Module QXj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QI8 Qup Qbby QcE Qb2 QZ QfD Qc8 Qaa Qap Qam QbJ QaG QaQ Qhb Qab QN Qit QBa Qad QI5 QbX9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YgWp {F}(x:state 64 F)bs tx msg fence first parent rec:Prop:=Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykl x bs tx msg fence first parent.
  Definition Ytb {F}(s en:state 64 F)child rec parent prev kind message rest:Prop:=YaC s child rec((parent,prev)::rest) /\Yju s rec parent prev kind message/\ kind<>n2w 0/\YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\ w2n child+280<=w2n prev/\YH parent/\w2n prev+104<=w2n parent/\ YF en child/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ Yju en rec parent prev kind message.
Lemma Y0N {F}(start x ep s:state 64 F):Yb4 start x ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj s=Yj ep ->Yk4 x s ->exists child rec parent prev kind message rest,Ytb x s child rec parent prev kind message rest.
Proof.
intros(child&rec&tail&root&stack&Ex&N&Ch&Launch&Pk&ActiveBuf&fp&Fm&Buf)Test Same Protection.
pose proof Protection as(Hi&Keys&_).
pose proof Ex as((Act&Cur& (ew&Empty) &Pl) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&_)).
unfold YF in Act,Act1;rewrite Act in Act1;injection Act1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(change(FLOOKUP(globals(Yj ep))(strlit "cur_cont")=Some(ValWord rec));rewrite<-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_&End&_);lia).
assert(R:forall i,i<=104 ->Yl s rec i=Yl x rec i).
{ intros i L;unfold Yl;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia. }
assert(Nz:Yl x rec 16<>panSem.Word(n2w 0)).
{ unfold Yl5 in Test;cbn[eval]in Test.
destruct(eval ep(Ybc(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(YlY _ _ _ _(YdQ ep _ rec 16 Ce)L)as E.
change(Yl(Yj ep)rec 16=panSem.Word tag)in E;rewrite<-Same in E.
change(Yl s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as<-;discriminate Test. }
destruct(Yg7d x root stack child rec tail N Ch Pk Nz)as(parent&prev&kind&message&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Bank).
exists child,rec,parent,prev,kind,message,rest.
refine(conj(conj Act(conj Cur Ch))(conj Link(conj Nk(conj Fc(conj Rlo(conj Ord(conj Gap(conj Fp(conj Gp _))))))))).
split;[unfold YF;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|]].
unfold Yju;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link.
Qed.
Lemma YgWq {F}(s x en:state 64 F)child rec parent prev kind message rest:Yj x=Yj s ->Ytb x en child rec parent prev kind message rest ->Ytb s en child rec parent prev kind message rest.
Proof.
intros Frame((Ev&Cur&Chain) &Link&More).
pose proof(f_equal(@memory _ _)Frame:memory x=memory s)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals x=globals s)in Ev,Cur.
split;[exact(conj Ev(conj Cur(Yhj x s _ _ _(eq_sym Mem)Chain)))|].
unfold Yju,Yl in Link;rewrite Mem in Link;exact(conj Link More).
Qed.
Lemma YgWr(s x en:state 64 HostMemory.HostMemory)parent tx msg bs:Yj x=Yj s ->YH parent ->Yk4 x en ->Ygc s en tx msg ->Yz8 s parent msg bs ->Yz8 en parent msg bs.
Proof.
intros Frame(Low&Roof&_) (High&_) (Root&_) (pm&addr&Slot&Field&Key&Where).
assert(Keep:forall p,w2n parent<=w2n p ->memory en p=memory s p).
{ intros p P;rewrite High;[exact(f_equal(fun z=>memory z p)Frame)|change(w2n Yy)with scratchStart;lia]. }
exists pm,addr;split;[|split;[|exact(conj Key Where)]].
- unfold Yl;rewrite Keep;[exact Slot|].
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- destruct Where as[->|Top];[now rewrite Root|].
unfold Yl;rewrite Keep by lia;exact Field.
Qed.
End QXj.
Module Qbbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QbYR QbOt QKh QZ QbAr QbAo QU QD6 QE1 Q8e Qmt Qaa Qap QfB QrX QUO QQ Q3S QRk QCn QwM Qgb QY5 Qbv Q3y Qey QN QbAg QPS Qbb Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Theorem YgWs {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcG u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->evaluate(Ydt,u)=(None,t) ->forall a,Y9T parent a ->memory t a=memory u a.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor Run.
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/Y9T parent a).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n parent+112 \/w2n parent+280<=w2n a).
{ intros a[->|[->|Hi]];try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->w2n parent<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros i J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Log:YjJ u parent P).
{ destruct(Logs u eq_refl hp old fresh warm L)as(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A[(i&J& ->)|Span];specialize(High _ A).
- cbn in J;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:Yws u P).
{ pose proof(Yf8m u parent previous(YfC u parent previous Pk))as Own0.
destruct Pk as(tab&kk&nn&oo&cc&sz&st&Htab&_).
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold Yl in Htab;now rewrite Htab).
assert(D0:QbAr.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf8e u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf8f u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfR4 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A.
exact(YfHI u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yf8V u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite<-Etab;unfold load_table;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf8R u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:YnX en tab keys nodes ord cap size stride).
{ refine(YWM u en tab keys nodes ord cap size stride R(YbH _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a A;specialize(High _ A).
destruct Order as(Floor0&O&N&Kt&Tab).
split;[change(w2n Yy)with scratchStart;lia|unfold YGl,Yuk;lia]. }
intros a W.
exact(Yf7a u t parent child hp P Mu Fr Above(proj1(proj1 I))Ch Ptr Limit(fun p H=>or_intror(High p H)) (or_introl eq_refl)Away Log Union Run a(or_intror W)).
Qed.
End Qbbz.
Module Qbc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qfa QbYR Qhi QZ QT QCd QUR QDD QzB Qap Qakt QnV QuH QaG QrX QaV QaY QQ QU4 QXw QAJ QadS Qes QvD QSY Qtl Qct QJ QbEX Qnw QN QSt Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgWt ev a:YH ev ->Y9T ev a ->w2n ev<=w2n a/\(forall i,i<=232 ->i<>112 ->a<>(ev+n2w i)%w).
Proof.
intros Fr Where.
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a).
{ destruct Where as[->|Hi];[left;apply frame_offset;[exact Fr|lia]|now right]. }
split;[lia|intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite(frame_offset ev i Fr ltac:(lia))in Eq;lia].
Qed.
Lemma YgWu {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall a,Y9T ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
intros a Watch;destruct(YgWt ev a Fr Watch)as(Above&Off).
assert(Free:YdBw ev a)by(intros i I;apply Off;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdC1 s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YgWv {F}(s t:state 64 F)args ev rec r:mapped s ->YH ev ->Ya9 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,Y9T ev a ->memory t a=memory s a.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YFr s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YgWu en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YgWu en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma YgWw {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(Yqd,s)=(None,t) ->forall a,Y9T ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YfS8 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros a Watch;destruct(YgWt ev a Fr Watch)as(Above&Off).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YWg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Ydeg s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.
Theorem YgWx {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,Y9T ev a ->memory t a=memory s a.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
intros a W;rewrite<-(YgWw s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData a W).
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[Y1K 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[Y1K 1],u)=(r,t))in Push];eapply(YgWv u t _ ev rec r Mu Fr(proj1 Iu));eassumption.
Qed.
End Qbc0.
Module Qbc1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QI5 QbXe Qas QZ QCd QUR Q7x QDD QzB Qap Qakt QrX Qbo QQ QU4 QAJ Qka QvD QSY QbEX QaJ QN QMy Qae QSt Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Records.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>Yak s bs pl rows n bo arr tx log builder msg fence first.
Definition record_room(s:state 64 F):Prop:=exists hp,Yn s hp/\w2n hp<=scratchStart/\ w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp.
End Records.
Section Low.
Context {F:Type}(tx msg:word 64).
Lemma YgWy(s t:state 64 F):record_room tx msg s ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ygc s t tx msg/\record_room tx msg t.
Proof.
intros(hp&H&Max&Msg&Tx)D B K W.
assert(P:Yn t hp)by(unfold Yn;rewrite K;exact H).
split;[|exists hp;auto].
refine(YgNS s t tx msg hp hp H P(N.le_refl _)D B _).
intros p I;apply W.
exact(N.le_trans _ _ _(YgNR s tx msg hp H ltac:(lia)ltac:(lia)p I)Max).
Qed.
End Low.
Section Result.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>Yak s bs pl rows n bo arr tx log builder msg fence first.
Lemma YgWz(s:state 64 F):Tables s ->record_room tx msg s.
Proof.
intros(hp&o&f&w&H&_&Max&_&T&Fm&L&A&_).
exists hp;split;[exact H|split;[exact Max|split;lia]].
Qed.
Lemma YgX0(s t:state 64 F)ev rec:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(Yqd,s)=(None,t) ->Ygc s t tx msg.
Proof.
intros M Fr Ix Zero Run.
destruct(YfS8 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj2 Ix)))as(h&o&f&w&H&_&Max&_&T&Fm&L&A&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
refine(YgNS s t tx msg hp top Ptr Hst(proj1 Span)D B _).
intros a WordAt.
pose proof(YgNR s tx msg hp Ptr ltac:(lia)ltac:(lia)a WordAt)as Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yrv;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YWg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Ydeg s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem YgX1(s t:state 64 F)p ev rec r: (p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ygc s t tx msg/\record_room tx msg t.
Proof.
intros Q M Fr Ix Zero Run Flow.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YgX0 s u ev rec M Fr Ix Zero SetData)as GU.
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt0(YBg p)u t ev rec 1 r(YdfJ p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
destruct(YgWy tx msg u t(YgWz u(proj1(proj1(proj2 Iu))))D B ltac:(apply Keys;cbn;tauto)Low)as(K&R).
exact(conj(YhC s u t tx msg GU K)R).
Qed.
End Result.
End Qbc1.
Module Qbc2.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QI5 QbXe QbOs Qas QjU Qb2 QT Qa4 QU Qmt Qaa Qap QrX QUO QeR QQ QbEB QRk QCn Qay Q8g QcF QazI QaJ QN Qau Qao QaT QbAg Q74 QbAX QPS Qae QbE Qa0.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
  Lemma YgX2 {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:YIA s bs tx msg fence first hp old fresh warm owns ->forall p,record_word s tx msg p ->Yi1 bs tx msg(old++fresh)p.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)p[->|(spec&Kind& [->|(h&r&b&len&Ptr&Slot&Tr&Seg&Cell)])].
- right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold YD;destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(Yba s h hp r q(proj1 Tr)Ready Same)as Id;subst q.
right;right;right;exists r,b,len;auto.
Qed.
Lemma YgX3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage ret:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->Yak s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->Ygc s t tx msg.
Proof.
intros M Ch Fr Access Links Tables Run.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Yaz YA(Yh guestFn_rollback_child_access)s)as(k&Debit).
destruct(YfRA s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)as(_&_&_&_&hp&o&f&Initial&Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Ptr:Yn t hp).
{ assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbU key _(YbM key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
unfold Yn;rewrite Keys;exact(proj1 Initial). }
refine(YgNS s t tx msg hp hp(proj1 Initial)Ptr(N.le_refl _)D B _).
intros p W;apply Cold;exact(YgX2 s bs tx msg fence first hp o f _ O Initial p W).
Qed.
Theorem YgX4 {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->YeN s parent previous bs pl rows n bo arr tx log builder msg fence first -> (forall hp old fresh warm,YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfzO bs tx msg((old++fresh)++warm)parent fence in YjJ s parent P/\Yws s P) ->evaluate(Ydt,s)=(None,t) ->Ygc s t tx msg.
Proof.
intros builder M Fr Gap Ch(Stack&Handles)Sites E.
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf74 s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf76 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=YfzO bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf7E s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf7a s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
refine(YgNS s t tx msg hp top Ptr P(proj1 Span)D B _).
intros p W;apply All;left;left;left.
pose proof(YgX2 s bs tx msg fence first hp old fresh warm(YS bs pl rows n bo arr tx log builder fence first)Layout p W)as Cell.
destruct Cell as[X|[X|[X|(r&b&len&I&Seg&C)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;split;[apply in_or_app;now left|auto].
Qed.
End Qbc2.
Module Qbc3.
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
Import QbYR Qbc0 QI5 Qbc1 Qbc2 Qas QjU Qb2 QJn QZ QT QCd QV7 QU Qx5 QDD Qaa Qap QaG QbD QrX QoL QQ Qka QvD Qay Q4V QaJ QN Qao QVK QcU QSt.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Lemma YgX5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->evaluate(YiJ,s)=(None,t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygc s t tx msg.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
refine(YhC s en(set_locals(locals s)last)tx msg(YgX s en tx msg eq_refl)_).
refine(YhC en last(set_locals(locals s)last)tx msg _(YgX last(set_locals(locals s)last)tx msg eq_refl)).
exact(YgX3 en last bs pl rows n bo arr tx log builder msg fence first child bound account storage ret M Name Fr(Yi5 s en bound child account storage eq_refl Access)Links(YTt s en _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl)Body).
Qed.
Theorem YgX6 {F}(s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjW,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ygc u t tx msg/\record_room tx msg t/\ (forall p,Y9T parent p ->memory t p=memory u p).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Run Flow.
assert(Valid:YAa u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YdfL a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf6c a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yl c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNQ a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YfF u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u bound x Mem Dom Be Ra)(conj(Yh6 s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgX5 u a bs pl rows n bo arr tx log builder msg fence first child bound x y M Name Fc Ru(YoC s u child msg Mem Links)Roll(proj1(proj1(proj2 Active))))as Ka.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
assert(Kc:Ygc a c tx msg).
{ refine(proj1(YgWy tx msg a c(YgWz bs pl rows n bo arr tx log builder msg fence first a(proj1(proj1(proj2 Ia))))D B(Y7A a c None _(proj1 Ma)Account)_)).
intros p L;apply(YNQ a c parent None(proj1 Ma)Act Account).
intros i I;apply Yrv;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
destruct(YgX1 bs pl rows n bo arr tx log builder msg fence first c t YAM parent previous r(or_introl eq_refl)Mc Fr Ic FC End Flow)as(Kt&Room).
refine(conj(YhC u a t tx msg Ka(YhC a c t tx msg Kc Kt))(conj Room _)).
intros p Watch;destruct(YgWt parent p Fr Watch)as(Above&Off).
rewrite(YgWx c t YAM parent previous r bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC End Flow p Watch).
rewrite(YNQ a c parent None(proj1 Ma)Act Account p).
- rewrite High;[now rewrite Mem|pose proof(proj1 Fr);lia].
- intros i I;apply Off;unfold accounting_slots in I;cbn in I;lia.
Qed.
End Qbc3.
Module Qbc4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbYR Qbc0 QI5 Qbc1 QbWt QCd Qag Qa4 QU Qcu QtL QzB Qmt Qaa Qap Qcf QbI QaG QL2 QQ QAJ QvD QJ QN QCo QSh QcI QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Context {F:Type}(base:state 64 F)(tx msg parent:word 64).
Let Good:=fun s=>Ygc base s tx msg/\record_room tx msg s/\ (forall p,Y9T parent p ->memory s p=memory base p).
Lemma YgX7(s t:state 64 F):memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall p,w2n p+8<=scratchStart ->memory t p=memory s p) -> (forall p,Y9T parent p ->memory t p=memory s p) ->Good s ->Good t.
Proof.
intros D B K W High(Known&Room&Old).
destruct(YgWy tx msg s t Room D B(K _(or_intror(or_introl eq_refl)))W)as(Step&New).
refine(conj(YhC base s t tx msg Known Step)(conj New _)).
intros p Wp;rewrite(High p Wp);exact(Old p Wp).
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgX8(s t:state 64 F):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->Yyr s scratchStart(w2n parent) ->evaluate(YtP,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(YdeT s t scratchStart(w2n parent)(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply YgX7;[exact Dom|exact Be|exact Keys|intros;apply K;now left| |exact Gi].
intros p W;apply K;right;exact(proj1(YgWt parent p Fr W)).
Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgX9(s t:state 64 F)r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(Yj3,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
eapply YgX7;[exact Dom|exact Be|exact Keys|intros;apply HK;lia| |exact Gi].
intros p[->|Hi];apply HK;[rewrite Off by lia;lia|lia].
Qed.
Lemma YgXA root(start s t:state 64 F)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->YH parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart(w2n parent))) ->evaluate(Yj4,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yj4 in Run;apply(YaxS _ _ _ _ _ _ G)in Run.
pose proof(YbOA _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->Yyr u scratchStart(w2n parent))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms YjW u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlG u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(YgX8 u t Fr(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem YgXB root(start s t:state 64 F)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->YH parent ->YF s parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart(w2n parent))) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YgXA root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq Yj4 Yj3,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgX9 u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbc4.
Module Qbc5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QbYR Qbbz Qbc0 Qcu QaG QI5 Qbc3 QbS3 QA1 QbS0 Qbc4 Qbc1 Qbc2 QbOs QbOt Qb5 Qas QZ QT QCd QDD Qcs QzB Qmt QfB QbD QrX QQ QL9 QbS4 QPW QAJ QY5 QtD Qey QN Qdu QdU Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgXC {F}(head s t:state 64 F)result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yg8o bs pl rows n bo arr tx log buf msg fence first s -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->Ygc s t tx msg/\ (forall p,YF t p ->forall a,Y9T p a ->memory t a=memory s a).
Proof.
intros builder G M Gs Pl Bo(Joint&child&rec&parent&previous&kind&message&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog)Flow Run.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ku:Ygc s u tx msg).
{ pose proof(YgWz bs pl rows n bo arr tx log builder msg fence first s(proj1(proj1(proj1 Joint))))as Room.
refine(proj1(YgWy tx msg s u Room Dom Byte _ _)).
- apply Keys;unfold Yjt,Ynv;cbn;tauto.
- intros;now rewrite Mem. }
assert(Post:Ygc s last tx msg/\record_room tx msg last/\ (forall p,Y9T parent p ->memory last p=memory s p)).
2:{ destruct Post as(K&_&Hi).
split;[exact(YhC s last t tx msg K(YgX last t tx msg(eq_sym End)))|].
intros q A a W;unfold YF in A.
rewrite<-(f_equal globals End:globals last=globals t),(proj1(Yb6j u last _(proj1 Mu)Dispatch)),Ev in A;injection A as<-.
rewrite<-(f_equal(@memory _ _)End:memory last=memory t);exact(Hi a W). }
refine(YgXB s tx msg parent finish_body s u last kind result Mu Ki Kind At Fr Ev ltac:(change(dimword 64)with 18446744073709551616;lia)_ Flow Dispatch).
intros p v o Which Site Arm Ok.
split.
2:{ intro Eq;subst o;exact(Yg8y head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(YgX6 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu Zero View Arm Ok)as(Kv&Rv&Hv).
refine(conj(YhC s u v tx msg Ku Kv)(conj Rv _)).
intros a W;now rewrite(Hv a W),Mem.
- unfold YlG in Arm.
destruct(Yqn Ydt YuE _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
pose proof(YgX4 u c child parent previous bs pl rows n bo arr tx log buf msg fence first Mu Fr Above Ch Iu Sites Succ)as Kc.
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yl c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YB3;cbn;tauto);exact Zero).
destruct(YgX1 bs pl rows n bo arr tx log builder msg fence first c v YuE parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Ic ZeroC Tail Ok)as(Kv&Rv).
refine(conj(YhC s u v tx msg Ku(YhC u c v tx msg Kc Kv))(conj Rv _)).
intros a W.
rewrite(YgWx c v YuE parent previous o bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Ic ZeroC Tail Ok a W).
rewrite(YgWs u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ a W).
now rewrite Mem.
Qed.
End Qbc5.
Module Qbc6.
Import QbYS QbX9 QbS4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QbSK QA1 QbS0 Qbbl Qup Qbby Qas Qcs FrameIterationWork QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).
  End Pop.
End Qbc6.
Module Qbc7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QXj QbX9 QbYS Qbc6 QqS Qhb Qp2 Qb2 Qab QbJ Qa2 QZ Qfy Qgm Qb7 Qbp FrameIterationWork QaP Qa3.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Fixpoint saved_pairs(rec:word 64)(tail:list(word 64*word 64)):list(word 64*word 64):=match tail with| []=>[] | (p,r)::rest=>(rec,p)::saved_pairs r rest end.
Definition Yzf(s:S)rec p:Prop:=exists ev top tail,YaC s ev top tail/\List.In(rec,p)(saved_pairs top tail).
Section Saved.
Context(bs tx msg fence first:word 64).
Definition Yqz(s:S):Prop:=forall rec p,Yzf s rec p ->YgWp s bs tx msg fence first p rec/\Yz8 s p msg bs.
Lemma YgXD head n:YBo 1 head=Some n ->Yqz(dec_clock(Ydf head)).
Proof.
intros Meter rec p(ev&top&tail& (A&B&Ch) &Edge).
destruct(YdYU head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(YmQ _ e r _ Ch _(spill_root(dec_clock(Ydf head))e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.
Lemma YLz s t:Yj t=Yj s ->Yqz s ->Yqz t.
Proof.
intros Frame Keep rec p(ev&top&tail&Chain&Edge).
destruct Chain as(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:YaC s ev top tail)by exact(conj A(conj B(Yhj t s _ _ _(eq_sym M)Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L&Out&Res) &Target).
split.
- split;[exact(YoC s t p msg M L)|split;[now rewrite M|exact(Yta s t _ _ _ _ _ _ Frame Res)]].
- unfold Yz8,Yl;rewrite M;exact Target.
Qed.
Definition YgXE(head:S) (Filter:S->S->Prop)cut(C G:S->Prop):Prop:=exists x y rec p,Qbp.driver_prefix head x/\Yam Yap x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yam Yap y=true/\ cut<=clock y/\clock y<clock x/\C x/\G x/\C y/\G y/\ Yxn(dec_clock x)msg bs/\YgC(dec_clock x)tx/\ Yqz(dec_clock x) /\Filter(dec_clock x)y/\Yzf y rec p/\ ~(YgWp y bs tx msg fence first p rec/\Yz8 y p msg bs).
Lemma YgXF y:~Yqz(dec_clock y) ->exists rec p,Yzf y rec p/\ ~(YgWp y bs tx msg fence first p rec/\Yz8 y p msg bs).
Proof.
intros Bad;apply NNPP;intro None;apply Bad;apply(YLz y(dec_clock y)eq_refl).
intros rec p E;apply NNPP;intro Lost;apply None;now exists rec,p.
Qed.
End Saved.
End Qbc7.
Module Qbc8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qbc7 QbX9 QI8 QbZ Qb2 QZ QaQ QBa QfB Qbu Qap Qaa Qoa Qbv QbJ Qa2 Qs7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgXG root stack ev top tail rec p:nested_frames root stack((ev,top)::tail) ->List.In(rec,p)(saved_pairs top tail) ->exists prev,List.In(p,prev)tail/\w2n prev+104<=w2n p/\w2n rec+104<=w2n p/\ (rec=top \/w2n ev+280<=w2n rec).
Proof.
revert ev top stack;induction tail as[|(q,r)rest IH];intros ev top stack Nest Edge;[contradiction|].
inversion Nest as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Edge as[E|More].
- injection E as<- <-;exists r;split;[now left|].
inversion Sub;subst. all:split;[assumption|split;[lia|now left]].
- destruct(IH q r stack0 Sub More)as(prev&InP&Fit&Bound&Pos).
destruct(YaK _ _ _ Sub)as((_&Floor&_) &_).
exists prev;split;[now right|];split;[exact Fit|split;[exact Bound|right;destruct Pos;subst;lia]].
Qed.
  Lemma YgXH(s t:S)ev p prev bs tx msg fence first:Yp3 s t ev ->YH p ->w2n ev+280<=w2n prev ->YcG s p prev ->Ycb s t bs tx msg fence first ->Ykl s bs tx msg fence first p ->Ykl t bs tx msg fence first p.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Pres R.
specialize(Above l L);change(w2n p+280<=2965299200)in Roof.
assert(High:forall b i,w2n prev<=w2n b ->w2n b+i<=w2n p+280 ->Yl t b i=Yl s b i).
{ intros b i H Bound;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros l' a c Slot Ptr Cap Small Low.
rewrite(High p 88 ltac:(lia)ltac:(lia)),L in Slot;injection Slot as<-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Ptr;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
destruct(R l a c L Ptr Cap Small Low)as(Fit&owns&Rt&O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.
Theorem YgXI(s t:S)ev top tail root stack bs tx msg fence first:YaC s ev top tail ->YaC t ev top tail ->nested_frames root stack((ev,top)::tail) ->YzI s tail ->Yp3 s t ev ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall p,List.In(top,p)(saved_pairs top tail) ->holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->Yqz bs tx msg fence first s ->Yqz bs tx msg fence first t.
Proof.
intros Cs(At&Bt&Ct)N Full Hi Pres Msg Output Old rec p(e&r&fs& (A&B&Ch) &Edge).
rewrite At in A;injection A as<-;rewrite Bt in B;injection B as<-.
pose proof(YmQ t ev top _ Ct _ Ch)as Eq;injection Eq as<-.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))as((Links&Out&R) &pm&addr&Slot&Field&Key&Place).
destruct(YgXG root stack ev top tail rec p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymh _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yl t p i=Yl s p i).
{ intros i Small;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+unfold Ybi,load_table in Links|- *;unfold Yl in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+split;[|exact(YgXH s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)];apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yl;rewrite Hi by lia;exact Field.
Qed.
End Qbc8.
Module Qbc9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ QaV QgH QaF Qay Qao Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx QL0 QaY Qc9 Qbr.
Import asm.
Import lemmas.
Import QadX QUv QarG QMM Qb4f.
Lemma YgXJ {F}(s t:state 64 F)ev rec parent item sp r:mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "item")item ->Yl s ev 16=panSem.Word sp ->w2n item<w2n sp ->YNx s ev rec parent ->evaluate(swap_call,s)=(r,t) ->YaX r ->YNx t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
exact(Yeqq en u ev rec parent(n2w 0)item sp _ M Fr Fp Gap Above eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgXK {F}(s t:state 64 F)ev rec parent item r:mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "item")item ->YNx s ev rec parent ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->YNx t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ydz7 _ s x ev rec parent 1 _(push_charge_checked _)M Fr Fp Gap Above(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Charge Flow).
- pose proof(Ydz7 _ s x ev rec parent 1 _(push_charge_checked _)M Fr Fp Gap Above(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yil _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;exact Lx.
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YgXJ x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Flow).
*pose proof(YgXJ x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Logic.I)as Lu.
exact(Ydz7 swap_end u t ev rec parent 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Fp Gap Above(proj1 Lu)(proj1(proj2 Lu))(proj2(proj2 Lu))Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YgXL {F} b(s t:state 64 F)ev rec parent r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->YNx s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YNx t ev rec parent.
Proof.
intros Range O M Fr Fp Gap Above Live Run Good;pose proof(YdBO b Range)as L.
unfold QUv.routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdBQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdBQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdBS b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdBT b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YgXK en u ev rec parent _ result M Fr Fp Gap Above A Live Body G)as Lu.
exact(Ydzg u t ev rec parent End Lu).
Qed.
Lemma YgXM {F}(s t:state 64 F)ev rec parent b:eval s Yar=Some(ValWord b) ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent -> (forall z r,evaluate(dispatcher,Ya2 s b)=(r,z) ->Yah r ->YNx z ev rec parent) ->evaluate(Yz,s)=(None,t) ->YNx t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Transfer Call;set(en:=Ya2 s b)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t b k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ydzg u t ev rec parent(f_equal(@Yx _)End)).
exact(Ydzh entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qbc9.
Module QbcA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QFI Qvr QaF Qap Qx8 Qbo QQ Qbc Qmx QN QarG QMM Qbc9 Qb4f.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Lemma YgXN {F}(s t:state 64 F)ev rec parent left_arg right_arg i j sp r:YH parent ->w2n ev+280<=w2n parent ->w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YNx s ev rec parent ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->YNx t ev rec parent.
Proof.
intros Fp Above Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
exact(Yeqq en u ev rec parent i j sp v M Fr Fp Gap Above eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgXO {F} exchange(s t:state 64 F)ev rec parent:eval s Yar=Some(ValWord(n2w(YNP exchange))) ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->YNx s ev rec parent ->evaluate(Yz,s)=(None,t) ->YNx t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Live Call.
refine(YgXM s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
set(en:=Ya2 s(n2w(YNP exchange))).
intros z r Run Good;destruct(Ye2B exchange)as(Route&Look).
apply(YAT en z _ _ _(fun x=>YNx x ev rec parent)r Route Look eq_refl M(fun x y=>Ydzg x y ev rec parent));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
destruct exchange; [refine(Ye1q ev rec(fun x=>YNx x ev rec parent)_ _ _ _ entry u out M Fr Live Body Flow)|refine(Ye1p ev rec(fun x=>YNx x ev rec parent)_ _ _ _ entry u out M Fr Live Body Flow)];first[exact(fun x(w:YNx x ev rec parent)=>proj1 w) |exact(fun x y=>Ydzg x y ev rec parent) |exact(fun x y a b i j sp r=>YgXN x y ev rec parent a b i j sp r Fp Above Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx(St&Bk&Out)E Fw;exact(Ydz7 stmt x y ev rec parent fuel rr Checked Mx Fx Fp Gap Above St Bk Out E Fw).
Qed.
Import Qad QmM Qb4g QarG QFI.
Theorem YgXP {F}(s t:state 64 F)ev rec parent hp b:YrB b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YNx s ev rec parent ->evaluate(Yz,s)=(None,t) ->YNx t ev rec parent.
Proof.
intros Check Fetch M Fr Fp Low Gap Above Hp Max Live Call.
apply Bool.orb_true_iff in Check as[Ext|Sw].
- apply Bool.orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(YgXO false s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
+exact(YgXO true s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
- apply Bool.orb_true_iff in Sw as[Range|Test].
+apply Bool.andb_true_iff in Range as(A&B);apply N.leb_le in A,B.
refine(YgXM s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
intros z r E G;exact(YgXL b(Ya2 s(n2w b))z ev rec parent r(conj A B)eq_refl M Fr Fp Gap Above Live E G).
+exact(Yeqt s t ev rec parent hp b Test Fetch M Fr Fp Low Gap Above Hp Max Live Call).
Qed.
End QbcA.
Module QbcB.
Import Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaH QJ Qa3 FrameIterationWork Qao Qay QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbS FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbEY Qb4 Qaa QeY Qap QZ Qae.
Import Qbc7 Qbc8 QbcA QarG QmB Qhh QmM QKN Qar QDv Qa2 Qs7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgXQ(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->Yqz bs tx msg fence first s ->YfEW s t k \/Yqz bs tx msg fence first t.
Proof.
intros M(((B&X) &_) & (P&Rt&Prefix&_) &_)Arena Run Work Saved.
destruct(classic(YfEW s t k))as[Bad|Clean];[now left|right].
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfEX s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)].
{ exact(False_rect _(Clean Other)). }
destruct(YZa start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&_).
destruct(Ym9 s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[exfalso;apply Clean;now left|].
pose proof(proj1 Next)as(Et&Ct&_).
pose proof Rt as(h&_&_&_&H&A&Max&_&_&_&Msg&Bound&_).
destruct(YrB(w2n b))eqn:Cb.
2:{ exfalso;apply Clean;right;exists pc,b;auto. }
set(en:=Ybp(YaZ s)pc)in*.
destruct(YH0 en u ev rec h b(or_introl(YfLF b Cb))Fetch M Fr(YcS s ev rec Live)Gap(proj1 Live)H Max Call)as(_&Keys&Low).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory u);exact(Low a Small). }
refine(YgXI s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))(conj Et(conj Ct Sp))Nest Full _ _ _ _ Saved).
- pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a High;apply Keep;split;[right;exact High|].
intro Eq;subst a;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
apply(YfSu s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|exact D|exact Be|].
intros hp Hp a _ Small;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Old a Small).
- intros i I;unfold Yl;apply Old;assert(i<=160)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros p Edge Out.
destruct(YgXG root stack ev rec tail rec p Nest Edge)as(prev&I&Fit&_).
destruct(Ymh _ _ _ _ _ Nest p prev I)as(Above&Fp).
pose proof(YgXP en u ev rec p h(w2n b)Cb Fetch M Fr Fp(YcS s ev rec Live)Gap ltac:(lia)H Max(conj(proj1 Live)(conj(proj1(proj2 Live))Out))Call)as Su.
exact(proj2(proj2(Ydzg u t ev rec p(f_equal(@Yx _)End)Su))).
Qed.
End QbcB.
Module QbcC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoa QM7 QmB QbZ Qbc7 Qbc8 QZ QdX Qgp Qhh QmM QeY QaF Qaa Qap QfB QbJ QaG QaQ QQ Qbu Qbc Qb4 Qct QtD Qnc QN Q8y Qf4 Qih Qs7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Lemma YgXR(s t:S)ev rec tail root stack bs tx msg fence first:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Ya9 t ev rec ->Yeu s t ev rec ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall i,i=72 \/i=80 ->Yl t rec i=Yl s rec i) ->Yqz bs tx msg fence first s ->Yqz bs tx msg fence first t.
Proof.
intros C N Full(Et&Ct&_)Obs Pres Msg Words Saved.
destruct(YaK _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YqU s t ev rec _ _(proj2(proj2 C)) (proj1(Yra _ _ _ _ _ N))Obs)as Sp.
assert(High:Yp3 s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YgXI s t ev rec tail root stack bs tx msg fence first C(conj Et(conj Ct Sp))N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(YgXG root stack ev rec tail rec p N Edge)as(prev&I&Fit&_).
destruct(Ymh _ _ _ _ _ N p prev I)as(Above&_&Top&_).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)].
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Words;cbn in Off;lia.
Qed.
Lemma Yz5 ev rec i:YH ev ->w2n rec+104<=w2n ev ->(i=72 \/i=80) ->YO2 ev(rec+n2w i)%w/\Yfq ev rec(rec+n2w i)%w.
Proof.
intros(_&Roof&_)Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(R:forall j,j<=80 ->w2n(rec+n2w j)%w=w2n rec+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite R,E in Eq by lia;lia.
- rewrite R by lia;lia.
- intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite R,E in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !R in Eq by lia;lia.
Qed.
Lemma YgXS(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s -> (Ytg s op \/Ys1 s op) ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Yqz bs tx msg fence first s ->Yqz bs tx msg fence first t.
Proof.
intros M(((B&X) &_) & (P&Rt&Prefix&_) &_)Short Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
assert(Bank:YdX s t ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfet s t ev rec op E Fetch M Fr Gap Live Run).
- unfold YF in Active;rewrite Ev in Active;injection Active as<-.
exact(Yg2l s t ev rec op M Fr Gap Live Test Fetch Run). }
assert(Foot:(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Short as[E|S0].
- exact(proj2(YerY s t ev rec op E Fetch M Fr Low Gap(proj1 Live)Run)).
- exact(proj2(YerR s t ev rec op S0 Fetch M Fr Low Gap(proj1 Live)Run)). }
destruct Foot as(Keys&W).
refine(YgXR s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
intros owns R;exact(Yji s t bs tx msg fence first owns R D Byte Keys W).
- destruct Rt as(h&_&_&_&_&_&Max&_&_&_&Msg&Bound&_).
change(w2n h<=scratchStart)in Max.
intros i I;unfold Yl;apply W;assert(i<=160)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(Yz5 ev rec i Fr Gap I)as(A&B).
exact(proj2(Yfev s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run)_ A B).
Qed.
Import FrameIterationWork Qcm QbS Qam Qab QJ Qao Qa3 Qar Qay QbcB QbSK QcE QbSz QTq QlP.
Definition YsD(s t:S)k(R:S->word 8->Prop):Prop:=YbS s t k \/exists pc(op:word 8)u,let en:=Ybp(YaZ s)pc in eval s(Ybc(strlit "ev")0)=Some pc/\eval en Yar=Some(ValWord(w2w op)) /\ reached YR s Yz en/\evaluate(Yz,en)=(None,u) /\ Yj t=Yj u/\R en op.
Definition YgXT(en:S)(op:word 8):Prop:=List.In(w2n op)YfTU/\~Ytg en op/\~Ys1 en op.
Theorem YgXU(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yb4 start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->Yqz bs tx msg fence first s -> ~Yqz bs tx msg fence first(dec_clock t) ->YsD s t k YgXT.
Proof.
intros M Sep Bank Arena Run Work Saved Bad.
assert(Stop:~Yqz bs tx msg fence first t)by(intro Keep;exact(Bad(YLz bs tx msg fence first t(dec_clock t)eq_refl Keep))).
destruct(classic(YbS s t k))as[Finish|Go];[now left|right].
destruct(YgXQ start s t bs pl rows n bo arr tx log buf address msg fence first lo k M Sep Arena Run Work Saved)as[[Clean|(pc&op&Pc&Fetch&Other)]|Keep];try contradiction.
destruct(Ym9 s t k(proj1 M)Run Work)as[Finish|(q&u&byte&j&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybp(YaZ s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj(Yk6 _ _ _ _ k pc(proj1 M)(reached_root _ _)Run Work Go Pc) (conj Call(conj End(conj(YgCB op Other)_)))))).
assert(Reject:~(Ytg en op \/Ys1 en op)).
{ intro Early;apply Stop;apply(YLz bs tx msg fence first u t End).
exact(YgXS start en u bs pl rows n bo arr tx log buf address msg fence first lo op M(YB0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep)Early Fetch Call(YLz bs tx msg fence first s en eq_refl Saved)). }
exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E))).
Qed.
End QbcC.
Module QbcD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QcE QuE Qc8 QZ Qgp Qhh Qaa QbJ QaG Qfy Qbu Qb7 Qgm Qa2 Qih Qs7.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YgXV(before:S):Prop:=exists child rec parent prev message rest,YaC before child rec((parent,prev)::rest) /\ Yju before rec parent prev(n2w 2)message/\ Yl before child 112<>panSem.Word message.
  Definition creation_pairs(s:S) (frames:list(word 64*word 64)):Prop:=forall p r,List.In(p,r)frames ->Yl s r 16=panSem.Word(n2w 2) ->Yl s p 112=Yl s r 40.
Definition Yy1(s:S):Prop:=forall ev rec tail,YaC s ev rec tail ->creation_pairs s((ev,rec)::tail).
Lemma YgXW s:Yy1 s ->~YgXV s.
Proof.
intros Keep(e&r&p&prev&m&tail&C& (_&_&Tag&Msg) &Bad).
apply Bad;exact(eq_trans(Keep e r _ C e r(or_introl eq_refl)Tag)Msg).
Qed.
Lemma YgXX head n:YBo 1 head=Some n ->Yy1(dec_clock(Ydf head)).
Proof.
intros Meter ev top tail(A&B&Ch).
destruct(YdYU head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(YmQ _ e r _ Ch _(spill_root(dec_clock(Ydf head))e r Tag))as Eq.
injection Eq as ->;intros p q[Z|[]]T;injection Z as<- <-.
change(Yl head r 16=panSem.Word(n2w 2))in T;rewrite Tag in T;discriminate.
Qed.
Lemma YgXY(s:S)ev rec tail:YaC s ev rec tail ->creation_pairs s((ev,rec)::tail) ->Yy1 s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma YgXZ root stack frames:nested_frames root stack frames ->forall p r,List.In(p,r)frames ->w2n r+104<=w2n p.
Proof.
intro N;induction N;intros p r[Eq|I];try(injection Eq as<- <-;assumption).
- contradiction.
- exact(IHN p r I).
Qed.
Lemma YgXa(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->Yeu s t ev rec ->Yl t ev 112=Yl s ev 112 ->creation_pairs s((ev,rec)::tail) ->creation_pairs t((ev,rec)::tail).
Proof.
intros N Obs Msg Old.
pose proof(proj1(Yra _ _ _ _ _ N))as Links.
intros p r I Tag.
assert(Keep:forall i,List.In i Yayh ->Yl t r i=Yl s r i)by(intros i W;exact(Obs _(Links(p,r)I i W))).
rewrite Keep in Tag by(cbn;tauto);rewrite Keep by(cbn;tauto).
refine(eq_trans _(Old p r I Tag)).
destruct I as[Eq|InTail];[injection Eq as<- <-;exact Msg|].
destruct(Ymh _ _ _ _ _ N p r InTail)as(Above&_&Roof&_).
pose proof(YgXZ _ _ _ N p r(or_intror InTail)).
pose proof(YgXZ _ _ _ N ev rec(or_introl eq_refl)).
change scratchEnd with 2965299200 in Roof.
unfold Yl;apply Obs;split.
- right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgXb(s t:S)ev rec tail root stack:spill_chain s ev rec((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->Yl t ev 112=Yl s ev 112 ->creation_pairs s((ev,rec)::tail) ->Yy1 t.
Proof.
intros Chain N A R Obs Msg Old.
pose proof(proj1(Yra _ _ _ _ _ N))as Links.
apply(YgXY t ev rec tail(conj A(conj R(YqU s t ev rec _ _ Chain Links Obs)))).
exact(YgXa s t ev rec tail root stack N Obs Msg Old).
Qed.
Lemma creation_pop(s t:S)child top parent prev tail root stack:YaC s child top((parent,prev)::tail) ->nested_frames root stack((parent,prev)::tail) ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yeu s t parent prev ->Yl t parent 112=Yl s parent 112 ->Yy1 s ->Yy1 t.
Proof.
intros C N A R Obs Msg Old.
refine(YgXb s t parent prev tail root stack _ N A R Obs Msg _).
- destruct C as(_&_&Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub.
- intros p r I;exact(Old child top _ C p r(or_intror I)).
Qed.
  Lemma YgXc(s t:S)ev rec tail root stack child top:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YaC t child top((ev,rec)::tail) ->Yeu s t ev rec ->Yl t ev 112=Yl s ev 112 -> (Yl t top 16=panSem.Word(n2w 2) ->Yl t child 112=Yl t top 40) ->Yy1 s ->Yy1 t.
Proof.
intros C N Ct Obs Msg New Old.
apply(YgXY t child top _ Ct).
intros p r[Eq|I];[injection Eq as<- <-;exact New|].
exact(YgXa s t ev rec tail root stack N Obs Msg(Old ev rec tail C)p r I).
Qed.
Lemma YgXd(start s t:S)child top parent prev tail:Yb4 start s ->YaC s child top((parent,prev)::tail) ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yeu s t parent prev ->Yl t parent 112=Yl s parent 112 ->Yy1 s ->Yy1 t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
exact(creation_pop s t child top parent prev tail root stack0 Chain Sub).
Qed.
End QbcD.
Module QbcE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QM7 QmB Qbc7 Qbc8 QZ Qgp QmM QeY QaF Qap QaG QaQ QQ Qbu Qbc Qb4 QN Q8y Qf4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import FrameIterationWork Qcm QbS Qam Qab QJ Qao Qa3 Qay QbcC QbbI QbbJ QbbL QbcD QbSK QbSz QlP.
Import Qa2 Qhb.
Lemma creation_frame(s t:S):Yj t=Yj s ->Yy1 s ->Yy1 t.
Proof.
intros Frame Keep ev rec tail(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
pose proof(Yhj t s _ _ _(eq_sym Mem)Ch)as Sp.
unfold creation_pairs,Yl;rewrite Mem;exact(Keep ev rec tail(conj A(conj B Sp))).
Qed.
Definition YgXe(s t:S):Prop:=exists pc(op:word 8)u,let en:=Ybp(YaZ s)pc in eval s(Ybc(strlit "ev")0)=Some pc/\eval en Yar=Some(ValWord(w2w op)) /\ reached YR s Yz en/\evaluate(Yz,en)=(None,u) /\ Yj t=Yj u/\YgXT en op.
Lemma YgXf(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->Yy1 s ->~Yy1(dec_clock t) ->YbS s t k \/YgXe s t.
Proof.
intros M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) & (Own&Rt&_) &_)Run W Old Bad.
destruct(classic(YbS s t k))as[Finish|Go];[now left|right].
destruct(Ym9 s t k(proj1 M)Run W)as[Finish|(pc&u&op&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
set(en:=Ybp(YaZ s)pc)in*.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
assert(Block:YdX en u ev rec ->Yl u ev 112=Yl s ev 112 ->False).
{ intros(((A&R&_) &_) &Obs)Msg;apply Bad.
apply(creation_frame u(dec_clock t)End).
exact(YgXb s u ev rec tail root stack Spill Nest A R Obs Msg(Old ev rec tail(conj Ev(conj Cur Spill)))). }
exists pc,op,u;refine(conj Pc(conj Fetch(conj(Yk6 _ _ _ _ k pc(proj1 M)(reached_root _ _)Run W Go Pc) (conj Call(conj End _))))).
split.
- destruct(YrB(w2n op))eqn:Test;[exfalso|exact(YgCB op Test)].
destruct Rt as(hp&_&_&_&H&_&Max&_).
apply(Block(Ye2F en u ev rec hp(w2n op)Test Fetch M Fr Low Gap H Max Live Call)).
exact(proj1(proj2(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op)Test Fetch M Nest H Max(conj Xs(logFields_refl s ev))Call))).
- enough(Reject:~(Ytg en op \/Ys1 en op))by(exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E)))).
intro Short;refine(Block _(proj1(proj2(YgVh en u ev rec op Short Fetch M Fr Gap(proj1 Xs)Call)))).
destruct Short as[E|(other&Active&Test)].
+exact(Yfet en u ev rec op E Fetch M Fr Gap Live Call).
+change(YF s other)in Active;unfold YF in Active;rewrite Ev in Active;injection Active as<-.
exact(Yg2l en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End QbcE.
Module QbcF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QI5 QbcE QbcD QbX9 QbZ Qbc7 QbcC QbYS QqS QZ Qgp Qwr Qaa QfB QbJ QaG Qbu Qct Qab Qbh QN Qau QaT Qae Qkg Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YEu bs tx msg fence first(s:S):Prop:=Yxn s msg bs/\YgC s tx/\ Yqz bs tx msg fence first s/\Yy1 s.
Lemma YgXg bs tx msg fence first(s t:S):Yj t=Yj s ->YEu bs tx msg fence first s ->YEu bs tx msg fence first t.
Proof.
intros Frame(Loc&Marks&Saved&Links).
refine(conj _(conj(proj2(YgX s t tx msg Frame)Marks) (conj(YLz bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold YF in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
unfold Yz8,Yl;rewrite(f_equal(@memory _ _)Frame:memory t=memory s);exact(Loc ev Act).
Qed.
  Lemma YgXh(s t:S)tx hp:Yn t hp ->w2n tx+72<=w2n hp ->w2n hp<=scratchStart ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->YgC s tx ->YgC t tx.
Proof.
intros Hp Bound Hi Key Dom Be Words(A&B).
assert(Pass:forall spec,record_offset spec<=56 ->Ygp s tx spec ->Ygp t tx spec).
{ intros spec Small(h&r&H&Slot&Tr).
assert(He:Yn s hp)by(unfold Yn;rewrite<-Key;exact Hp).
pose proof(Ydo s hp h He H)as Eq;subst h.
exists hp,r;split;[exact Hp|split].
- unfold Yl;rewrite Words;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- refine(Yfc s t hp r Tr Dom Be _).
intros b len a Seg Cell;apply Words.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YD in Cell;lia. }
split;[apply Pass;[cbn;lia|exact A]|apply Pass;[cbn;lia|exact B]].
Qed.
Lemma YgXi(s t:S)ev rec tail root stack bs tx msg fence first:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Ya9 t ev rec ->Yeu s t ev rec ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall i,i=72 \/i=80 ->Yl t rec i=Yl s rec i) ->Yl t ev 112=Yl s ev 112 ->(YgC s tx ->YgC t tx) ->YEu bs tx msg fence first s ->YEu bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark(Loc&Marks&Saved&Links).
pose proof St as(A&B&_).
refine(conj _(conj(Mark Marks)(conj(YgXR s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved) (YgXb s t ev rec tail root stack(proj2(proj2 C))N A B Obs Slot(Links ev rec tail C))))).
intros e E;unfold YF in E,A;rewrite A in E;injection E as<-.
destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&K&Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj K Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans(Obs _ _)Field);split;[right;exact High|].
destruct(YaK _ _ _ N)as((_&Gap&_) &_).
intro Eq;rewrite Eq,Yq in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QbcF.
Module QbcG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QM7 QdX Qfp Qaa Qap Qb1 Qkh.
Import Parameters.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkK(s:S)ev rec i:YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec -> (i=112) ->let a:=(ev+n2w i)%w in Yna ev rec a/\Yfq ev rec a/\YO2 ev a/\ w2n rec<=w2n a/\cellP s ev rec a(memory s a).
Proof.
intros(_&Roof&_)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia.
Qed.
End QbcG.
Module QbcH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoa Qfa QuV Qhi Qgu QZ QT Qea QEx QwK Qaa Qap Qcf QnV QuH QbI QaG QaV Qbo QQ Qbc Qfx QnO QadS QdT Qes Qac Qmy Qct Qaq QJ QbK Qaj Qnw QN QJU Qfh Qak.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YgXj {F}(s t:state 64 F)ev rec r:mapped s ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yhs s ev ->Yv8 s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall off,off<=96 ->Yl t rec off=Yl s rec off.
Proof.
intros M Fr Ev Gap(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&High&Hptr&Bottom&Floor&Ordered&Top) (b&c&cursor&B' &C' &T&Ceiling&Side)Width Run Flow off Small.
rewrite B in B';injection B' as<-;rewrite Cap in C';injection C' as<-.
rewrite Hptr in T;injection T as<-.
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply Yq;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo&Hi&Al);assert(Fr:YH ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:YdBw ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run a).
*unfold Ymy;destruct Side;[right|left];lia.
*apply Free;cbn;auto.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdC1 s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Definition saved_observation(ev rec a:word 64):=(exists off,off<=96/\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma YgXk ev rec a:w2n rec+104<=w2n ev ->saved_observation ev rec a ->Yaxv ev a.
Proof.
intros Gap[(off&L& ->)|Hi];[left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma YgXl {F} stmt(s:state 64 F)ev rec a value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->forall site f args,YcN f=true ->YJ site f args ->YcR stmt s(fun x=>Y3b x ev rec/\memory x a=value)site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At(Words&Old)Enter Body Good.
split;[exact(YdzO stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply YWr;[exact(YgXk ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Yx9 _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YDT p en ev _ _ a(proj1 Mx)Ex(YA1 _ _ Globals) (Yx9 _ _ Calls)Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(Yh0 p en a(proj1 Mx)Safe(p,en)(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QJU.YHu L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YEV en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp rv Ex Read Body)as(_&_&K);exact(K a(Away 16 ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YR8 en z tag ex(proj1 Mx)Body)).
- apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;destruct Watch as[(off&Small& ->)|High].
+exact(YgXj en z ev rec o Mx Fr Ex Gap St Bank Width Body Good off Small).
+exact(YdE4 en z ev o Mx Fr Ex St Width Body Good a High).
Qed.
Theorem YgXm {F}stmt(s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y3b s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->forall a,saved_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>Y3b x ev rec/\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Old);split;[split;[exact(YiU x y ev rec Eq Stack)|split;[exact(Ydfe x y ev rec Eq Bank)|exact(ProofBatch0067.QEx.YdzE x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(YvW stmt s P Transfer _(Yqm stmt s P Transfer YcN(YgXl stmt s ev rec a(memory s a)M Fr Gap Watch)M fuel)M stmt Check s r t(reached_root _ _) (conj Live eq_refl)Run Flow)).
Qed.
End QbcH.
